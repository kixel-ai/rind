// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
// The qemu plugin `admin/ct-qemu` traces with, in qemu-arm, qemu-aarch64,
// qemu-loongarch64, qemu-riscv64, qemu-s390x, or qemu-i386. Between the marks
// `rind/src/low/ct_qemu.rs` executes, it writes to `out` the address of every
// instruction and memory access each thread makes, as 12-byte records of a
// kind (`I`, `R`, or `W`), a size in bytes, two zero bytes, and a
// little-endian 64-bit address. Values are left out, so two runs with
// different secrets trace the same unless an address depends on one.
//
// qemu reports no access of s390x's storage-to-storage instructions, such as
// the MVC compilers and glibc copy with, so for those it writes the address
// of each operand instead, which it computes from the registers, as an `S`
// record whose size is the instruction's length byte: see `s390x_insn`.

#include <qemu-plugin.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

// Each target's marks, as the bytes one whole 4-byte instruction has in guest
// memory, whatever the guest's byte order. Each executes as a no-op, and no
// compiler or assembler emits it.
struct marks {
    const char *target;
    unsigned char start[4], stop[4];
};

static const struct marks MARKS[] = {
    // `hint #82` and `hint #83`, in ARM mode and in A64.
    {"arm", {0x52, 0xf0, 0x20, 0xe3}, {0x53, 0xf0, 0x20, 0xe3}},
    {"aarch64", {0x5f, 0x2a, 0x03, 0xd5}, {0x7f, 0x2a, 0x03, 0xd5}},
    // `andi $zero, $zero, 82` and `83`, which discard their result.
    {"loongarch64", {0x00, 0x48, 0x41, 0x03}, {0x00, 0x4c, 0x41, 0x03}},
    // `slti x0, x0, 82` and `83`, HINTs the ISA leaves to custom use.
    {"riscv64", {0x13, 0x20, 0x20, 0x05}, {0x13, 0x20, 0x30, 0x05}},
    // `bc 0, 82` and `bc 0, 83`, branches on no condition.
    {"s390x", {0x47, 0x00, 0x00, 0x52}, {0x47, 0x00, 0x00, 0x53}},
    // `nop dword ptr [eax + 82]` and `83`, which access no memory.
    {"i386", {0x0f, 0x1f, 0x40, 0x52}, {0x0f, 0x1f, 0x40, 0x53}},
};

static const struct marks *marks;
static bool s390x;
static FILE *out;
// Whether each thread is between the marks.
static qemu_plugin_u64 tracing;

static void record(char kind, unsigned size, uint64_t addr) {
    unsigned char r[12] = {(unsigned char)kind, (unsigned char)size, 0, 0};
    for (int i = 0; i < 8; i++) {
        r[4 + i] = (unsigned char)(addr >> (8 * i));
    }
    fwrite(r, sizeof r, 1, out);
}

// An instruction's handle lasts only while it is translated, so its size
// and address are packed into the callback's `udata`, which is 64 bits on
// the hosts qemu-user runs on here: the size above the 56 bits a user-space
// address fits in.
#define ADDR_BITS 56

static void insn_exec(unsigned int vcpu, void *udata) {
    uint64_t packed = (uintptr_t)udata;
    record('I', packed >> ADDR_BITS, packed & ((1ull << ADDR_BITS) - 1));
}

// Memory callbacks have no conditional form, so this tests the flag itself.
static void mem_access(unsigned int vcpu, qemu_plugin_meminfo_t info, uint64_t vaddr,
                       void *udata) {
    if (qemu_plugin_u64_get(tracing, vcpu)) {
        char kind = qemu_plugin_mem_is_store(info) ? 'W' : 'R';
        record(kind, 1u << qemu_plugin_mem_size_shift(info), vaddr);
    }
}

// s390x's general registers, by number.
static struct qemu_plugin_register *s390x_regs[16];

static void s390x_vcpu_init(unsigned int vcpu, void *udata) {
    GArray *regs = qemu_plugin_get_registers();
    for (guint i = 0; i < regs->len; i++) {
        qemu_plugin_reg_descriptor *reg = &g_array_index(regs, qemu_plugin_reg_descriptor, i);
        for (int n = 0; n < 16; n++) {
            char name[4];
            snprintf(name, sizeof name, "r%d", n);
            if (strcmp(reg->name, name) == 0) {
                s390x_regs[n] = reg->handle;
            }
        }
    }
    g_array_free(regs, TRUE);
}

// Ends the run, which fails the check, rather than trace less than ran.
static void refuse(uint64_t addr, const char *why) {
    fprintf(stderr, "ct-qemu-plugin: %#llx: %s\n", (unsigned long long)addr, why);
    _exit(1);
}

static uint64_t s390x_reg(unsigned n, uint64_t insn) {
    g_autoptr(GByteArray) buf = g_byte_array_new();
    if (s390x_regs[n] == NULL || !qemu_plugin_read_register(s390x_regs[n], buf) ||
        buf->len != 8) {
        refuse(insn, "cannot read a general register");
    }
    uint64_t value = 0;
    for (int i = 0; i < 8; i++) {
        value = value << 8 | buf->data[i];
    }
    return value;
}

// The address a base register and a 12-bit displacement name, encoded in 16
// bits, where register 0 stands for no base.
static uint64_t s390x_operand(const unsigned char *bd, uint64_t insn) {
    unsigned base = bd[0] >> 4;
    return (base ? s390x_reg(base, insn) : 0) + ((bd[0] & 0xfu) << 8 | bd[1]);
}

// The storage-to-storage instructions whose accesses qemu's helpers make
// through host pointers, which no memory callback sees: MVC, NC, OC, XC, and
// the rest of the 0xd0s, MVCIN, and MVO, which all encode their operands'
// addresses alike. Qemu does report the accesses of some of the 0xd0s, such as
// CLC, whose operands are then traced twice.
static bool s390x_is_ss(const unsigned char *b) {
    return (b[0] & 0xf0) == 0xd0 || b[0] == 0xe8 || b[0] == 0xf1;
}

// The others qemu hides the accesses of: MVCL, MVCLE, MVCLU, MVPG, MVST,
// MVCOS, and MVCRL, whose length is in a register. Nothing traced runs one, so
// this traces none.
static bool s390x_is_hidden(const unsigned char *b, size_t size) {
    return b[0] == 0x0e || b[0] == 0xa8 || (b[0] == 0xeb && size == 6 && b[5] == 0x8e) ||
           (b[0] == 0xb2 && (b[1] == 0x54 || b[1] == 0x55)) ||
           (b[0] == 0xc8 && (b[1] & 0xf) == 0) || (b[0] == 0xe5 && b[1] == 0x0a);
}

static void s390x_hidden(unsigned int vcpu, void *udata) {
    refuse((uintptr_t)udata, "qemu hides this instruction's memory accesses");
}

// Writes the operands of the storage-to-storage instruction at `udata`, or of
// the one that the EX or EXRL there executes, whose length byte is ORed with
// a register's: qemu runs that without translating it, so no other callback
// sees it.
static void s390x_ss_exec(unsigned int vcpu, void *udata) {
    uint64_t addr = (uintptr_t)udata;
    g_autoptr(GByteArray) code = g_byte_array_new();
    // EX has four bytes, and may end its page. The others have six.
    if (!qemu_plugin_read_memory_vaddr(addr, code, 4) ||
        (code->data[0] != 0x44 && !qemu_plugin_read_memory_vaddr(addr, code, 6))) {
        refuse(addr, "cannot read an instruction");
    }
    unsigned char b[6] = {0};
    memcpy(b, code->data, code->len);
    if (b[0] == 0x44 || b[0] == 0xc6) {
        unsigned r1 = b[1] >> 4, x2 = b[1] & 0xf;
        uint64_t target;
        if (b[0] == 0x44) {
            target = s390x_operand(b + 2, addr) + (x2 ? s390x_reg(x2, addr) : 0);
        } else {
            uint32_t halfwords = (uint32_t)b[2] << 24 | b[3] << 16 | b[4] << 8 | b[5];
            target = addr + 2 * (int64_t)(int32_t)halfwords;
        }
        record('I', 0, target);
        g_byte_array_set_size(code, 0);
        // The target may be a shorter instruction that ends its page, but
        // the opcode is enough to tell.
        if (!qemu_plugin_read_memory_vaddr(target, code, 2)) {
            refuse(addr, "cannot read an executed instruction");
        }
        if (!s390x_is_ss(code->data)) {
            // Qemu translates it, or refuses it, itself.
            return;
        }
        g_byte_array_set_size(code, 0);
        if (!qemu_plugin_read_memory_vaddr(target, code, 6)) {
            refuse(addr, "cannot read an executed instruction");
        }
        memcpy(b, code->data, sizeof b);
        b[1] |= r1 ? s390x_reg(r1, addr) & 0xff : 0;
    }
    record('S', b[1], s390x_operand(b + 2, addr));
    record('S', b[1], s390x_operand(b + 4, addr));
}

// Registers what traces the accesses of the s390x instruction `b` that qemu
// does not report.
static void s390x_insn(struct qemu_plugin_insn *insn, const unsigned char *b, size_t size) {
    void *addr = (void *)(uintptr_t)qemu_plugin_insn_vaddr(insn);
    bool executes = b[0] == 0x44 || (b[0] == 0xc6 && (b[1] & 0xf) == 0);
    qemu_plugin_vcpu_udata_cb_t cb = NULL;
    if (executes || s390x_is_ss(b)) {
        cb = s390x_ss_exec;
    } else if (s390x_is_hidden(b, size)) {
        cb = s390x_hidden;
    }
    if (cb) {
        qemu_plugin_register_vcpu_insn_exec_cond_cb(insn, cb, QEMU_PLUGIN_CB_R_REGS,
                                                    QEMU_PLUGIN_COND_NE, tracing, 0, addr);
    }
}

static void tb_trans(struct qemu_plugin_tb *tb, void *udata) {
    for (size_t i = 0; i < qemu_plugin_tb_n_insns(tb); i++) {
        struct qemu_plugin_insn *insn = qemu_plugin_tb_get_insn(tb, i);
        size_t size = qemu_plugin_insn_size(insn);
        // The longest instruction of any target, x86's, has 15 bytes.
        unsigned char bytes[16] = {0};
        qemu_plugin_insn_data(insn, bytes, sizeof bytes);
        bool start = size == sizeof marks->start && memcmp(bytes, marks->start, size) == 0;
        bool stop = size == sizeof marks->stop && memcmp(bytes, marks->stop, size) == 0;
        if (start || stop) {
            qemu_plugin_register_vcpu_insn_exec_inline_per_vcpu(
                insn, QEMU_PLUGIN_INLINE_STORE_U64, tracing, start);
            continue;
        }
        uint64_t packed = (uint64_t)size << ADDR_BITS | qemu_plugin_insn_vaddr(insn);
        qemu_plugin_register_vcpu_insn_exec_cond_cb(insn, insn_exec, QEMU_PLUGIN_CB_NO_REGS,
                                                    QEMU_PLUGIN_COND_NE, tracing, 0,
                                                    (void *)(uintptr_t)packed);
        qemu_plugin_register_vcpu_mem_cb(insn, mem_access, QEMU_PLUGIN_CB_NO_REGS,
                                         QEMU_PLUGIN_MEM_RW, NULL);
        if (s390x) {
            s390x_insn(insn, bytes, size);
        }
    }
}

static void at_exit(void *udata) {
    fclose(out);
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info,
                                           int argc, char **argv) {
    const char *path = NULL;
    for (int i = 0; i < argc; i++) {
        if (strncmp(argv[i], "out=", 4) == 0) {
            path = argv[i] + 4;
        }
    }
    for (size_t i = 0; i < sizeof MARKS / sizeof *MARKS; i++) {
        if (strcmp(info->target_name, MARKS[i].target) == 0) {
            marks = &MARKS[i];
        }
    }
    if (marks == NULL) {
        fprintf(stderr, "ct-qemu-plugin: no marks for %s\n", info->target_name);
        return -1;
    }
    if (path == NULL || (out = fopen(path, "wb")) == NULL) {
        fprintf(stderr, "ct-qemu-plugin: pass out=<path> to write the trace to\n");
        return -1;
    }
    tracing = qemu_plugin_scoreboard_u64(qemu_plugin_scoreboard_new(sizeof(uint64_t)));
    s390x = strcmp(info->target_name, "s390x") == 0;
    if (s390x) {
        qemu_plugin_register_vcpu_init_cb(id, s390x_vcpu_init, NULL);
    }
    qemu_plugin_register_vcpu_tb_trans_cb(id, tb_trans, NULL);
    qemu_plugin_register_atexit_cb(id, at_exit, NULL);
    return 0;
}
