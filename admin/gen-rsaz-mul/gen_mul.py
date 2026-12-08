import re,sys
name=sys.argv[1] if len(sys.argv)>1 else 'mul'
src=open(f'rind/src/low/x86_64/aws_lc/rsaz_1024_{name}_avx2.linux.s').read().splitlines()
R=lambda t:'.'+t.lstrip('%').replace('ymm','xmm').replace('r8d','r8').replace('r14d','r14').replace('eax','rax').replace('r12d','r12')
def ev(e): return eval(e) if e else 0
def mem(t):
    mm=re.fullmatch(r'([-+\d]*)\(%(\w+)\)',t); assert mm,t
    d=ev(mm.group(1)); return f"(m .{mm.group(2)} ({d}))" if d<0 else f"(m .{mm.group(2)} {d})"
def isreg(t): return t.startswith('%')
def imm(t): return ev(t[1:]) if not t[1:].startswith('0x') else int(t[1:],16)
out=[]  # list of (line, instr)
pad=0
for i,l in enumerate(src,1):
    l=l.split('#')[0].strip()
    if not l: continue
    if l.startswith('.byte'):
        bs=[x.strip() for x in l[5:].split(',')]
        if bs==['0xf3','0xc3']: out.append((i,'RET')); continue
        assert all(x=='0x67' for x in bs); pad=len(bs); continue
    if l.startswith('.align'): out.append((i,'ALIGN '+l.split()[1])); continue
    if l.startswith('.'): 
        if l.endswith(':'): out.append((i,'LABEL '+l[:-1]))
        continue
    op,args=(l.split(None,1)+[''])[:2]; a=[x.strip() for x in re.split(r',(?![^(]*\))',args)] if args else []
    def V(o): return f"vop ({o})"
    if op=='leaq' and a[1]=='%rsp': s=f".leaRsp {mem(a[0])}"
    elif op=='leaq': s=f".lea {R(a[1])} {mem(a[0])}"
    elif op=='pushq': s=f".push {R(a[0])}"
    elif op=='movq' and a[0]=='%rax' and a[1]=='%rbp' and False: pass
    elif op in('movq','addq','subq','andq','xorq') and a[1]=='%rsp':
        o={'subq':'sub','andq':'and','addq':'add'}[op]; v=imm(a[0])&0xffffffff; s=f".aluRsp .{o} 0x{v:X}"
    elif op=='movq' and a[0].startswith('%xmm'): s=f".vmovqR {R(a[1])} {R(a[0])}"
    elif op=='vmovq' and a[0].startswith('%xmm'): s=f".vmovqR {R(a[1])} {R(a[0])}"
    elif op=='vmovq' and a[1].startswith('%xmm'): s=V(f".vmovq {R(a[1])} {R(a[0])}")
    elif op=='movq' and '(' in a[0]: s=f".vg (.mov {R(a[1])} (.mem {mem(a[0])}))"
    elif op=='movq' and '(' in a[1]: s=f".vg (.store {mem(a[1])} {R(a[0])})"
    elif op=='movq': s=f".vg (.mov {R(a[1])} (.reg {R(a[0])}))"
    elif op=='movl' and a[0].startswith('$'): s=f".vg (.mov32 {R(a[1])} (.imm {imm(a[0])}))"
    elif op in('addq','subq','andq','xorq'):
        o=op[:-1]
        if a[0].startswith('$'): src_=f"(.imm ({imm(a[0])}))"
        elif '(' in a[0]: src_=f"(.mem {mem(a[0])})"
        else: src_=f"(.reg {R(a[0])})"
        s=f".vg (.alu .{o} {R(a[1])} {src_})"
    elif op=='andl': s=f".vg (.alu32 .and {R(a[1])} (.imm {hex(imm(a[0]))}))"
    elif op in('shrq','shlq'): s=f".vg (.shift .{op[:3]} {R(a[1])} {imm(a[0])})"
    elif op=='imulq' and '(' in a[0]: s=f".imulMem {R(a[1])} {mem(a[0])}"
    elif op=='imull': s=f".imul32 {R(a[1])} {R(a[0])}"
    elif op=='cmovnzq': s=f".cmov (.vg .ne) {R(a[1])} {R(a[0])}"
    elif op=='decl': s=f".dec32 {R(a[0])}"
    elif op=='vzeroall': s=".vzeroall"
    elif op=='vzeroupper': s=V(".vzeroupper")
    elif op=='vmovdqu' and '{and_mask}' in a[0]: s=f".rip (.vmovdqu .l256 {R(a[1])}) andMaskName andMask"
    elif op=='vmovdqu' and '(' in a[0]: s=f".vg (.vmovdquLoad .l256 {R(a[1])} {mem(a[0])})"
    elif op=='vmovdqu' and '(' in a[1]: s=f".vg (.vmovdquStore .l256 {mem(a[1])} {R(a[0])})"
    elif op=='vmovdqa': s=V(f".vmovdqa .l256 {R(a[1])} {R(a[0])}")
    elif op=='vmovd': s=f".vmovd {R(a[1])} {R(a[0])}"
    elif op=='vpbroadcastq' and '(' in a[0]: s=f".vpbroadcastqLoad {R(a[1])} {mem(a[0])}"
    elif op=='vpbroadcastq': s=V(f".vpbroadcastq .l256 {R(a[1])} {R(a[0])}")
    elif op in('vpaddq','vpmuludq','vpand','vpxor'):
        if '(' in a[0]: s=f".vg (.vbinLoad .{op} .l256 {R(a[2])} {R(a[1])} {mem(a[0])})"
        else: s=V(f".vbin .{op} .l256 {R(a[2])} {R(a[1])} {R(a[0])}")
    elif op=='vpsrlq': s=V(f".vshift .psrlq .l256 {R(a[2])} {R(a[1])} {imm(a[0])}")
    elif op=='vpsllq': s=V(f".vshift .psllq .l256 {R(a[2])} {R(a[1])} {imm(a[0])}")
    elif op=='vpermq': s=V(f".vpermq {R(a[2])} {R(a[1])} 0x{imm(a[0]):02X}")
    elif op=='vpblendd': s=V(f".vpblendd .l256 {R(a[3])} {R(a[2])} {R(a[1])} 0x{imm(a[0]):02X}")
    elif op in('jz','jnz','jmp'): s=f"{op.upper()} {a[0]}"
    else: sys.exit(f'unknown {i}: {l}')
    if pad:
        mm=re.fullmatch(r'\.vg \((.*)\)',s); assert mm,s; s=f".pad {pad} ({mm.group(1)})"; pad=0
    out.append((i,s))
for i,s in out: print(i,s)
