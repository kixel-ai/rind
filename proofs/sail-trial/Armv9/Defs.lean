-- SPDX-License-Identifier: BSD-3-Clause-Clear
-- Copyright (c) 2023 Arm Limited (or its affiliates), Thomas Bauereiss,
-- Brian Campbell, Alasdair Armstrong, Alastair Reid, Peter Sewell
-- See admin/sail/LICENSE. Written by proofs/sail-trial/trial: do not edit.
module
public import Sail
@[expose] public section

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail

namespace Armv9

inductive exception where
  | Error_Undefined (_ : Unit)
  | Error_See (_ : String)
  | Error_ImplementationDefined (_ : String)
  | Error_ReservedEncoding (_ : Unit)
  | Error_ExceptionTaken (_ : Unit)
  | Error_Unpredictable (_ : Unit)
  | Error_ConstrainedUnpredictable (_ : Unit)
  | Error_SError (_ : Bool)
  deriving Inhabited, BEq, Repr
  open exception

abbrev is_VL (k_vl : Int) : Bool := List.elem k_vl [128, 256, 512, 1024, 2048]

inductive Feature where | FEAT_AA32EL0 | FEAT_AA32EL1 | FEAT_AA32EL2 | FEAT_AA32EL3 | FEAT_AA64EL0 | FEAT_AA64EL1 | FEAT_AA64EL2 | FEAT_AA64EL3 | FEAT_EL0 | FEAT_EL1 | FEAT_EL2 | FEAT_EL3 | FEAT_AES | FEAT_AdvSIMD | FEAT_CSV2_1p1 | FEAT_CSV2_1p2 | FEAT_CSV2_2 | FEAT_CSV2_3 | FEAT_DoubleLock | FEAT_ETMv4 | FEAT_ETMv4p1 | FEAT_ETMv4p2 | FEAT_ETMv4p3 | FEAT_ETMv4p4 | FEAT_ETMv4p5 | FEAT_ETMv4p6 | FEAT_ETS2 | FEAT_FP | FEAT_GICv3 | FEAT_GICv3_LEGACY | FEAT_GICv3_TDIR | FEAT_GICv3p1 | FEAT_GICv4 | FEAT_GICv4p1 | FEAT_IVIPT | FEAT_PCSRv8 | FEAT_PMULL | FEAT_PMUv3 | FEAT_PMUv3_EXT | FEAT_PMUv3_EXT32 | FEAT_SHA1 | FEAT_SHA256 | FEAT_TRC_EXT | FEAT_TRC_SR | FEAT_nTLBPA | FEAT_CRC32 | FEAT_Debugv8p1 | FEAT_HAFDBS | FEAT_HPDS | FEAT_LOR | FEAT_LSE | FEAT_PAN | FEAT_PMUv3p1 | FEAT_RDM | FEAT_VHE | FEAT_VMID16 | FEAT_AA32BF16 | FEAT_AA32HPD | FEAT_AA32I8MM | FEAT_ASMv8p2 | FEAT_DPB | FEAT_Debugv8p2 | FEAT_EDHSR | FEAT_F32MM | FEAT_F64MM | FEAT_FP16 | FEAT_HPDS2 | FEAT_I8MM | FEAT_IESB | FEAT_LPA | FEAT_LSMAOC | FEAT_LVA | FEAT_MPAM | FEAT_PAN2 | FEAT_PCSRv8p2 | FEAT_RAS | FEAT_SHA3 | FEAT_SHA512 | FEAT_SM3 | FEAT_SM4 | FEAT_SPE | FEAT_SVE | FEAT_TTCNP | FEAT_UAO | FEAT_VPIPT | FEAT_XNX | FEAT_CCIDX | FEAT_CONSTPACFIELD | FEAT_EPAC | FEAT_FCMA | FEAT_FPAC | FEAT_FPACCOMBINE | FEAT_JSCVT | FEAT_LRCPC | FEAT_NV | FEAT_PACIMP | FEAT_PACQARMA3 | FEAT_PACQARMA5 | FEAT_PAuth | FEAT_SPEv1p1 | FEAT_AMUv1 | FEAT_BBM | FEAT_CNTSC | FEAT_DIT | FEAT_Debugv8p4 | FEAT_DotProd | FEAT_DoubleFault | FEAT_FHM | FEAT_FlagM | FEAT_IDST | FEAT_LRCPC2 | FEAT_LSE2 | FEAT_NV2 | FEAT_PMUv3p4 | FEAT_RASSAv1p1 | FEAT_RASv1p1 | FEAT_S2FWB | FEAT_SEL2 | FEAT_TLBIOS | FEAT_TLBIRANGE | FEAT_TRF | FEAT_TTL | FEAT_TTST | FEAT_BTI | FEAT_CSV2 | FEAT_CSV3 | FEAT_DPB2 | FEAT_E0PD | FEAT_EVT | FEAT_ExS | FEAT_FRINTTS | FEAT_FlagM2 | FEAT_GTG | FEAT_MTE | FEAT_MTE2 | FEAT_PMUv3p5 | FEAT_RNG | FEAT_RNG_TRAP | FEAT_SB | FEAT_SPECRES | FEAT_SSBS | FEAT_SSBS2 | FEAT_AMUv1p1 | FEAT_BF16 | FEAT_DGH | FEAT_ECV | FEAT_FGT | FEAT_HPMN0 | FEAT_MPAMv0p1 | FEAT_MPAMv1p1 | FEAT_MTPMU | FEAT_PAuth2 | FEAT_TWED | FEAT_AFP | FEAT_EBF16 | FEAT_HCX | FEAT_LPA2 | FEAT_LS64 | FEAT_LS64_ACCDATA | FEAT_LS64_V | FEAT_MTE3 | FEAT_PAN3 | FEAT_PMUv3p7 | FEAT_RPRES | FEAT_SPEv1p2 | FEAT_WFxT | FEAT_XS | FEAT_CMOW | FEAT_Debugv8p8 | FEAT_GICv3_NMI | FEAT_HBC | FEAT_MOPS | FEAT_NMI | FEAT_PMUv3_EXT64 | FEAT_PMUv3_TH | FEAT_PMUv3p8 | FEAT_SCTLR2 | FEAT_SPEv1p3 | FEAT_TCR2 | FEAT_TIDCP1 | FEAT_ADERR | FEAT_AIE | FEAT_ANERR | FEAT_CLRBHB | FEAT_CSSC | FEAT_Debugv8p9 | FEAT_DoubleFault2 | FEAT_ECBHB | FEAT_FGT2 | FEAT_HAFT | FEAT_LRCPC3 | FEAT_MTE4 | FEAT_MTE_ASYM_FAULT | FEAT_MTE_ASYNC | FEAT_MTE_CANONICAL_TAGS | FEAT_MTE_NO_ADDRESS_TAGS | FEAT_MTE_PERM | FEAT_MTE_STORE_ONLY | FEAT_MTE_TAGGED_FAR | FEAT_PCSRv8p9 | FEAT_PFAR | FEAT_PMUv3_EDGE | FEAT_PMUv3_ICNTR | FEAT_PMUv3_SS | FEAT_PMUv3p9 | FEAT_PRFMSLC | FEAT_RASSAv2 | FEAT_RASv2 | FEAT_RPRFM | FEAT_S1PIE | FEAT_S1POE | FEAT_S2PIE | FEAT_S2POE | FEAT_SPECRES2 | FEAT_SPE_CRR | FEAT_SPE_FDS | FEAT_SPEv1p4 | FEAT_SPMU | FEAT_THE | FEAT_DoPD | FEAT_ETE | FEAT_SVE2 | FEAT_SVE_AES | FEAT_SVE_BitPerm | FEAT_SVE_PMULL128 | FEAT_SVE_SHA3 | FEAT_SVE_SM4 | FEAT_TME | FEAT_TRBE | FEAT_ETEv1p1 | FEAT_BRBE | FEAT_ETEv1p2 | FEAT_RME | FEAT_SME | FEAT_SME_F64F64 | FEAT_SME_FA64 | FEAT_SME_I16I64 | FEAT_BRBEv1p1 | FEAT_MEC | FEAT_SME2 | FEAT_ABLE | FEAT_CHK | FEAT_D128 | FEAT_EBEP | FEAT_ETEv1p3 | FEAT_GCS | FEAT_ITE | FEAT_LSE128 | FEAT_LVA3 | FEAT_SEBEP | FEAT_SME2p1 | FEAT_SME_F16F16 | FEAT_SVE2p1 | FEAT_SVE_B16B16 | FEAT_SYSINSTR128 | FEAT_SYSREG128 | FEAT_TRBE_EXT | FEAT_TRBE_MPAM
  deriving BEq, Inhabited, Repr
  open Feature

inductive ArchVersion where | v8Ap0 | v8Ap1 | v8Ap2 | v8Ap3 | v8Ap4 | v8Ap5 | v8Ap6 | v8Ap7 | v8Ap8 | v8Ap9 | v9Ap0 | v9Ap1 | v9Ap2 | v9Ap3 | v9Ap4
  deriving BEq, Inhabited, Repr
  open ArchVersion

inductive SecurityState where | SS_NonSecure | SS_Root | SS_Realm | SS_Secure
  deriving BEq, Inhabited, Repr
  open SecurityState

structure ProcState where
  N : (BitVec 1)
  Z : (BitVec 1)
  C : (BitVec 1)
  V : (BitVec 1)
  D : (BitVec 1)
  A : (BitVec 1)
  I : (BitVec 1)
  F : (BitVec 1)
  EXLOCK : (BitVec 1)
  PAN : (BitVec 1)
  UAO : (BitVec 1)
  DIT : (BitVec 1)
  TCO : (BitVec 1)
  PM : (BitVec 1)
  PPEND : (BitVec 1)
  BTYPE : (BitVec 2)
  ZA : (BitVec 1)
  SM : (BitVec 1)
  ALLINT : (BitVec 1)
  SS : (BitVec 1)
  IL : (BitVec 1)
  EL : (BitVec 2)
  nRW : (BitVec 1)
  SP : (BitVec 1)
  Q : (BitVec 1)
  GE : (BitVec 4)
  SSBS : (BitVec 1)
  IT : (BitVec 8)
  J : (BitVec 1)
  T : (BitVec 1)
  E : (BitVec 1)
  M : (BitVec 5)
  deriving BEq, Inhabited, Repr

inductive WFxType where | WFxType_WFE | WFxType_WFI | WFxType_WFET | WFxType_WFIT
  deriving BEq, Inhabited, Repr
  open WFxType

abbrev PARTIDtype := (BitVec 16)

abbrev PMGtype := (BitVec 8)

inductive PARTIDspaceType where | PIdSpace_Secure | PIdSpace_Root | PIdSpace_Realm | PIdSpace_NonSecure
  deriving BEq, Inhabited, Repr
  open PARTIDspaceType

structure MPAMinfo where
  mpam_sp : PARTIDspaceType
  partid : PARTIDtype
  pmg : PMGtype
  deriving BEq, Inhabited, Repr

inductive AccessType where | AccessType_IFETCH | AccessType_GPR | AccessType_ASIMD | AccessType_SVE | AccessType_SME | AccessType_IC | AccessType_DC | AccessType_DCZero | AccessType_AT | AccessType_NV2 | AccessType_SPE | AccessType_GCS | AccessType_GPTW | AccessType_TTW
  deriving BEq, Inhabited, Repr
  open AccessType

inductive MemOp where | MemOp_LOAD | MemOp_STORE | MemOp_PREFETCH
  deriving BEq, Inhabited, Repr
  open MemOp

inductive VARange where | VARange_LOWER | VARange_UPPER
  deriving BEq, Inhabited, Repr
  open VARange

inductive MemAtomicOp where | MemAtomicOp_GCSSS1 | MemAtomicOp_ADD | MemAtomicOp_BIC | MemAtomicOp_EOR | MemAtomicOp_ORR | MemAtomicOp_SMAX | MemAtomicOp_SMIN | MemAtomicOp_UMAX | MemAtomicOp_UMIN | MemAtomicOp_SWP | MemAtomicOp_CAS
  deriving BEq, Inhabited, Repr
  open MemAtomicOp

inductive CacheOp where | CacheOp_Clean | CacheOp_Invalidate | CacheOp_CleanInvalidate
  deriving BEq, Inhabited, Repr
  open CacheOp

inductive CacheOpScope where | CacheOpScope_SetWay | CacheOpScope_PoU | CacheOpScope_PoC | CacheOpScope_PoE | CacheOpScope_PoP | CacheOpScope_PoDP | CacheOpScope_PoPA | CacheOpScope_ALLU | CacheOpScope_ALLUIS
  deriving BEq, Inhabited, Repr
  open CacheOpScope

inductive CacheType where | CacheType_Data | CacheType_Tag | CacheType_Data_Tag | CacheType_Instruction
  deriving BEq, Inhabited, Repr
  open CacheType

structure AccessDescriptor where
  acctype : AccessType
  el : (BitVec 2)
  ss : SecurityState
  acqsc : Bool
  acqpc : Bool
  relsc : Bool
  limitedordered : Bool
  exclusive : Bool
  atomicop : Bool
  modop : MemAtomicOp
  nontemporal : Bool
  read : Bool
  write : Bool
  cacheop : CacheOp
  opscope : CacheOpScope
  cachetype : CacheType
  pan : Bool
  transactional : Bool
  nonfault : Bool
  firstfault : Bool
  first : Bool
  contiguous : Bool
  streamingsve : Bool
  ls64 : Bool
  mops : Bool
  rcw : Bool
  rcws : Bool
  toplevel : Bool
  varange : VARange
  a32lsmd : Bool
  tagchecked : Bool
  tagaccess : Bool
  mpam : MPAMinfo
  deriving BEq, Inhabited, Repr

inductive Unpredictable where | Unpredictable_VMSR | Unpredictable_WBOVERLAPLD | Unpredictable_WBOVERLAPST | Unpredictable_LDPOVERLAP | Unpredictable_BASEOVERLAP | Unpredictable_DATAOVERLAP | Unpredictable_DEVPAGE2 | Unpredictable_INSTRDEVICE | Unpredictable_RESCPACR | Unpredictable_RESMAIR | Unpredictable_S1CTAGGED | Unpredictable_S2RESMEMATTR | Unpredictable_RESTEXCB | Unpredictable_RESPRRR | Unpredictable_RESDACR | Unpredictable_RESVTCRS | Unpredictable_RESTnSZ | Unpredictable_RESTCF | Unpredictable_DEVICETAGSTORE | Unpredictable_OORTnSZ | Unpredictable_LARGEIPA | Unpredictable_ESRCONDPASS | Unpredictable_ILZEROIT | Unpredictable_ILZEROT | Unpredictable_BPVECTORCATCHPRI | Unpredictable_VCMATCHHALF | Unpredictable_VCMATCHDAPA | Unpredictable_WPMASKANDBAS | Unpredictable_WPBASCONTIGUOUS | Unpredictable_RESWPMASK | Unpredictable_WPMASKEDBITS | Unpredictable_RESBPWPCTRL | Unpredictable_BPNOTIMPL | Unpredictable_RESBPTYPE | Unpredictable_RESMDSELR | Unpredictable_BPNOTCTXCMP | Unpredictable_BPMATCHHALF | Unpredictable_BPMISMATCHHALF | Unpredictable_BPLINKINGDISABLED | Unpredictable_RESBPMASK | Unpredictable_BPMASK | Unpredictable_BPMASKEDBITS | Unpredictable_BPLINKEDADDRMATCH | Unpredictable_RESTARTALIGNPC | Unpredictable_RESTARTZEROUPPERPC | Unpredictable_ZEROUPPER | Unpredictable_ERETZEROUPPERPC | Unpredictable_A32FORCEALIGNPC | Unpredictable_SMD | Unpredictable_NONFAULT | Unpredictable_SVEZEROUPPER | Unpredictable_SVELDNFDATA | Unpredictable_SVELDNFZERO | Unpredictable_CHECKSPNONEACTIVE | Unpredictable_SMEZEROUPPER | Unpredictable_NVNV1 | Unpredictable_Shareability | Unpredictable_AFUPDATE | Unpredictable_DBUPDATE | Unpredictable_IESBinDebug | Unpredictable_BADPMSFCR | Unpredictable_ZEROBTYPE | Unpredictable_EL2TIMESTAMP | Unpredictable_EL1TIMESTAMP | Unpredictable_RESERVEDNSxB | Unpredictable_WFxTDEBUG | Unpredictable_LS64UNSUPPORTED | Unpredictable_MISALIGNEDATOMIC | Unpredictable_CLEARERRITEZERO | Unpredictable_ALUEXCEPTIONRETURN | Unpredictable_IGNORETRAPINDEBUG | Unpredictable_DBGxVR_RESS | Unpredictable_PMUEVENTCOUNTER | Unpredictable_PMSCR_PCT | Unpredictable_CounterReservedForEL2 | Unpredictable_BRBFILTRATE | Unpredictable_MOPSOVERLAP31 | Unpredictable_STOREONLYTAGCHECKEDCAS | Unpredictable_RESTC
  deriving BEq, Inhabited, Repr
  open Unpredictable

inductive Constraint where | Constraint_NONE | Constraint_UNKNOWN | Constraint_UNDEF | Constraint_UNDEFEL0 | Constraint_NOP | Constraint_TRUE | Constraint_FALSE | Constraint_DISABLED | Constraint_UNCOND | Constraint_COND | Constraint_ADDITIONAL_DECODE | Constraint_WBSUPPRESS | Constraint_FAULT | Constraint_LIMITED_ATOMICITY | Constraint_NVNV1_00 | Constraint_NVNV1_01 | Constraint_NVNV1_11 | Constraint_EL1TIMESTAMP | Constraint_EL2TIMESTAMP | Constraint_OSH | Constraint_ISH | Constraint_NSH | Constraint_NC | Constraint_WT | Constraint_WB | Constraint_FORCE | Constraint_FORCENOSLCHECK | Constraint_MAPTOALLOCATED | Constraint_PMSCR_PCT_VIRT
  deriving BEq, Inhabited, Repr
  open Constraint

inductive BranchType where | BranchType_DIRCALL | BranchType_INDCALL | BranchType_ERET | BranchType_DBGEXIT | BranchType_RET | BranchType_DIR | BranchType_INDIR | BranchType_EXCEPTION | BranchType_TMFAIL | BranchType_RESET | BranchType_UNKNOWN
  deriving BEq, Inhabited, Repr
  open BranchType

abbrev MAX_VL  : Int := 2048

inductive SMEExceptionType where | SMEExceptionType_AccessTrap | SMEExceptionType_Streaming | SMEExceptionType_NotStreaming | SMEExceptionType_InactiveZA | SMEExceptionType_InaccessibleZT0
  deriving BEq, Inhabited, Repr
  open SMEExceptionType

inductive GCSInstruction where | GCSInstType_PRET | GCSInstType_POPM | GCSInstType_PRETAA | GCSInstType_PRETAB | GCSInstType_SS1 | GCSInstType_SS2 | GCSInstType_POPCX | GCSInstType_POPX
  deriving BEq, Inhabited, Repr
  open GCSInstruction

structure TMState where
  depth : Int
  Rt : Int
  nPC : (BitVec 64)
  X : (Vector (BitVec 64) 31)
  Z : (Vector (BitVec 2048) 32)
  P : (Vector (BitVec 256) 16)
  FFR : (BitVec 256)
  SP : (BitVec 64)
  FPCR : (BitVec 64)
  FPSR : (BitVec 64)
  ICC_PMR_EL1 : (BitVec 64)
  GCSPR_ELx : (BitVec 64)
  nzcv : (BitVec 4)
  D : (BitVec 1)
  A : (BitVec 1)
  I : (BitVec 1)
  F : (BitVec 1)
  deriving BEq, Inhabited, Repr

inductive TMFailure where | TMFailure_CNCL | TMFailure_DBG | TMFailure_ERR | TMFailure_NEST | TMFailure_SIZE | TMFailure_MEM | TMFailure_TRIVIAL | TMFailure_IMP
  deriving BEq, Inhabited, Repr
  open TMFailure

inductive OpType where | OpType_Load | OpType_Store | OpType_LoadAtomic | OpType_Branch | OpType_Other
  deriving BEq, Inhabited, Repr
  open OpType

inductive CountOp where | CountOp_CLZ | CountOp_CLS | CountOp_CNT
  deriving BEq, Inhabited, Repr
  open CountOp

inductive ExtendType where | ExtendType_SXTB | ExtendType_SXTH | ExtendType_SXTW | ExtendType_SXTX | ExtendType_UXTB | ExtendType_UXTH | ExtendType_UXTW | ExtendType_UXTX
  deriving BEq, Inhabited, Repr
  open ExtendType

inductive MoveWideOp where | MoveWideOp_N | MoveWideOp_Z | MoveWideOp_K
  deriving BEq, Inhabited, Repr
  open MoveWideOp

inductive ShiftType where | ShiftType_LSL | ShiftType_LSR | ShiftType_ASR | ShiftType_ROR
  deriving BEq, Inhabited, Repr
  open ShiftType

inductive LogicalOp where | LogicalOp_AND | LogicalOp_EOR | LogicalOp_ORR
  deriving BEq, Inhabited, Repr
  open LogicalOp

inductive SystemHintOp where | SystemHintOp_NOP | SystemHintOp_YIELD | SystemHintOp_WFE | SystemHintOp_WFI | SystemHintOp_SEV | SystemHintOp_SEVL | SystemHintOp_DGH | SystemHintOp_ESB | SystemHintOp_PSB | SystemHintOp_TSB | SystemHintOp_BTI | SystemHintOp_WFET | SystemHintOp_WFIT | SystemHintOp_CLRBHB | SystemHintOp_GCSB | SystemHintOp_CHKFEAT | SystemHintOp_CSDB
  deriving BEq, Inhabited, Repr
  open SystemHintOp

inductive VBitOp where | VBitOp_VBIF | VBitOp_VBIT | VBitOp_VBSL | VBitOp_VEOR
  deriving BEq, Inhabited, Repr
  open VBitOp

inductive ImmediateOp where | ImmediateOp_MOVI | ImmediateOp_MVNI | ImmediateOp_ORR | ImmediateOp_BIC
  deriving BEq, Inhabited, Repr
  open ImmediateOp

inductive ReduceOp where | ReduceOp_FMINNUM | ReduceOp_FMAXNUM | ReduceOp_FMIN | ReduceOp_FMAX | ReduceOp_FADD | ReduceOp_ADD
  deriving BEq, Inhabited, Repr
  open ReduceOp

abbrev EDSCR_Type := (BitVec 32)

inductive Register : Type where
  | HCRX_EL2
  | GCSCRE0_EL1
  | SCTLR_EL3
  | SCTLR_EL1
  | SCTLR_EL2
  | GCSCR_EL3
  | GCSCR_EL2
  | GCSCR_EL1
  | SP_EL3
  | SP_EL2
  | SP_EL1
  | SP_EL0
  | CPTR_EL3
  | CPTR_EL2
  | CPACR_EL1
  | SMCR_EL3
  | SMCR_EL2
  | SMCR_EL1
  | ZCR_EL3
  | ZCR_EL2
  | ZCR_EL1
  | TCR_EL3
  | TCR_EL2
  | TCR_EL1
  | _EDSCR
  | MDCCSR_EL0
  | __max_implemented_smeveclen
  | __sme_only
  | __setg_mops_option_a_supported
  | __set_mops_option_a_supported
  | __mte_implemented
  | __mpam_major
  | __mpam_frac
  | __isb_is_branch
  | __has_sme_priority_control
  | __feat_rpres
  | __empam_tidr_implemented
  | __empam_sdeflt_implemented
  | __empam_force_ns_implemented
  | __empam_force_ns_RAO
  | __cpyf_mops_option_a_supported
  | __cpy_mops_option_a_supported
  | __apply_effective_shareability
  | SCR
  | SCR_EL3
  | HCR_EL2
  | __highest_el_aarch32
  | __BranchTaken
  | Branchtypetaken
  | SPESampleEvents
  | SPESampleSubclassValid
  | SPESampleSubclass
  | SPESampleClass
  | SPESampleOpType
  | SPESampleInFlight
  | TSTATE
  | FPSR
  | FPCR
  | _Z
  | BTypeNext
  | InGuardedPage
  | _PC
  | R30
  | R29
  | R28
  | R27
  | R26
  | R25
  | R24
  | R23
  | R22
  | R21
  | R20
  | R19
  | R18
  | R17
  | R16
  | R15
  | R14
  | R13
  | R12
  | R11
  | R10
  | R9
  | R8
  | R7
  | R6
  | R5
  | R4
  | R3
  | R2
  | R1
  | R0
  | PSTATE
  | FeatureImpl
  | FEAT_SYSREG128_IMPLEMENTED
  | FEAT_SYSINSTR128_IMPLEMENTED
  | FEAT_LVA3_IMPLEMENTED
  | FEAT_LSE128_IMPLEMENTED
  | FEAT_D128_IMPLEMENTED
  | FEAT_BRBEv1p1_IMPLEMENTED
  | FEAT_SME_FA64_IMPLEMENTED
  | FEAT_SME_IMPLEMENTED
  | FEAT_RME_IMPLEMENTED
  | FEAT_BRBE_IMPLEMENTED
  | FEAT_THE_IMPLEMENTED
  | FEAT_S2POE_IMPLEMENTED
  | FEAT_S2PIE_IMPLEMENTED
  | FEAT_S1POE_IMPLEMENTED
  | FEAT_S1PIE_IMPLEMENTED
  | FEAT_MTE_STORE_ONLY_IMPLEMENTED
  | FEAT_MTE_PERM_IMPLEMENTED
  | FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED
  | FEAT_MTE4_IMPLEMENTED
  | FEAT_CLRBHB_IMPLEMENTED
  | FEAT_TCR2_IMPLEMENTED
  | FEAT_SCTLR2_IMPLEMENTED
  | FEAT_PMUv3_TH_IMPLEMENTED
  | FEAT_WFxT_IMPLEMENTED
  | FEAT_PAN3_IMPLEMENTED
  | FEAT_MTE3_IMPLEMENTED
  | FEAT_LS64_V_IMPLEMENTED
  | FEAT_LS64_ACCDATA_IMPLEMENTED
  | FEAT_LS64_IMPLEMENTED
  | FEAT_LPA2_IMPLEMENTED
  | FEAT_RNG_IMPLEMENTED
  | FEAT_NV2_IMPLEMENTED
  | FEAT_CNTSC_IMPLEMENTED
  | FEAT_PACQARMA5_IMPLEMENTED
  | FEAT_PACQARMA3_IMPLEMENTED
  | FEAT_PACIMP_IMPLEMENTED
  | FEAT_NV_IMPLEMENTED
  | FEAT_EPAC_IMPLEMENTED
  | FEAT_CONSTPACFIELD_IMPLEMENTED
  | FEAT_SM4_IMPLEMENTED
  | FEAT_SM3_IMPLEMENTED
  | FEAT_SHA512_IMPLEMENTED
  | FEAT_SHA3_IMPLEMENTED
  | FEAT_MPAM_IMPLEMENTED
  | FEAT_FP16_IMPLEMENTED
  | FEAT_AA32HPD_IMPLEMENTED
  | FEAT_VMID16_IMPLEMENTED
  | FEAT_SHA256_IMPLEMENTED
  | FEAT_SHA1_IMPLEMENTED
  | FEAT_PMULL_IMPLEMENTED
  | FEAT_AES_IMPLEMENTED
  | SEE
  deriving DecidableEq, Hashable, Repr
open Register

abbrev RegisterType : Register → Type
  | .HCRX_EL2 => (BitVec 64)
  | .GCSCRE0_EL1 => (BitVec 64)
  | .SCTLR_EL3 => (BitVec 64)
  | .SCTLR_EL1 => (BitVec 64)
  | .SCTLR_EL2 => (BitVec 64)
  | .GCSCR_EL3 => (BitVec 64)
  | .GCSCR_EL2 => (BitVec 64)
  | .GCSCR_EL1 => (BitVec 64)
  | .SP_EL3 => (BitVec 64)
  | .SP_EL2 => (BitVec 64)
  | .SP_EL1 => (BitVec 64)
  | .SP_EL0 => (BitVec 64)
  | .CPTR_EL3 => (BitVec 64)
  | .CPTR_EL2 => (BitVec 64)
  | .CPACR_EL1 => (BitVec 64)
  | .SMCR_EL3 => (BitVec 64)
  | .SMCR_EL2 => (BitVec 64)
  | .SMCR_EL1 => (BitVec 64)
  | .ZCR_EL3 => (BitVec 64)
  | .ZCR_EL2 => (BitVec 64)
  | .ZCR_EL1 => (BitVec 64)
  | .TCR_EL3 => (BitVec 64)
  | .TCR_EL2 => (BitVec 64)
  | .TCR_EL1 => (BitVec 64)
  | ._EDSCR => (BitVec 32)
  | .MDCCSR_EL0 => (BitVec 64)
  | .__max_implemented_smeveclen => Int
  | .__sme_only => Bool
  | .__setg_mops_option_a_supported => Bool
  | .__set_mops_option_a_supported => Bool
  | .__mte_implemented => (BitVec 4)
  | .__mpam_major => (BitVec 4)
  | .__mpam_frac => (BitVec 4)
  | .__isb_is_branch => Bool
  | .__has_sme_priority_control => Bool
  | .__feat_rpres => Bool
  | .__empam_tidr_implemented => Bool
  | .__empam_sdeflt_implemented => Bool
  | .__empam_force_ns_implemented => Bool
  | .__empam_force_ns_RAO => Bool
  | .__cpyf_mops_option_a_supported => Bool
  | .__cpy_mops_option_a_supported => Bool
  | .__apply_effective_shareability => Bool
  | .SCR => (BitVec 32)
  | .SCR_EL3 => (BitVec 64)
  | .HCR_EL2 => (BitVec 64)
  | .__highest_el_aarch32 => Bool
  | .__BranchTaken => Bool
  | .Branchtypetaken => BranchType
  | .SPESampleEvents => (BitVec 64)
  | .SPESampleSubclassValid => Bool
  | .SPESampleSubclass => (BitVec 8)
  | .SPESampleClass => (BitVec 2)
  | .SPESampleOpType => OpType
  | .SPESampleInFlight => Bool
  | .TSTATE => TMState
  | .FPSR => (BitVec 64)
  | .FPCR => (BitVec 64)
  | ._Z => (Vector (BitVec 2048) 32)
  | .BTypeNext => (BitVec 2)
  | .InGuardedPage => Bool
  | ._PC => (BitVec 64)
  | .R30 => (BitVec 64)
  | .R29 => (BitVec 64)
  | .R28 => (BitVec 64)
  | .R27 => (BitVec 64)
  | .R26 => (BitVec 64)
  | .R25 => (BitVec 64)
  | .R24 => (BitVec 64)
  | .R23 => (BitVec 64)
  | .R22 => (BitVec 64)
  | .R21 => (BitVec 64)
  | .R20 => (BitVec 64)
  | .R19 => (BitVec 64)
  | .R18 => (BitVec 64)
  | .R17 => (BitVec 64)
  | .R16 => (BitVec 64)
  | .R15 => (BitVec 64)
  | .R14 => (BitVec 64)
  | .R13 => (BitVec 64)
  | .R12 => (BitVec 64)
  | .R11 => (BitVec 64)
  | .R10 => (BitVec 64)
  | .R9 => (BitVec 64)
  | .R8 => (BitVec 64)
  | .R7 => (BitVec 64)
  | .R6 => (BitVec 64)
  | .R5 => (BitVec 64)
  | .R4 => (BitVec 64)
  | .R3 => (BitVec 64)
  | .R2 => (BitVec 64)
  | .R1 => (BitVec 64)
  | .R0 => (BitVec 64)
  | .PSTATE => ProcState
  | .FeatureImpl => (Vector Bool 259)
  | .FEAT_SYSREG128_IMPLEMENTED => Bool
  | .FEAT_SYSINSTR128_IMPLEMENTED => Bool
  | .FEAT_LVA3_IMPLEMENTED => Bool
  | .FEAT_LSE128_IMPLEMENTED => Bool
  | .FEAT_D128_IMPLEMENTED => Bool
  | .FEAT_BRBEv1p1_IMPLEMENTED => Bool
  | .FEAT_SME_FA64_IMPLEMENTED => Bool
  | .FEAT_SME_IMPLEMENTED => Bool
  | .FEAT_RME_IMPLEMENTED => Bool
  | .FEAT_BRBE_IMPLEMENTED => Bool
  | .FEAT_THE_IMPLEMENTED => Bool
  | .FEAT_S2POE_IMPLEMENTED => Bool
  | .FEAT_S2PIE_IMPLEMENTED => Bool
  | .FEAT_S1POE_IMPLEMENTED => Bool
  | .FEAT_S1PIE_IMPLEMENTED => Bool
  | .FEAT_MTE_STORE_ONLY_IMPLEMENTED => Bool
  | .FEAT_MTE_PERM_IMPLEMENTED => Bool
  | .FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED => Bool
  | .FEAT_MTE4_IMPLEMENTED => Bool
  | .FEAT_CLRBHB_IMPLEMENTED => Bool
  | .FEAT_TCR2_IMPLEMENTED => Bool
  | .FEAT_SCTLR2_IMPLEMENTED => Bool
  | .FEAT_PMUv3_TH_IMPLEMENTED => Bool
  | .FEAT_WFxT_IMPLEMENTED => Bool
  | .FEAT_PAN3_IMPLEMENTED => Bool
  | .FEAT_MTE3_IMPLEMENTED => Bool
  | .FEAT_LS64_V_IMPLEMENTED => Bool
  | .FEAT_LS64_ACCDATA_IMPLEMENTED => Bool
  | .FEAT_LS64_IMPLEMENTED => Bool
  | .FEAT_LPA2_IMPLEMENTED => Bool
  | .FEAT_RNG_IMPLEMENTED => Bool
  | .FEAT_NV2_IMPLEMENTED => Bool
  | .FEAT_CNTSC_IMPLEMENTED => Bool
  | .FEAT_PACQARMA5_IMPLEMENTED => Bool
  | .FEAT_PACQARMA3_IMPLEMENTED => Bool
  | .FEAT_PACIMP_IMPLEMENTED => Bool
  | .FEAT_NV_IMPLEMENTED => Bool
  | .FEAT_EPAC_IMPLEMENTED => Bool
  | .FEAT_CONSTPACFIELD_IMPLEMENTED => Bool
  | .FEAT_SM4_IMPLEMENTED => Bool
  | .FEAT_SM3_IMPLEMENTED => Bool
  | .FEAT_SHA512_IMPLEMENTED => Bool
  | .FEAT_SHA3_IMPLEMENTED => Bool
  | .FEAT_MPAM_IMPLEMENTED => Bool
  | .FEAT_FP16_IMPLEMENTED => Bool
  | .FEAT_AA32HPD_IMPLEMENTED => Bool
  | .FEAT_VMID16_IMPLEMENTED => Bool
  | .FEAT_SHA256_IMPLEMENTED => Bool
  | .FEAT_SHA1_IMPLEMENTED => Bool
  | .FEAT_PMULL_IMPLEMENTED => Bool
  | .FEAT_AES_IMPLEMENTED => Bool
  | .SEE => Int

abbrev SailM [Outside] := PreSailM RegisterType anyChoices exception
abbrev SailME [Outside] := PreSailME RegisterType anyChoices exception

end Armv9
