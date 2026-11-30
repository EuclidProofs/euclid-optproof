import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `rustc_u32_zext_flag_pack`

Realistic rustc/LLVM-compiled Solana account unpacker on a 32-byte account buffer at r1: eliminates double u64->u32->u64 zero-extension (`lsh64 32; rsh64 32; lsh64 32; rsh64 32`), redundant u32 zero-ext before 0xFF00 bitmask, redundant mask-after-shift, store-to-load reload, dead intermediate write, and branchy zero-flag add guard.

- Kernel model: Solana writable account buffer (`AccountBufAt 32`, `r1 = 0x400000000`)
- Reference CU bounds: min `18`, worst-case `19` (19 instrs, 152 bytes)
- Optimized CU bounds: exact `12` (12 instrs, 96 bytes)
- Verified worst-case CU savings: `7` CUs (36.8%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.RustcU32ZextFlagPack

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x1279, 0x81379, 0x2000000267, 0x2000000277, 0x2000000267, 0x2000000277, 0x10217b, 0x2000000367, 0x2000000377, 0xff0000000357, 0x800000377, 0xff00000357, 0x18317b, 0x101479, 0x10315, 0x340f, 0x10417b, 0x40bf, 0x95]
def optProg : Program := mkProgram .v0 #[0x1279, 0x81379, 0x2000000267, 0x2000000277, 0xff0000000357, 0x800000377, 0x18317b, 0x24bf, 0x340f, 0x10417b, 0x40bf, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl
@[sbpf] theorem refProg_vasAdjust : refProg.memCfg.vasAdjust = false := rfl
@[sbpf] theorem optProg_vasAdjust : optProg.memCfg.vasAdjust = false := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.load .q 2 1 0) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.load .q 3 1 8) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.alu .w64 .lsh 2 (.imm 32)) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.alu .w64 .rsh 2 (.imm 32)) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.alu .w64 .lsh 2 (.imm 32)) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .rsh 2 (.imm 32)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.store .q 1 16 (.reg 2)) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.alu .w64 .lsh 3 (.imm 32)) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.alu .w64 .rsh 3 (.imm 32)) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.alu .w64 .and 3 (.imm 65280)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.alu .w64 .rsh 3 (.imm 8)) := by decide
theorem ref_11 : refProg.instrAt 11 = some (.alu .w64 .and 3 (.imm 255)) := by decide
theorem ref_12 : refProg.instrAt 12 = some (.store .q 1 24 (.reg 3)) := by decide
theorem ref_13 : refProg.instrAt 13 = some (.load .q 4 1 16) := by decide
theorem ref_14 : refProg.instrAt 14 = some (.jmp .w64 .eq 3 (.imm 0) 1) := by decide
theorem ref_15 : refProg.instrAt 15 = some (.alu .w64 .add 4 (.reg 3)) := by decide
theorem ref_16 : refProg.instrAt 16 = some (.store .q 1 16 (.reg 4)) := by decide
theorem ref_17 : refProg.instrAt 17 = some (.alu .w64 .mov 0 (.reg 4)) := by decide
theorem ref_18 : refProg.instrAt 18 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.load .q 2 1 0) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.load .q 3 1 8) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.alu .w64 .lsh 2 (.imm 32)) := by decide
theorem opt_3 : optProg.instrAt 3 = some (.alu .w64 .rsh 2 (.imm 32)) := by decide
theorem opt_4 : optProg.instrAt 4 = some (.alu .w64 .and 3 (.imm 65280)) := by decide
theorem opt_5 : optProg.instrAt 5 = some (.alu .w64 .rsh 3 (.imm 8)) := by decide
theorem opt_6 : optProg.instrAt 6 = some (.store .q 1 24 (.reg 3)) := by decide
theorem opt_7 : optProg.instrAt 7 = some (.alu .w64 .mov 4 (.reg 2)) := by decide
theorem opt_8 : optProg.instrAt 8 = some (.alu .w64 .add 4 (.reg 3)) := by decide
theorem opt_9 : optProg.instrAt 9 = some (.store .q 1 16 (.reg 4)) := by decide
theorem opt_10 : optProg.instrAt 10 = some (.alu .w64 .mov 0 (.reg 4)) := by decide
theorem opt_11 : optProg.instrAt 11 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ m', ExitsIn optProg 12 m m' ∧ m'.getReg 0 = (((loadLE64 (m.mem.bytes (.input 0)) 0 8 <<< (32 : U64)) >>> (32 : U64)) + ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64))) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 16 (((loadLE64 (m.mem.bytes (.input 0)) 0 8 <<< (32 : U64)) >>> (32 : U64)) + ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64))) 8) 24 ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64)) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_mem_step opt_0 0 hbuf
    sbpf_mem_step opt_1 8 hbuf
    sbpf_next opt_2
    sbpf_next opt_3
    sbpf_next opt_4
    sbpf_next opt_5
    sbpf_mem_step opt_6 24 hbuf
    sbpf_next opt_7
    sbpf_next opt_8
    sbpf_mem_step opt_9 16 hbuf
    sbpf_next opt_10
    sbpf_exit opt_11
  case hr0 => sbpf_mem_eq hbuf
  case hm0 => sbpf_buf_eq hbuf

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 12 ≤ n ∧ m'.getReg 0 = (((loadLE64 (m.mem.bytes (.input 0)) 0 8 <<< (32 : U64)) >>> (32 : U64)) + ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64))) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 16 (((loadLE64 (m.mem.bytes (.input 0)) 0 8 <<< (32 : U64)) >>> (32 : U64)) + ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64))) 8) 24 ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64)) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  by_cases hb0 : (((((loadLE64 r0.data 8 8 <<< (32 : U64)) >>> (32 : U64)) &&& (65280 : U64)) >>> (8 : U64)) &&& (255 : U64)) = (0 : U64)
  · -- branch `hb0` holds
    try simp [sbpf] at hb0
    refine ⟨18, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
    case hx0 =>
      sbpf_mem_step ref_0 0 hbuf
      sbpf_mem_step ref_1 8 hbuf
      sbpf_next ref_2
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_mem_step ref_6 16 hbuf
      sbpf_next ref_7
      sbpf_next ref_8
      sbpf_next ref_9
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_mem_step ref_12 24 hbuf
      sbpf_mem_step ref_13 16 hbuf
      sbpf_next ref_14
      sbpf_mem_step ref_16 16 hbuf
      sbpf_next ref_17
      sbpf_exit ref_18
    case hr0 => sbpf_mem_eq hbuf
    case hm0 => sbpf_buf_eq hbuf
  · -- branch `¬ (hb0)` holds
    try simp [sbpf] at hb0
    refine ⟨19, ?m1, ?hx1, by omega, ?hr1, ?hm1⟩
    case hx1 =>
      sbpf_mem_step ref_0 0 hbuf
      sbpf_mem_step ref_1 8 hbuf
      sbpf_next ref_2
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_mem_step ref_6 16 hbuf
      sbpf_next ref_7
      sbpf_next ref_8
      sbpf_next ref_9
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_mem_step ref_12 24 hbuf
      sbpf_mem_step ref_13 16 hbuf
      sbpf_next ref_14
      sbpf_next ref_15
      sbpf_mem_step ref_16 16 hbuf
      sbpf_next ref_17
      sbpf_exit ref_18
    case hr1 => sbpf_mem_eq hbuf
    case hm1 => sbpf_buf_eq hbuf

/-- Main Euclid OptProof Refinement Theorem: `optProg` is a provably drop-in replacement
for `refProg` under Solana's Firedancer-conformance sBPF semantics. -/
theorem opt_refines : Refines (AccountBufAt 32) refProg optProg := by
  apply refines_of_exits (mkProgram_noSyscalls _ _)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := ref_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := opt_exits m hm
  exact ⟨n₁, m₁, 12, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end EuclidOptProof.Verified.RustcU32ZextFlagPack
