import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `anchor_account_header_bump`

Memory-mutating Anchor zero-copy account header bump operating on a 32-byte account buffer at r1: loads data_len [r1+0] and flags [r1+8], collapses branchy 8-byte alignment round-up, dead pre-alignment write, redundant bitmask-after-shift, and store-to-load reload; writes aligned length [r1+0] & normalized flags [r1+8] and returns aligned length.

- Kernel model: Solana writable account buffer (`AccountBufAt 32`, `r1 = 0x400000000`)
- Reference CU bounds: min `14`, worst-case `16` (16 instrs, 128 bytes)
- Optimized CU bounds: exact `11` (11 instrs, 88 bytes)
- Verified worst-case CU savings: `5` CUs (31.2%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.AnchorAccountHeaderBump

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x1279, 0x81579, 0x217b, 0x24bf, 0x23bf, 0x800000397, 0x20315, 0x800000407, 0x341f, 0x417b, 0xff0000000557, 0x800000577, 0xff00000557, 0x8517b, 0x1079, 0x95]
def optProg : Program := mkProgram .v0 #[0x1279, 0x81579, 0x24bf, 0x700000407, 0xfffffff800000457, 0x417b, 0xff0000000557, 0x800000577, 0x8517b, 0x40bf, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl
@[sbpf] theorem refProg_vasAdjust : refProg.memCfg.vasAdjust = false := rfl
@[sbpf] theorem optProg_vasAdjust : optProg.memCfg.vasAdjust = false := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.load .q 2 1 0) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.load .q 5 1 8) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.store .q 1 0 (.reg 2)) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.alu .w64 .mov 4 (.reg 2)) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.alu .w64 .mov 3 (.reg 2)) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .mod 3 (.imm 8)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.jmp .w64 .eq 3 (.imm 0) 2) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.alu .w64 .add 4 (.imm 8)) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.alu .w64 .sub 4 (.reg 3)) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.store .q 1 0 (.reg 4)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.alu .w64 .and 5 (.imm 65280)) := by decide
theorem ref_11 : refProg.instrAt 11 = some (.alu .w64 .rsh 5 (.imm 8)) := by decide
theorem ref_12 : refProg.instrAt 12 = some (.alu .w64 .and 5 (.imm 255)) := by decide
theorem ref_13 : refProg.instrAt 13 = some (.store .q 1 8 (.reg 5)) := by decide
theorem ref_14 : refProg.instrAt 14 = some (.load .q 0 1 0) := by decide
theorem ref_15 : refProg.instrAt 15 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.load .q 2 1 0) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.load .q 5 1 8) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.alu .w64 .mov 4 (.reg 2)) := by decide
theorem opt_3 : optProg.instrAt 3 = some (.alu .w64 .add 4 (.imm 7)) := by decide
theorem opt_4 : optProg.instrAt 4 = some (.alu .w64 .and 4 (.imm 4294967288)) := by decide
theorem opt_5 : optProg.instrAt 5 = some (.store .q 1 0 (.reg 4)) := by decide
theorem opt_6 : optProg.instrAt 6 = some (.alu .w64 .and 5 (.imm 65280)) := by decide
theorem opt_7 : optProg.instrAt 7 = some (.alu .w64 .rsh 5 (.imm 8)) := by decide
theorem opt_8 : optProg.instrAt 8 = some (.store .q 1 8 (.reg 5)) := by decide
theorem opt_9 : optProg.instrAt 9 = some (.alu .w64 .mov 0 (.reg 4)) := by decide
theorem opt_10 : optProg.instrAt 10 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ m', ExitsIn optProg 11 m m' ∧ m'.getReg 0 = ((loadLE64 (m.mem.bytes (.input 0)) 0 8 + (7 : U64)) &&& (0xfffffffffffffff8 : U64)) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 0 ((loadLE64 (m.mem.bytes (.input 0)) 0 8 + (7 : U64)) &&& (0xfffffffffffffff8 : U64)) 8) 8 ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64)) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_mem_step opt_0 0 hbuf
    sbpf_mem_step opt_1 8 hbuf
    sbpf_next opt_2
    sbpf_next opt_3
    sbpf_next opt_4
    sbpf_mem_step opt_5 0 hbuf
    sbpf_next opt_6
    sbpf_next opt_7
    sbpf_mem_step opt_8 8 hbuf
    sbpf_next opt_9
    sbpf_exit opt_10
  case hr0 => sbpf_mem_eq hbuf
  case hm0 => sbpf_buf_eq hbuf

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 11 ≤ n ∧ m'.getReg 0 = ((loadLE64 (m.mem.bytes (.input 0)) 0 8 + (7 : U64)) &&& (0xfffffffffffffff8 : U64)) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 0 ((loadLE64 (m.mem.bytes (.input 0)) 0 8 + (7 : U64)) &&& (0xfffffffffffffff8 : U64)) 8) 8 ((loadLE64 (m.mem.bytes (.input 0)) 8 8 &&& (65280 : U64)) >>> (8 : U64)) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  by_cases hb0 : (loadLE64 r0.data 0 8 % (8 : U64)) = (0 : U64)
  · -- branch `hb0` holds
    try simp [sbpf] at hb0
    refine ⟨14, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
    case hx0 =>
      sbpf_mem_step ref_0 0 hbuf
      sbpf_mem_step ref_1 8 hbuf
      sbpf_mem_step ref_2 0 hbuf
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_next ref_6
      sbpf_mem_step ref_9 0 hbuf
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_next ref_12
      sbpf_mem_step ref_13 8 hbuf
      sbpf_mem_step ref_14 0 hbuf
      sbpf_exit ref_15
    case hr0 => sbpf_mem_eq hbuf
    case hm0 => sbpf_buf_eq hbuf
  · -- branch `¬ (hb0)` holds
    try simp [sbpf] at hb0
    refine ⟨16, ?m1, ?hx1, by omega, ?hr1, ?hm1⟩
    case hx1 =>
      sbpf_mem_step ref_0 0 hbuf
      sbpf_mem_step ref_1 8 hbuf
      sbpf_mem_step ref_2 0 hbuf
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_next ref_6
      sbpf_next ref_7
      sbpf_next ref_8
      sbpf_mem_step ref_9 0 hbuf
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_next ref_12
      sbpf_mem_step ref_13 8 hbuf
      sbpf_mem_step ref_14 0 hbuf
      sbpf_exit ref_15
    case hr1 => sbpf_mem_eq hbuf
    case hm1 => sbpf_buf_eq hbuf

/-- Main Euclid OptProof Refinement Theorem: `optProg` is a provably drop-in replacement
for `refProg` under Solana's Firedancer-conformance sBPF semantics. -/
theorem opt_refines : Refines (AccountBufAt 32) refProg optProg := by
  apply refines_of_exits (mkProgram_noSyscalls _ _)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := ref_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := opt_exits m hm
  exact ⟨n₁, m₁, 11, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end EuclidOptProof.Verified.AnchorAccountHeaderBump
