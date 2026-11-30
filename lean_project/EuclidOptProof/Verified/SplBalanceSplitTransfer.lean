import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `spl_balance_split_transfer`

Memory-mutating Pinocchio SPL token transfer-with-split on a 32-byte account buffer at r1: loads src balance [r1+0], dst balance [r1+8], and transfer amount [r1+16]; collapses branchy half-split, dead intermediate log store, redundant amount reload, and store-to-load reload while updating [r1+0], [r1+8], and [r1+24] byte-identically.

- Kernel model: Solana writable account buffer (`AccountBufAt 32`, `r1 = 0x400000000`)
- Reference CU bounds: min `18`, worst-case `19` (19 instrs, 152 bytes)
- Optimized CU bounds: exact `12` (12 instrs, 96 bytes)
- Verified worst-case CU savings: `7` CUs (36.8%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.SplBalanceSplitTransfer

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x1279, 0x81379, 0x101479, 0x45bf, 0x46bf, 0x100000657, 0x10615, 0x100000517, 0x200000537, 0x18417b, 0x18517b, 0x101779, 0x721f, 0x217b, 0x181879, 0x830f, 0x8317b, 0xb7, 0x95]
def optProg : Program := mkProgram .v0 #[0x1279, 0x81379, 0x101479, 0x45bf, 0x100000577, 0x18517b, 0x421f, 0x217b, 0x530f, 0x8317b, 0xb7, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl
@[sbpf] theorem refProg_vasAdjust : refProg.memCfg.vasAdjust = false := rfl
@[sbpf] theorem optProg_vasAdjust : optProg.memCfg.vasAdjust = false := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.load .q 2 1 0) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.load .q 3 1 8) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.load .q 4 1 16) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.alu .w64 .mov 5 (.reg 4)) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.alu .w64 .mov 6 (.reg 4)) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .and 6 (.imm 1)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.jmp .w64 .eq 6 (.imm 0) 1) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.alu .w64 .sub 5 (.imm 1)) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.alu .w64 .div 5 (.imm 2)) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.store .q 1 24 (.reg 4)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.store .q 1 24 (.reg 5)) := by decide
theorem ref_11 : refProg.instrAt 11 = some (.load .q 7 1 16) := by decide
theorem ref_12 : refProg.instrAt 12 = some (.alu .w64 .sub 2 (.reg 7)) := by decide
theorem ref_13 : refProg.instrAt 13 = some (.store .q 1 0 (.reg 2)) := by decide
theorem ref_14 : refProg.instrAt 14 = some (.load .q 8 1 24) := by decide
theorem ref_15 : refProg.instrAt 15 = some (.alu .w64 .add 3 (.reg 8)) := by decide
theorem ref_16 : refProg.instrAt 16 = some (.store .q 1 8 (.reg 3)) := by decide
theorem ref_17 : refProg.instrAt 17 = some (.alu .w64 .mov 0 (.imm 0)) := by decide
theorem ref_18 : refProg.instrAt 18 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.load .q 2 1 0) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.load .q 3 1 8) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.load .q 4 1 16) := by decide
theorem opt_3 : optProg.instrAt 3 = some (.alu .w64 .mov 5 (.reg 4)) := by decide
theorem opt_4 : optProg.instrAt 4 = some (.alu .w64 .rsh 5 (.imm 1)) := by decide
theorem opt_5 : optProg.instrAt 5 = some (.store .q 1 24 (.reg 5)) := by decide
theorem opt_6 : optProg.instrAt 6 = some (.alu .w64 .sub 2 (.reg 4)) := by decide
theorem opt_7 : optProg.instrAt 7 = some (.store .q 1 0 (.reg 2)) := by decide
theorem opt_8 : optProg.instrAt 8 = some (.alu .w64 .add 3 (.reg 5)) := by decide
theorem opt_9 : optProg.instrAt 9 = some (.store .q 1 8 (.reg 3)) := by decide
theorem opt_10 : optProg.instrAt 10 = some (.alu .w64 .mov 0 (.imm 0)) := by decide
theorem opt_11 : optProg.instrAt 11 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ m', ExitsIn optProg 12 m m' ∧ m'.getReg 0 = (0 : U64) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 0 (loadLE64 (m.mem.bytes (.input 0)) 0 8 - loadLE64 (m.mem.bytes (.input 0)) 16 8) 8) 8 (loadLE64 (m.mem.bytes (.input 0)) 8 8 + (loadLE64 (m.mem.bytes (.input 0)) 16 8 >>> (1 : U64))) 8) 24 (loadLE64 (m.mem.bytes (.input 0)) 16 8 >>> (1 : U64)) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_mem_step opt_0 0 hbuf
    sbpf_mem_step opt_1 8 hbuf
    sbpf_mem_step opt_2 16 hbuf
    sbpf_next opt_3
    sbpf_next opt_4
    sbpf_mem_step opt_5 24 hbuf
    sbpf_next opt_6
    sbpf_mem_step opt_7 0 hbuf
    sbpf_next opt_8
    sbpf_mem_step opt_9 8 hbuf
    sbpf_next opt_10
    sbpf_exit opt_11
  case hr0 => sbpf_mem_eq hbuf
  case hm0 => sbpf_buf_eq hbuf

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 12 ≤ n ∧ m'.getReg 0 = (0 : U64) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 0 (loadLE64 (m.mem.bytes (.input 0)) 0 8 - loadLE64 (m.mem.bytes (.input 0)) 16 8) 8) 8 (loadLE64 (m.mem.bytes (.input 0)) 8 8 + (loadLE64 (m.mem.bytes (.input 0)) 16 8 >>> (1 : U64))) 8) 24 (loadLE64 (m.mem.bytes (.input 0)) 16 8 >>> (1 : U64)) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  by_cases hb0 : (loadLE64 r0.data 16 8 &&& (1 : U64)) = (0 : U64)
  · -- branch `hb0` holds
    try simp [sbpf] at hb0
    refine ⟨18, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
    case hx0 =>
      sbpf_mem_step ref_0 0 hbuf
      sbpf_mem_step ref_1 8 hbuf
      sbpf_mem_step ref_2 16 hbuf
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_next ref_6
      sbpf_next ref_8
      sbpf_mem_step ref_9 24 hbuf
      sbpf_mem_step ref_10 24 hbuf
      sbpf_mem_step ref_11 16 hbuf
      sbpf_next ref_12
      sbpf_mem_step ref_13 0 hbuf
      sbpf_mem_step ref_14 24 hbuf
      sbpf_next ref_15
      sbpf_mem_step ref_16 8 hbuf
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
      sbpf_mem_step ref_2 16 hbuf
      sbpf_next ref_3
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_next ref_6
      sbpf_next ref_7
      sbpf_next ref_8
      sbpf_mem_step ref_9 24 hbuf
      sbpf_mem_step ref_10 24 hbuf
      sbpf_mem_step ref_11 16 hbuf
      sbpf_next ref_12
      sbpf_mem_step ref_13 0 hbuf
      sbpf_mem_step ref_14 24 hbuf
      sbpf_next ref_15
      sbpf_mem_step ref_16 8 hbuf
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

end EuclidOptProof.Verified.SplBalanceSplitTransfer
