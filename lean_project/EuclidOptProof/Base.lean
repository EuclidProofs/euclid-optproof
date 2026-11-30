import Svm.Proof.Refine
import Svm.Proof.Sym
import Svm.Proof.Memory

/-!
# Euclid OptProof — Shared Refinement Verification Primitives

Built directly on top of `asymmetric-research/lean-svm`'s Firedancer-conformance
Solana sBPF semantics (`Svm.Spec.Sbpf`), memory model (`Svm.Proof.Memory`),
and refinement logic (`Svm.Proof.Refine`).

Every generated kernel proof imports this module and establishes:
  - `Refines AtEntry refProg optProg` (pure register kernels), or
  - `Refines (AccountBufAt n) refProg optProg` (Solana input-account memory kernels)

meaning that for EVERY 64-bit initial machine state satisfying the entry precondition,
whenever the reference sBPF bytecode succeeds:
  1. the optimized sBPF bytecode succeeds with identical return register `r0`,
  2. byte-for-byte identical Solana VM memory (`mem`), and
  3. strictly fewer or equal Compute Units consumed (`s₁.cu ≤ s₂.cu`).
-/

namespace EuclidOptProof

open Svm

/-- Construct a syscall-free sBPF program from its raw little-endian 64-bit instruction words. -/
def mkProgram (version : SbpfVersion) (text : Array U64) : Program :=
  { version := version
    text := text
    entryPc := 0
    textOff := 0
    isCalldest := fun _ => false
    isSyscall := fun _ => false
    vasAdjust := false }

@[sbpf] theorem mkProgram_version (v : SbpfVersion) (text : Array U64) :
    (mkProgram v text).version = v := rfl

@[sbpf] theorem mkProgram_memCfg_vasAdjust (v : SbpfVersion) (text : Array U64) :
    (mkProgram v text).memCfg.vasAdjust = false := rfl

attribute [sbpf] MemSz.bytes Memory.growForWrite

/-- Standard Solana entry precondition for register-only kernels: pc at 0, outermost stack frame. -/
def AtEntry (m : Machine) : Prop :=
  m.pc = 0 ∧ m.frames = []

/-- Validated writable flat input region `0` starting at `vaddrOffset = 0` with at least `n` bytes. -/
structure InputBufValid (n : Nat) (mem : Memory) (r : InputRegion) : Prop where
  slot : mem.input[0]? = some r
  voff : r.vaddrOffset = 0
  writable : r.writable = true
  size_le : n ≤ r.data.size
  res_le : n ≤ r.addressSpaceReserved

/-- Solana writable flat input account buffer precondition (matching Firedancer `fd_vm_init`):
`pc = 0`, outermost frame, `r1 = inputRegionStart` (`0x400000000`), and input region `0`
is a writable flat buffer starting at `vaddrOffset = 0` with at least `n` bytes of data
and reserved address space. -/
def AccountBufAt (n : Nat) (m : Machine) : Prop :=
  m.pc = 0 ∧ m.frames = [] ∧ m.getReg 1 = inputRegionStart ∧
  ∃ r : InputRegion, InputBufValid n m.mem r

/-- Helper discharging `NoSyscalls` for any `mkProgram`. -/
theorem mkProgram_noSyscalls (v : SbpfVersion) (text : Array U64) :
    (mkProgram v text).NoSyscalls := fun _ => rfl

/-! ## Memory & Little-Endian ByteArray Lemmas -/

@[sbpf] theorem growForWrite_of_vasAdjust_false {cfg : MemCfg} (h : cfg.vasAdjust = false)
    (mem : Memory) (vaddr : U64) (sz : Nat) :
    mem.growForWrite cfg vaddr sz = mem := by
  simp [Memory.growForWrite, h]

@[sbpf] theorem storeLE64_size (b : ByteArray) (off : Nat) (v : U64) (n : Nat) :
    (storeLE64 b off v n).size = b.size :=
  storeLE_size b off v.toNat n

theorem bytes_input_eq {mem : Memory} {i : Nat} {r : InputRegion}
    (h : mem.input[i]? = some r) :
    mem.bytes (.input i) = r.data := by
  simp [Memory.bytes, h]

theorem input_setBytes_input (mem : Memory) (i : Nat) (b : ByteArray) :
    (mem.setBytes (.input i) b).input[i]? = mem.input[i]?.map fun r => { r with data := b } := by
  simp [Memory.setBytes, Array.getElem?_modify]

theorem bytes_setBytes_input {mem : Memory} {i : Nat} {r : InputRegion}
    (h : mem.input[i]? = some r) (b : ByteArray) :
    (mem.setBytes (.input i) b).bytes (.input i) = b := by
  simp [Memory.bytes, Memory.setBytes, Array.getElem?_modify, h]

@[sbpf] theorem setBytes_setBytes_input (mem : Memory) (i : Nat) (b₁ b₂ : ByteArray) :
    (mem.setBytes (.input i) b₁).setBytes (.input i) b₂ = mem.setBytes (.input i) b₂ := by
  simp only [Memory.setBytes]
  congr 1
  apply Array.ext
  · simp [Array.size_modify]
  · intro j hj₁ hj₂
    by_cases hij : i = j
    · subst hij
      simp [Array.getElem_modify]
    · simp [Array.getElem_modify, hij]

@[sbpf] theorem store_input_eq_setBytes (mem : Memory) (i off sz : Nat) (v : U64) :
    mem.store ⟨.input i, off⟩ sz v =
      mem.setBytes (.input i) (storeLE64 (mem.bytes (.input i)) off v sz) := rfl

@[sbpf] theorem load_input_eq (mem : Memory) (i off sz : Nat) :
    mem.load ⟨.input i, off⟩ sz = loadLE64 (mem.bytes (.input i)) off sz := rfl

/-- Translation into input region `0` at any verified in-bounds offset. -/
theorem translate_input0 {mem : Memory} {r : InputRegion}
    (hslot : mem.input[0]? = some r) (hvoff : r.vaddrOffset = 0) (hwr : r.writable = true)
    (cfg : MemCfg) (addr : U64) (off sz : Nat) (write : Bool)
    (hseg : (addr >>> 32).toNat = 4) (hlow : (addr &&& 0xffffffff).toNat = off)
    (hres : off < r.addressSpaceReserved) (hroom : off + sz ≤ r.data.size) :
    mem.translate cfg addr sz write = some ⟨.input 0, off⟩ := by
  have hidx : mem.inputIdx off = 0 :=
    Memory.inputIdx_eq_of_bounds hslot off (by omega) (fun j hj => by omega)
  cases write <;>
    (simp [Memory.translate, hseg, hlow, hidx, hslot, hvoff, hwr]; omega)

/-- Translation into input region `0` after any sequence of `setBytes` updates. -/
theorem translate_setBytes_input0 {mem : Memory} {r : InputRegion}
    (hslot : mem.input[0]? = some r) (hvoff : r.vaddrOffset = 0) (hwr : r.writable = true)
    (b : ByteArray) (cfg : MemCfg) (addr : U64) (off sz : Nat) (write : Bool)
    (hseg : (addr >>> 32).toNat = 4) (hlow : (addr &&& 0xffffffff).toNat = off)
    (hres : off < r.addressSpaceReserved) (hroom : off + sz ≤ b.size) :
    (mem.setBytes (.input 0) b).translate cfg addr sz write = some ⟨.input 0, off⟩ := by
  have hslot' : (mem.setBytes (.input 0) b).input[0]? = some { r with data := b } := by
    rw [input_setBytes_input, hslot]; rfl
  exact translate_input0 hslot' hvoff hwr cfg addr off sz write hseg hlow hres hroom

/-- Every byte inside the written range `[off, off + n)` receives the corresponding little-endian byte. -/
theorem getByte_storeLE_inside (b : ByteArray) (off v n i : Nat)
    (hlo : off ≤ i) (hhi : i < off + n) (hb : i < b.size) :
    (storeLE b off v n).get! i = UInt8.ofNat ((v / 256 ^ (i - off)) % 256) := by
  induction n generalizing b off v with
  | zero => omega
  | succ n ih =>
    by_cases hEq : i = off
    · subst hEq
      rw [storeLE, getByte_storeLE_outside _ _ _ _ _ (Or.inl (by omega)),
        getByte_set!_self _ _ _ hb]
      simp
    · have hgt : off + 1 ≤ i := by omega
      rw [storeLE, ih _ _ _ hgt (by omega) (by rw [ByteArray.size_set!]; exact hb)]
      have hdiv : (v / 256) / 256 ^ (i - (off + 1)) = v / 256 ^ (i - off) := by
        rw [Nat.div_div_eq_div_mul]
        have hexp : i - off = (i - (off + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ', Nat.mul_comm]
      rw [hdiv]

/-- Read-after-write on the same 8-byte slot (discharges store-to-load forwarding). -/
theorem loadLE64_storeLE64_self (b : ByteArray) (off : Nat) (v : U64)
    (hb : off + 8 ≤ b.size) :
    loadLE64 (storeLE64 b off v 8) off 8 = v := by
  have hlt : v.toNat < 256 ^ 8 := by
    have := v.toNat_lt
    omega
  apply UInt64.toNat_inj.mp
  rw [loadLE64_toNat _ _ _ (by decide), storeLE64_eq_storeLE,
    loadLE_storeLE_self b off v.toNat 8 hb hlt]

/-- Read-after-write on disjoint byte ranges. -/
theorem loadLE64_storeLE64_disjoint (b : ByteArray) (w : Nat) (v : U64) (nw r nr : Nat)
    (hsep : r + nr ≤ w ∨ w + nw ≤ r) :
    loadLE64 (storeLE64 b w v nw) r nr = loadLE64 b r nr := by
  simp only [loadLE64_eq_ofNat, storeLE64_eq_storeLE, loadLE_storeLE_disjoint b w v.toNat nw r nr hsep]

/-- Dead-store overwrite on the exact same slot (discharges dead store elimination). -/
theorem storeLE64_storeLE64_self (b : ByteArray) (off : Nat) (v₁ v₂ : U64) (n : Nat) :
    storeLE64 (storeLE64 b off v₁ n) off v₂ n = storeLE64 b off v₂ n := by
  simp only [storeLE64_eq_storeLE]
  apply bytes_eq_of_loadLE (by simp [storeLE_size])
  intro i hi
  have hb : i < b.size := by simpa [storeLE_size] using hi
  simp only [loadLE, Nat.mul_zero, Nat.add_zero]
  by_cases hin : off ≤ i ∧ i < off + n
  · rw [getByte_storeLE_inside _ _ _ _ _ hin.1 hin.2 (by simpa [storeLE_size] using hb),
      getByte_storeLE_inside _ _ _ _ _ hin.1 hin.2 hb]
  · have hout : i < off ∨ off + n ≤ i := by omega
    rw [getByte_storeLE_outside _ _ _ _ _ hout,
      getByte_storeLE_outside _ _ _ _ _ hout,
      getByte_storeLE_outside _ _ _ _ _ hout]

/-- Commutativity of stores to disjoint byte intervals. -/
theorem storeLE64_storeLE64_comm (b : ByteArray) (w₁ : Nat) (v₁ : U64) (n₁ : Nat)
    (w₂ : Nat) (v₂ : U64) (n₂ : Nat) (hsep : w₁ + n₁ ≤ w₂ ∨ w₂ + n₂ ≤ w₁) :
    storeLE64 (storeLE64 b w₁ v₁ n₁) w₂ v₂ n₂ =
      storeLE64 (storeLE64 b w₂ v₂ n₂) w₁ v₁ n₁ := by
  simp only [storeLE64_eq_storeLE]
  apply bytes_eq_of_loadLE (by simp [storeLE_size])
  intro i hi
  have hb : i < b.size := by simpa [storeLE_size] using hi
  simp only [loadLE, Nat.mul_zero, Nat.add_zero]
  by_cases h2 : w₂ ≤ i ∧ i < w₂ + n₂
  · have hout1 : i < w₁ ∨ w₁ + n₁ ≤ i := by omega
    rw [getByte_storeLE_inside _ _ _ _ _ h2.1 h2.2 (by simpa [storeLE_size] using hb),
      getByte_storeLE_outside _ _ _ _ _ hout1,
      getByte_storeLE_inside _ _ _ _ _ h2.1 h2.2 hb]
  · have hout2 : i < w₂ ∨ w₂ + n₂ ≤ i := by omega
    rw [getByte_storeLE_outside _ _ _ _ _ hout2]
    by_cases h1 : w₁ ≤ i ∧ i < w₁ + n₁
    · rw [getByte_storeLE_inside _ _ _ _ _ h1.1 h1.2 hb,
        getByte_storeLE_inside _ _ _ _ _ h1.1 h1.2 (by simpa [storeLE_size] using hb)]
    · have hout1 : i < w₁ ∨ w₁ + n₁ ≤ i := by omega
      rw [getByte_storeLE_outside _ _ _ _ _ hout1,
        getByte_storeLE_outside _ _ _ _ _ hout1,
        getByte_storeLE_outside _ _ _ _ _ hout2]

/-- Oriented commutativity for confluent offset-sorted canonicalization of `storeLE64` chains. -/
theorem storeLE64_storeLE64_sort (b : ByteArray) (w₁ : Nat) (v₁ : U64) (n₁ : Nat)
    (w₂ : Nat) (v₂ : U64) (n₂ : Nat) (hlt : w₂ + n₂ ≤ w₁) :
    storeLE64 (storeLE64 b w₁ v₁ n₁) w₂ v₂ n₂ =
      storeLE64 (storeLE64 b w₂ v₂ n₂) w₁ v₁ n₁ :=
  storeLE64_storeLE64_comm b w₁ v₁ n₁ w₂ v₂ n₂ (Or.inr hlt)

/-- Extracting byte `k` from a little-endian integer decoded by `loadLE`. -/
theorem loadLE_div_pow_mod (b : ByteArray) (off n k : Nat) (hk : k < n) :
    (loadLE b off n / 256 ^ k) % 256 = (b.get! (off + k)).toNat := by
  induction n generalizing off k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [loadLE, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      have hlt : (b.get! off).toNat < 256 := (b.get! off).toNat_lt
      omega
    | succ k =>
      have hdiv : loadLE b off (n + 1) / 256 ^ (k + 1) = loadLE b (off + 1) n / 256 ^ k := by
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have hstep : loadLE b off (n + 1) / 256 = loadLE b (off + 1) n := by
          simp only [loadLE]
          have hlt : (b.get! off).toNat < 256 := (b.get! off).toNat_lt
          omega
        rw [hstep]
      rw [hdiv, ih (off + 1) k (by omega)]
      have hidx : off + 1 + k = off + (k + 1) := by omega
      rw [hidx]

/-- Writing back the exact 8-byte value already stored at any slot is unconditionally a no-op. -/
theorem storeLE64_loadLE64_self (b : ByteArray) (off : Nat) :
    storeLE64 b off (loadLE64 b off 8) 8 = b := by
  rw [storeLE64_eq_storeLE, loadLE64_toNat _ _ _ (by decide)]
  apply bytes_eq_of_loadLE (by simp [storeLE_size])
  intro i hi
  have hbi : i < b.size := by simpa [storeLE_size] using hi
  change ((storeLE b off (loadLE b off 8) 8).get! i).toNat + 256 * 0 = (b.get! i).toNat + 256 * 0
  simp only [Nat.mul_zero, Nat.add_zero]
  by_cases hin : off ≤ i ∧ i < off + 8
  · rw [getByte_storeLE_inside _ _ _ _ _ hin.1 hin.2 hbi,
      loadLE_div_pow_mod b off 8 (i - off) (by omega)]
    have hidx : off + (i - off) = i := by omega
    rw [hidx, UInt8.ofNat_toNat]
  · rw [getByte_storeLE_outside _ _ _ _ _ (by omega)]

/-- Writing back an input region's existing `ByteArray` is a no-op on `Memory`. -/
theorem setBytes_bytes_input {mem : Memory} {i : Nat} {r : InputRegion}
    (h : mem.input[i]? = some r) :
    mem.setBytes (.input i) r.data = mem := by
  cases mem with
  | mk rodata stack heap input resizeDelta =>
    simp only [Memory.setBytes]
    congr 1
    apply Array.ext
    · simp [Array.size_modify]
    · intro j hj₁ hj₂
      by_cases hij : i = j
      · subst hij
        simp only [Array.getElem_modify, ↓reduceIte]
        have hget : input[i] = r := by
          have := Array.getElem?_eq_some_iff.mp h
          exact this.2
        cases hr : input[i]
        rw [hr] at hget
        cases hget
        rfl
      · simp [Array.getElem_modify, hij]

theorem storeLE64_congr {b₁ b₂ : ByteArray} {off n : Nat} {v₁ v₂ : U64}
    (hv : v₁ = v₂) (hb : b₁ = b₂) :
    storeLE64 b₁ off v₁ n = storeLE64 b₂ off v₂ n := by
  rw [hb, hv]

theorem setBytes_congr {mem : Memory} {r : RegionId} {b₁ b₂ : ByteArray}
    (hb : b₁ = b₂) :
    mem.setBytes r b₁ = mem.setBytes r b₂ := by
  rw [hb]

/-! ## Proof-Synthesis Tactics -/

/-- Close a register/value equality goal via `simp [sbpf]` followed by `bv_decide` when needed. -/
macro "sbpf_eq" : tactic =>
  `(tactic| (try simp [sbpf]; first | done | bv_decide))

/-- Close a memory preservation goal via `simp [sbpf]`. -/
macro "sbpf_mem" : tactic =>
  `(tactic| (try simp [sbpf]; first | done | rfl))

/-- Normalize nested `setBytes` / `loadLE64` / `storeLE64` terms over input region `0`
into canonical ascending-offset `storeLE64` chains with all read-after-write and dead-store
redexes simplified. -/
macro "sbpf_mem_norm" hbuf:ident : tactic =>
  `(tactic| (
    first
    | done
    | (
        have _hsz := ($hbuf).size_le
        try simp (discharger := (first | omega | (try simp [storeLE64_size, bytes_input_eq ($hbuf).slot]; first | done | omega))) only [
          sbpf,
          bytes_setBytes_input ($hbuf).slot,
          bytes_input_eq ($hbuf).slot,
          loadLE64_storeLE64_self,
          loadLE64_storeLE64_disjoint,
          storeLE64_storeLE64_self,
          storeLE64_storeLE64_sort]
      )
  ))

/-- Execute a memory `load` or `store` instruction in input region `0` at concrete offset `off`,
discharging `translate` automatically from `hbuf : InputBufValid n m.mem r0` and normalizing
read-after-write / dead-store redexes in-place before instantiating the next symbolic state. -/
macro "sbpf_mem_step" h:ident off:num hbuf:ident : tactic =>
  `(tactic| refine ExitsIn.next_at (by simp [sbpf, *]) $h (by
      have _hsz := ($hbuf).size_le
      have _hres := ($hbuf).res_le
      conv => lhs; simp [sbpf, *]
      first
      | (rewrite [translate_setBytes_input0 ($hbuf).slot ($hbuf).voff ($hbuf).writable (off := $off)]
         focus (
           conv =>
             lhs
             simp (discharger := (first | omega | (try simp [storeLE64_size, bytes_input_eq ($hbuf).slot]; first | done | omega))) [
               sbpf, *,
               bytes_setBytes_input ($hbuf).slot,
               bytes_input_eq ($hbuf).slot,
               loadLE64_storeLE64_self,
               loadLE64_storeLE64_disjoint,
               storeLE64_storeLE64_self,
               storeLE64_storeLE64_sort]
           try rfl)
         all_goals (first | decide | omega | (try simp [storeLE64_size, bytes_input_eq ($hbuf).slot]; first | done | omega)))
      | (rewrite [translate_input0 ($hbuf).slot ($hbuf).voff ($hbuf).writable (off := $off)]
         focus (
           conv =>
             lhs
             simp (discharger := (first | omega | (try simp [storeLE64_size, bytes_input_eq ($hbuf).slot]; first | done | omega))) [
               sbpf, *,
               bytes_setBytes_input ($hbuf).slot,
               bytes_input_eq ($hbuf).slot,
               loadLE64_storeLE64_self,
               loadLE64_storeLE64_disjoint,
               storeLE64_storeLE64_self,
               storeLE64_storeLE64_sort]
           try rfl)
         all_goals (first | decide | omega))) ?_)

/-- Close a register equality goal in a memory-mutating kernel via canonical memory normalization + `bv_decide`. -/
macro "sbpf_mem_eq" hbuf:ident : tactic =>
  `(tactic| (
    try simp [sbpf]
    sbpf_mem_norm $hbuf
    try simp [sbpf]
    first | done | bv_decide
  ))

/-- Close a byte-for-byte Solana VM memory equality goal (`m'.mem = ...`) by normalizing both
sides to canonical ascending-offset `storeLE64` chains, peeling each slot via `storeLE64_congr`,
discharging every stored 64-bit word equality via `bv_decide`, and closing the base buffer by `rfl`.
Also handles early-exit branches where a zero-delta writeback collapses to `m.mem`. -/
macro "sbpf_buf_eq" hbuf:ident : tactic =>
  `(tactic| (
    try simp [sbpf]
    sbpf_mem_norm $hbuf
    first
    | done
    | (
        apply setBytes_congr
        repeat (
          apply storeLE64_congr
          focus (
            try simp [sbpf]
            first | done | bv_decide)
        )
        rfl
      )
    | (
        try simp [sbpf, *]
        try simp only [
          bytes_setBytes_input ($hbuf).slot,
          bytes_input_eq ($hbuf).slot,
          storeLE64_loadLE64_self,
          setBytes_bytes_input ($hbuf).slot]
        done
      )
  ))

end EuclidOptProof
