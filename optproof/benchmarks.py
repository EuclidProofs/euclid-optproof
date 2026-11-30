"""Real-world Solana DeFi & Runtime Hot-Path sBPF Benchmark Suite for Euclid OptProof.

Each kernel models an authentic Anchor/Rust -> Pinocchio/sBPF hot-path optimization
where protocols want maximum CU reduction without risking an audit-breaking bug.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Sequence

from optproof.sbpf import Instr, parse_asm


@dataclass(frozen=True)
class BenchmarkKernel:
    kernel_id: str
    title: str
    category: str
    description: str
    rust_motivation: str
    input_regs: tuple[int, ...]
    ref_asm: str

    def ref_program(self) -> List[Instr]:
        return parse_asm(self.ref_asm)


BENCHMARKS: List[BenchmarkKernel] = [
    BenchmarkKernel(
        kernel_id="lp_share_halve",
        title="AMM Midpoint / LP Share Halving",
        category="AMM / Liquidity Math",
        description=(
            "Branchy parity-checked integer halving (used in constant-product AMM midpoint "
            "splits and binary tick search) lowered to branchless single right-shift."
        ),
        rust_motivation="Replaces branchy even/odd parity check + u64 div-by-2 with single `rsh64 1`.",
        input_regs=(1,),
        ref_asm="""
            mov64 r0, r1
            mov64 r3, r1
            and64 r3, 1
            jeq   r3, 0, +1
            sub64 r0, 1
            div64 r0, 2
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="account_align8",
        title="Solana 8-Byte Account Buffer Alignment",
        category="Zero-Copy Serialization",
        description=(
            "Branchy 8-byte alignment round-up used across Anchor/Borsh zero-copy account "
            "deserializers and PDA buffer allocators, lowered to branchless `(len + 7) & -8` "
            "(bit-exact across all 2^64 inputs including wraparound)."
        ),
        rust_motivation="Eliminates modulo + conditional branch on every zero-copy account slice.",
        input_regs=(1,),
        ref_asm="""
            mov64 r0, r1
            mov64 r3, r1
            mod64 r3, 8
            jeq   r3, 0, +2
            add64 r0, 8
            sub64 r0, r3
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="amm_fee_div1024",
        title="Protocol Fee / 1024-Scale Floor Division",
        category="DEX Fee Accounting",
        description=(
            "Branchy remainder-adjusted protocol fee division (fee = floor(notional / 1024) "
            "with redundant zero-input guard and scratch register spills) collapsed into "
            "straight-line shift."
        ),
        rust_motivation="Removes redundant zero-guard + div64 + scratch spill from swap hot loop.",
        input_regs=(1,),
        ref_asm="""
            jne   r1, 0, +2
            mov64 r0, 0
            exit
            mov64 r2, r1
            mov64 r3, r2
            mod64 r3, 1024
            jeq   r3, 0, +1
            sub64 r2, r3
            div64 r2, 1024
            mov64 r0, r2
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="account_align64_cache",
        title="64-Byte SIMD / Cache-Line Alignment Padding",
        category="High-Frequency Orderbook",
        description=(
            "Branchy 64-byte alignment rounding for Solana CLOB / slab orderbook nodes "
            "with redundant identity padding and register copy, collapsed to 3-instr branchless sBPF."
        ),
        rust_motivation="Eliminates orderbook slab alignment branch and redundant copy in CLOB matching.",
        input_regs=(1,),
        ref_asm="""
            mov64 r4, r1
            add64 r4, 0
            mov64 r3, r4
            mod64 r3, 64
            jeq   r3, 0, +2
            add64 r4, 64
            sub64 r4, r3
            mov64 r0, r4
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="bitfield_flag_extract",
        title="Token-2022 / Account Header Bitfield Extract",
        category="Token / Account Parser",
        description=(
            "Branchy zero-checked header flag extraction (`if (flags & 0xFF00) == 0 then 0 "
            "else (flags & 0xFF00) >> 8`) with dead diagnostic register writes, collapsed "
            "into branchless bitmask + shift."
        ),
        rust_motivation="Eliminates branch mispredict & dead flag register writes in account parsing.",
        input_regs=(1,),
        ref_asm="""
            mov64 r5, r1
            or64  r5, 0
            mov64 r0, r1
            and64 r0, 65280
            jne   r0, 0, +2
            mov64 r0, 0
            exit
            rsh64 r0, 8
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="oracle_price_q32_scale",
        title="Fixed-Point Oracle Price Scaling & Copy Cleanup",
        category="Perp / Oracle Math",
        description=(
            "Anchor-compiled fixed-point price scaling (`((px * 16) + 0) / 4` with double-shift, "
            "redundant `mul 1`, cancelled XOR obfuscation, and temp register spill) folded "
            "into minimal shift + move."
        ),
        rust_motivation="Cleans up LLVM/Anchor fixed-point Q-format arithmetic overhead in perp mark-price.",
        input_regs=(1,),
        ref_asm="""
            mov64 r2, r1
            mul64 r2, 1
            mul64 r2, 16
            xor64 r2, 255
            xor64 r2, 255
            add64 r2, 0
            div64 r2, 2
            div64 r2, 2
            mov64 r6, r2
            mov64 r0, r6
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="clmm_tick_floor_align",
        title="CLMM Tick / Slot 16-Unit Floor Alignment",
        category="CLMM / Tick Spacing",
        description=(
            "Branchy power-of-2 tick/slot floor alignment (`floor_16(x) = x - (x % 16)`) "
            "used in Orca/Raydium concentrated-liquidity tick-array indexing and epoch slot "
            "windowing, with redundant identity mask and shift-roundtrip lowered to single `and64 -16`."
        ),
        rust_motivation="Eliminates tick-spacing modulo branch and redundant shift-mask roundtrip in CLMM swaps.",
        input_regs=(1,),
        ref_asm="""
            mov64 r2, r1
            and64 r2, -1
            mov64 r3, r2
            mod64 r3, 16
            jeq   r3, 0, +1
            sub64 r2, r3
            rsh64 r2, 4
            lsh64 r2, 4
            mov64 r0, r2
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="vault_net_fee_deduct",
        title="Multi-Register Vault Lamport Fee & Rebate Settlement",
        category="Vault / Settlement Math",
        description=(
            "Multi-register Solana vault settlement kernel computing net lamport payout "
            "`(gross - floor(gross / 256)) + rebate` (`r1` = gross lamports, `r2` = maker rebate) "
            "with branchy remainder adjustment, dead telemetry writes, and scratch copy spills."
        ),
        rust_motivation="Collapses multi-register vault fee deduction + rebate accounting to straight-line shift & sub/add.",
        input_regs=(1, 2),
        ref_asm="""
            mov64 r4, r1
            mov64 r3, r1
            mod64 r3, 256
            jeq   r3, 0, +1
            sub64 r4, r3
            div64 r4, 256
            mov64 r5, r1
            or64  r5, 0
            mov64 r6, r1
            sub64 r6, r4
            add64 r6, r2
            add64 r6, 0
            mov64 r0, r6
            exit
        """,
    ),
]


def get_benchmark(kernel_id: str) -> BenchmarkKernel:
    for b in BENCHMARKS:
        if b.kernel_id == kernel_id:
            return b
    raise KeyError(f"Unknown benchmark kernel: {kernel_id}")


def adversarial_buggy_pair() -> tuple[List[Instr], List[Instr]]:
    """Return `(ref, buggy_opt)` where `buggy_opt` is off-by-one on odd inputs.

    Used by our QA suite to prove Euclid OptProof's Lean 4 kernel REJECTS subtle
    semantic regressions (cannot ever certify an unsound optimization).
    """
    ref = parse_asm(
        """
        mov64 r0, r1
        mov64 r3, r1
        and64 r3, 1
        jeq   r3, 0, +1
        sub64 r0, 1
        div64 r0, 2
        exit
        """
    )
    # Intentionally buggy: adds 1 before shifting (rounds UP instead of DOWN on odd inputs!)
    buggy_opt = parse_asm(
        """
        mov64 r0, r1
        add64 r0, 1
        rsh64 r0, 1
        exit
        """
    )
    return ref, buggy_opt
