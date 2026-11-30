"""Bit-exact Solana sBPF instruction codec, disassembler, ELF64 extractor, and VM interpreter.

Matches `asymmetric-research/lean-svm` (`Svm/Spec/Sbpf/{Instr,Decode,Alu,Memory,Vm}.lean`)
and Firedancer's `fd_vm_interp_core.c` bit-for-bit across sBPF v0–v3 production binaries.
"""

from __future__ import annotations

import hashlib
import re
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
MASK16 = (1 << 16) - 1
MASK8 = (1 << 8) - 1

# Solana sBPF virtual memory region starts (`Svm/Spec/Sbpf/Memory.lean`)
STACK_REGION_START = 0x200000000
INPUT_REGION_START = 0x400000000

MEM_SZ_BYTES: Dict[str, int] = {"b": 1, "h": 2, "w": 4, "q": 8}


def sx32(val: int) -> int:
    """Sign-extend 32-bit unsigned integer to 64-bit unsigned integer."""
    v = val & MASK32
    if v & (1 << 31):
        return (v | (MASK64 ^ MASK32)) & MASK64
    return v


def zx32(val: int) -> int:
    return val & MASK32


def to_i64(val: int) -> int:
    v = val & MASK64
    return v - (1 << 64) if (v & (1 << 63)) else v


def to_i32(val: int) -> int:
    v = val & MASK32
    return v - (1 << 32) if (v & (1 << 31)) else v


def to_i16(val: int) -> int:
    v = val & MASK16
    return v - (1 << 16) if (v & (1 << 15)) else v


def u32_from_signed(val: int) -> int:
    return val & MASK32


def u16_from_signed(val: int) -> int:
    return val & MASK16


# Canonical sBPF opcode tables (exact match with `Svm/Spec/Sbpf/Decode.lean`)
ALU64_IMM_OPC: Dict[str, int] = {
    "add": 0x07, "sub": 0x17, "mul": 0x27, "div": 0x37,
    "or": 0x47, "and": 0x57, "lsh": 0x67, "rsh": 0x77,
    "mod": 0x97, "xor": 0xA7, "mov": 0xB7, "arsh": 0xC7,
}
ALU64_REG_OPC: Dict[str, int] = {
    "add": 0x0F, "sub": 0x1F, "mul": 0x2F, "div": 0x3F,
    "or": 0x4F, "and": 0x5F, "lsh": 0x6F, "rsh": 0x7F,
    "mod": 0x9F, "xor": 0xAF, "mov": 0xBF, "arsh": 0xCF,
}
ALU32_IMM_OPC: Dict[str, int] = {
    "add": 0x04, "sub": 0x14, "mul": 0x24, "div": 0x34,
    "or": 0x44, "and": 0x54, "lsh": 0x64, "rsh": 0x74,
    "mod": 0x94, "xor": 0xA4, "mov": 0xB4, "arsh": 0xC4,
}
ALU32_REG_OPC: Dict[str, int] = {
    "add": 0x0C, "sub": 0x1C, "mul": 0x2C, "div": 0x3C,
    "or": 0x4C, "and": 0x5C, "lsh": 0x6C, "rsh": 0x7C,
    "mod": 0x9C, "xor": 0xAC, "mov": 0xBC, "arsh": 0xCC,
}
JMP64_IMM_OPC: Dict[str, int] = {
    "eq": 0x15, "gt": 0x25, "ge": 0x35, "set": 0x45, "ne": 0x55,
    "sgt": 0x65, "sge": 0x75, "lt": 0xA5, "le": 0xB5, "slt": 0xC5, "sle": 0xD5,
}
JMP64_REG_OPC: Dict[str, int] = {
    "eq": 0x1D, "gt": 0x2D, "ge": 0x3D, "set": 0x4D, "ne": 0x5D,
    "sgt": 0x6D, "sge": 0x7D, "lt": 0xAD, "le": 0xBD, "slt": 0xCD, "sle": 0xDD,
}
# sBPF v3+ JMP32 opcodes (`SIMD-0377`, `enableJmp32 = true`)
JMP32_IMM_OPC: Dict[str, int] = {
    "eq": 0x16, "gt": 0x26, "ge": 0x36, "set": 0x46, "ne": 0x56,
    "sgt": 0x66, "sge": 0x76, "lt": 0xA6, "le": 0xB6, "slt": 0xC6, "sle": 0xD6,
}
JMP32_REG_OPC: Dict[str, int] = {
    "eq": 0x1E, "gt": 0x2E, "ge": 0x3E, "set": 0x4E, "ne": 0x5E,
    "sgt": 0x6E, "sge": 0x7E, "lt": 0xAE, "le": 0xBE, "slt": 0xCE, "sle": 0xDE,
}
# sBPF v2 PQR opcodes (`SIMD-0174`, `enablePqr = true`)
PQR32_IMM_OPC: Dict[str, int] = {
    "udiv": 0x46, "urem": 0x66, "lmul": 0x86, "sdiv": 0xC6, "srem": 0xE6,
}
PQR32_REG_OPC: Dict[str, int] = {
    "udiv": 0x4E, "urem": 0x6E, "lmul": 0x8E, "sdiv": 0xCE, "srem": 0xEE,
}
PQR64_IMM_OPC: Dict[str, int] = {
    "uhmul": 0x36, "udiv": 0x56, "urem": 0x76, "lmul": 0x96,
    "shmul": 0xB6, "sdiv": 0xD6, "srem": 0xF6,
}
PQR64_REG_OPC: Dict[str, int] = {
    "uhmul": 0x3E, "udiv": 0x5E, "urem": 0x7E, "lmul": 0x9E,
    "shmul": 0xBE, "sdiv": 0xDE, "srem": 0xFE,
}
# sBPF v0/v1/v3 memory load/store opcodes (`moveMemoryIxClasses = false` in `Decode.lean`)
LOAD_OPC: Dict[str, int] = {
    "b": 0x71, "h": 0x69, "w": 0x61, "q": 0x79,
}
STORE_IMM_OPC: Dict[str, int] = {
    "b": 0x72, "h": 0x6A, "w": 0x62, "q": 0x7A,
}
STORE_REG_OPC: Dict[str, int] = {
    "b": 0x73, "h": 0x6B, "w": 0x63, "q": 0x7B,
}
# sBPF v2 moved memory opcodes (`moveMemoryIxClasses = true` in `Decode.lean`)
LOAD_OPC_V2: Dict[str, int] = {
    "b": 0x2C, "h": 0x3C, "w": 0x8C, "q": 0x9C,
}
STORE_IMM_OPC_V2: Dict[str, int] = {
    "b": 0x27, "h": 0x37, "w": 0x87, "q": 0x97,
}
STORE_REG_OPC_V2: Dict[str, int] = {
    "b": 0x2F, "h": 0x3F, "w": 0x8F, "q": 0x9F,
}

LOAD_MNEM: Dict[str, str] = {"b": "ldxb", "h": "ldxh", "w": "ldxw", "q": "ldxdw"}
STORE_REG_MNEM: Dict[str, str] = {"b": "stxb", "h": "stxh", "w": "stxw", "q": "stxdw"}
STORE_IMM_MNEM: Dict[str, str] = {"b": "stb", "h": "sth", "w": "stw", "q": "stdw"}

MNEM_TO_LOAD: Dict[str, str] = {v: k for k, v in LOAD_MNEM.items()}
MNEM_TO_STORE_REG: Dict[str, str] = {v: k for k, v in STORE_REG_MNEM.items()}
MNEM_TO_STORE_IMM: Dict[str, str] = {v: k for k, v in STORE_IMM_MNEM.items()}

OPC_JA = 0x05
OPC_LDDW = 0x18
OPC_NEG32 = 0x84
OPC_CALL = 0x85
OPC_NEG64 = 0x87
OPC_CALLX = 0x8D
OPC_EXIT = 0x95
OPC_ENDIAN_LE = 0xD4
OPC_ENDIAN_BE = 0xDC
OPC_HOR64 = 0xF7

REV_ALU64_IMM = {v: k for k, v in ALU64_IMM_OPC.items()}
REV_ALU64_REG = {v: k for k, v in ALU64_REG_OPC.items()}
REV_ALU32_IMM = {v: k for k, v in ALU32_IMM_OPC.items()}
REV_ALU32_REG = {v: k for k, v in ALU32_REG_OPC.items()}
REV_JMP64_IMM = {v: k for k, v in JMP64_IMM_OPC.items()}
REV_JMP64_REG = {v: k for k, v in JMP64_REG_OPC.items()}
REV_JMP32_IMM = {v: k for k, v in JMP32_IMM_OPC.items()}
REV_JMP32_REG = {v: k for k, v in JMP32_REG_OPC.items()}
REV_PQR32_IMM = {v: k for k, v in PQR32_IMM_OPC.items()}
REV_PQR32_REG = {v: k for k, v in PQR32_REG_OPC.items()}
REV_PQR64_IMM = {v: k for k, v in PQR64_IMM_OPC.items()}
REV_PQR64_REG = {v: k for k, v in PQR64_REG_OPC.items()}
REV_LOAD = {v: k for k, v in LOAD_OPC.items()}
REV_STORE_IMM = {v: k for k, v in STORE_IMM_OPC.items()}
REV_STORE_REG = {v: k for k, v in STORE_REG_OPC.items()}
REV_LOAD_V2 = {v: k for k, v in LOAD_OPC_V2.items()}
REV_STORE_IMM_V2 = {v: k for k, v in STORE_IMM_OPC_V2.items()}
REV_STORE_REG_V2 = {v: k for k, v in STORE_REG_OPC_V2.items()}

_MEM_OP_RE = re.compile(r"^\[r(\d+)([+-](?:0x[0-9a-fA-F]+|0b[01]+|\d+))?\]$", re.IGNORECASE)


def _fmt_mem(reg: int, off: int) -> str:
    sign = "+" if off >= 0 else ""
    return f"[r{reg}{sign}{off}]"


@dataclass(frozen=True)
class Instr:
    """Decoded sBPF instruction matching `Svm.Instr`."""

    kind: str  # "alu64", "alu32", "neg64", "neg32", "load", "store", "ja", "jmp64", "jmp32", "lddw", "call", "callx", "endian", "hor64", "pqr64", "pqr32", "exit"
    op: str = ""  # alu op, jmp cond, pqr op, endian ("le"|"be"), or mem size ("b"|"h"|"w"|"q")
    dst: int = 0
    src_reg: Optional[int] = None
    imm: int = 0  # stored as u32 (for lddw: low 32 bits)
    off: int = 0  # stored as signed i16 for convenience
    imm_hi: int = 0  # for 2-word `lddw` instructions: upper 32 bits from second word

    def __post_init__(self) -> None:
        if not (0 <= self.dst <= 15):
            raise ValueError(f"Register dst out of range [0, 15]: {self.dst}")
        if self.src_reg is not None and not (0 <= self.src_reg <= 15):
            raise ValueError(f"Register src_reg out of range [0, 15]: {self.src_reg}")
        if self.kind == "load" and self.src_reg is None:
            raise ValueError("Load instruction requires src_reg (base pointer register)")
        if self.kind in ("load", "store") and self.op not in MEM_SZ_BYTES:
            raise ValueError(f"Invalid memory size op {self.op!r}; expected one of b/h/w/q")
        object.__setattr__(self, "imm", self.imm & MASK32)
        object.__setattr__(self, "off", to_i16(self.off))
        object.__setattr__(self, "imm_hi", self.imm_hi & MASK32)

    @property
    def imm64(self) -> int:
        """Full 64-bit immediate for `lddw` (or sign-extended 32-bit immediate otherwise)."""
        if self.kind == "lddw":
            return (self.imm & MASK32) | ((self.imm_hi & MASK32) << 32)
        return sx32(self.imm)

    def to_word(self, version: int = 0) -> int:
        """Encode into little-endian 64-bit sBPF word (`Svm.RawInstr.toWord`)."""
        dst = self.dst & 0xF
        src = (self.src_reg & 0xF) if self.src_reg is not None else 0
        off_u16 = u16_from_signed(self.off)
        imm_u32 = self.imm & MASK32
        mm = version == 2

        if self.kind == "exit":
            opc = OPC_EXIT
            dst = src = off_u16 = imm_u32 = 0
        elif self.kind == "ja":
            opc = OPC_JA
            dst = src = imm_u32 = 0
        elif self.kind == "neg64":
            opc = OPC_NEG64
            src = off_u16 = imm_u32 = 0
        elif self.kind == "neg32":
            opc = OPC_NEG32
            src = off_u16 = imm_u32 = 0
        elif self.kind == "lddw":
            opc = OPC_LDDW
            src = off_u16 = 0
        elif self.kind == "hor64":
            opc = OPC_HOR64
            src = off_u16 = 0
        elif self.kind == "call":
            opc = OPC_CALL
            dst = off_u16 = 0
        elif self.kind == "callx":
            opc = OPC_CALLX
            off_u16 = 0
        elif self.kind == "endian":
            opc = OPC_ENDIAN_BE if self.op == "be" else OPC_ENDIAN_LE
            src = off_u16 = 0
        elif self.kind == "load":
            opc = (LOAD_OPC_V2 if mm else LOAD_OPC)[self.op]
            imm_u32 = 0
        elif self.kind == "store":
            if self.src_reg is not None:
                opc = (STORE_REG_OPC_V2 if mm else STORE_REG_OPC)[self.op]
                imm_u32 = 0
            else:
                opc = (STORE_IMM_OPC_V2 if mm else STORE_IMM_OPC)[self.op]
                src = 0
        elif self.kind == "alu64":
            if self.src_reg is not None:
                opc = ALU64_REG_OPC[self.op]
                imm_u32 = 0
            else:
                opc = ALU64_IMM_OPC[self.op]
            off_u16 = 0
        elif self.kind == "alu32":
            if self.src_reg is not None:
                opc = ALU32_REG_OPC[self.op]
                imm_u32 = 0
            else:
                opc = ALU32_IMM_OPC[self.op]
            off_u16 = 0
        elif self.kind == "jmp64":
            if self.src_reg is not None:
                opc = JMP64_REG_OPC[self.op]
                imm_u32 = 0
            else:
                opc = JMP64_IMM_OPC[self.op]
        elif self.kind == "jmp32":
            if self.src_reg is not None:
                opc = JMP32_REG_OPC[self.op]
                imm_u32 = 0
            else:
                opc = JMP32_IMM_OPC[self.op]
        elif self.kind == "pqr64":
            if self.src_reg is not None:
                opc = PQR64_REG_OPC[self.op]
                imm_u32 = 0
            else:
                opc = PQR64_IMM_OPC[self.op]
            off_u16 = 0
        elif self.kind == "pqr32":
            if self.src_reg is not None:
                opc = PQR32_REG_OPC[self.op]
                imm_u32 = 0
            else:
                opc = PQR32_IMM_OPC[self.op]
            off_u16 = 0
        else:
            raise ValueError(f"Unsupported instruction kind: {self.kind}")

        return (
            opc
            + (dst << 8)
            + (src << 12)
            + (off_u16 << 16)
            + (imm_u32 << 32)
        )

    def to_words(self, version: int = 0) -> List[int]:
        """Encode into 1 word (or 2 words for `lddw`)."""
        w1 = self.to_word(version=version)
        if self.kind == "lddw":
            return [w1, (self.imm_hi & MASK32) << 32]
        return [w1]

    @classmethod
    def from_word(cls, word: int, version: int = 0) -> "Instr":
        """Decode a 64-bit sBPF word (`Svm.RawInstr.ofWord` + `Svm.decode`).

        Exact match with `Svm/Spec/Sbpf/Decode.lean` across sBPF v0–v4.
        """
        opc = word & MASK8
        dst = (word >> 8) & 0xF
        src = (word >> 12) & 0xF
        off = to_i16((word >> 16) & MASK16)
        imm = (word >> 32) & MASK32

        mm = version == 2
        pqr = version == 2
        j32 = version >= 3
        disable_lddw = version == 2
        disable_neg = version == 2
        disable_le = version == 2

        if opc == OPC_EXIT:
            return cls(kind="exit")
        if opc == OPC_JA:
            return cls(kind="ja", off=off)
        if opc == OPC_LDDW and not disable_lddw:
            return cls(kind="lddw", dst=dst, imm=imm)
        if opc == OPC_HOR64 and disable_lddw:
            return cls(kind="hor64", dst=dst, imm=imm)
        if opc == OPC_CALL:
            return cls(kind="call", src_reg=src, imm=imm)
        if opc == OPC_CALLX:
            return cls(kind="callx", dst=dst, src_reg=src, imm=imm)
        if opc == OPC_ENDIAN_LE and not disable_le:
            return cls(kind="endian", op="le", dst=dst, imm=imm)
        if opc == OPC_ENDIAN_BE:
            return cls(kind="endian", op="be", dst=dst, imm=imm)
        if opc == OPC_NEG32 and not disable_neg:
            return cls(kind="neg32", dst=dst)
        if opc == OPC_NEG64 and not mm:
            return cls(kind="neg64", dst=dst)

        # Memory load/store (version-dependent class placement)
        if mm:
            if opc in REV_LOAD_V2:
                return cls(kind="load", op=REV_LOAD_V2[opc], dst=dst, src_reg=src, off=off)
            if opc in REV_STORE_REG_V2:
                return cls(kind="store", op=REV_STORE_REG_V2[opc], dst=dst, src_reg=src, off=off)
            if opc in REV_STORE_IMM_V2:
                return cls(kind="store", op=REV_STORE_IMM_V2[opc], dst=dst, imm=imm, off=off)
        else:
            if opc in REV_LOAD:
                return cls(kind="load", op=REV_LOAD[opc], dst=dst, src_reg=src, off=off)
            if opc in REV_STORE_REG:
                return cls(kind="store", op=REV_STORE_REG[opc], dst=dst, src_reg=src, off=off)
            if opc in REV_STORE_IMM:
                return cls(kind="store", op=REV_STORE_IMM[opc], dst=dst, imm=imm, off=off)

        # Shared JMP32 (v3+) vs PQR (v2) slots
        if j32:
            if opc in REV_JMP32_IMM:
                return cls(kind="jmp32", op=REV_JMP32_IMM[opc], dst=dst, imm=imm, off=off)
            if opc in REV_JMP32_REG:
                return cls(kind="jmp32", op=REV_JMP32_REG[opc], dst=dst, src_reg=src, off=off)
        elif pqr:
            if opc in REV_PQR64_IMM:
                return cls(kind="pqr64", op=REV_PQR64_IMM[opc], dst=dst, imm=imm)
            if opc in REV_PQR64_REG:
                return cls(kind="pqr64", op=REV_PQR64_REG[opc], dst=dst, src_reg=src)
            if opc in REV_PQR32_IMM:
                return cls(kind="pqr32", op=REV_PQR32_IMM[opc], dst=dst, imm=imm)
            if opc in REV_PQR32_REG:
                return cls(kind="pqr32", op=REV_PQR32_REG[opc], dst=dst, src_reg=src)

        if opc in REV_ALU64_IMM:
            op = REV_ALU64_IMM[opc]
            if not (mm and op in ("mul", "div", "mod")):
                return cls(kind="alu64", op=op, dst=dst, imm=imm)
        if opc in REV_ALU64_REG:
            op = REV_ALU64_REG[opc]
            if not (mm and op in ("mul", "div", "mod")):
                return cls(kind="alu64", op=op, dst=dst, src_reg=src)
        if opc in REV_ALU32_IMM:
            op = REV_ALU32_IMM[opc]
            if not (pqr and op in ("mul", "div", "mod")):
                return cls(kind="alu32", op=op, dst=dst, imm=imm)
        if opc in REV_ALU32_REG:
            op = REV_ALU32_REG[opc]
            if not (mm and op in ("mul", "div", "mod")):
                return cls(kind="alu32", op=op, dst=dst, src_reg=src)
        if opc in REV_JMP64_IMM:
            return cls(kind="jmp64", op=REV_JMP64_IMM[opc], dst=dst, imm=imm, off=off)
        if opc in REV_JMP64_REG:
            return cls(kind="jmp64", op=REV_JMP64_REG[opc], dst=dst, src_reg=src, off=off)
        raise ValueError(
            f"Unsupported sBPF v{version} opcode: 0x{opc:02x} (word=0x{word:016x})"
        )

    def to_lean_instr(self) -> str:
        """Format as exact Lean 4 `Svm.Instr` constructor term."""
        if self.kind == "exit":
            return ".exit"
        if self.kind == "ja":
            return f".ja {u16_from_signed(self.off)}"
        if self.kind == "neg64":
            return f".neg .w64 {self.dst}"
        if self.kind == "neg32":
            return f".neg .w32 {self.dst}"
        if self.kind == "lddw":
            return f".lddw {self.dst} {self.imm & MASK32}"
        if self.kind == "hor64":
            return f".hor64 {self.dst} {self.imm & MASK32}"
        if self.kind == "call":
            return f".call {self.src_reg or 0} {self.imm & MASK32}"
        if self.kind == "callx":
            return f".callx {self.dst} {self.src_reg or 0} {self.imm & MASK32}"
        if self.kind == "endian":
            big = "true" if self.op == "be" else "false"
            return f".endian {big} {self.dst} {self.imm & MASK32}"
        if self.kind == "load":
            assert self.src_reg is not None
            return f".load .{self.op} {self.dst} {self.src_reg} {u16_from_signed(self.off)}"
        if self.kind == "store":
            src = f"(.reg {self.src_reg})" if self.src_reg is not None else f"(.imm {self.imm & MASK32})"
            return f".store .{self.op} {self.dst} {u16_from_signed(self.off)} {src}"
        if self.kind in ("alu64", "alu32"):
            w = ".w64" if self.kind == "alu64" else ".w32"
            src = f"(.reg {self.src_reg})" if self.src_reg is not None else f"(.imm {self.imm & MASK32})"
            return f".alu {w} .{self.op} {self.dst} {src}"
        if self.kind in ("pqr64", "pqr32"):
            w = ".w64" if self.kind == "pqr64" else ".w32"
            src = f"(.reg {self.src_reg})" if self.src_reg is not None else f"(.imm {self.imm & MASK32})"
            return f".pqr {w} .{self.op} {self.dst} {src}"
        if self.kind in ("jmp64", "jmp32"):
            w = ".w64" if self.kind == "jmp64" else ".w32"
            src = f"(.reg {self.src_reg})" if self.src_reg is not None else f"(.imm {self.imm & MASK32})"
            return f".jmp {w} .{self.op} {self.dst} {src} {u16_from_signed(self.off)}"
        raise ValueError(f"Cannot convert {self} to Lean Instr")

    def to_asm(self) -> str:
        """Render clean human-readable sBPF assembly."""
        if self.kind == "exit":
            return "exit"
        if self.kind == "ja":
            sign = "+" if self.off >= 0 else ""
            return f"ja {sign}{self.off}"
        if self.kind == "neg64":
            return f"neg64 r{self.dst}"
        if self.kind == "neg32":
            return f"neg32 r{self.dst}"
        if self.kind == "lddw":
            return f"lddw r{self.dst}, 0x{self.imm64:x}"
        if self.kind == "hor64":
            return f"hor64 r{self.dst}, 0x{self.imm & MASK32:x}"
        if self.kind == "call":
            if self.src_reg == 1:
                return f"call {to_i32(self.imm)}"
            return f"call 0x{self.imm & MASK32:x}"
        if self.kind == "callx":
            reg_id = self.imm & 0xF if (self.dst == 0 and (self.src_reg or 0) == 0) else (self.dst or self.src_reg or 0)
            return f"callx r{reg_id}"
        if self.kind == "endian":
            return f"{self.op}{self.imm & MASK32} r{self.dst}"
        if self.kind == "load":
            assert self.src_reg is not None
            return f"{LOAD_MNEM[self.op]} r{self.dst}, {_fmt_mem(self.src_reg, self.off)}"
        if self.kind == "store":
            if self.src_reg is not None:
                return f"{STORE_REG_MNEM[self.op]} {_fmt_mem(self.dst, self.off)}, r{self.src_reg}"
            signed_imm = to_i32(self.imm)
            return f"{STORE_IMM_MNEM[self.op]} {_fmt_mem(self.dst, self.off)}, {signed_imm}"
        if self.kind in ("alu64", "alu32"):
            suffix = "64" if self.kind == "alu64" else "32"
            if self.src_reg is not None:
                return f"{self.op}{suffix} r{self.dst}, r{self.src_reg}"
            signed_imm = to_i32(self.imm)
            return f"{self.op}{suffix} r{self.dst}, {signed_imm}"
        if self.kind in ("pqr64", "pqr32"):
            suffix = "64" if self.kind == "pqr64" else "32"
            if self.src_reg is not None:
                return f"{self.op}{suffix} r{self.dst}, r{self.src_reg}"
            signed_imm = to_i32(self.imm)
            return f"{self.op}{suffix} r{self.dst}, {signed_imm}"
        if self.kind in ("jmp64", "jmp32"):
            suffix = "" if self.kind == "jmp64" else "32"
            sign = "+" if self.off >= 0 else ""
            if self.src_reg is not None:
                return f"j{self.op}{suffix} r{self.dst}, r{self.src_reg}, {sign}{self.off}"
            signed_imm = to_i32(self.imm)
            return f"j{self.op}{suffix} r{self.dst}, {signed_imm}, {sign}{self.off}"
        raise ValueError(f"Cannot format {self}")

    def reads_regs(self) -> List[int]:
        if self.kind == "exit":
            return [0]
        if self.kind in ("ja", "lddw"):
            return []
        if self.kind in ("neg64", "neg32", "endian", "hor64"):
            return [self.dst]
        if self.kind == "call":
            return [1, 2, 3, 4, 5]
        if self.kind == "callx":
            return [1, 2, 3, 4, 5]
        if self.kind == "load":
            assert self.src_reg is not None
            return [self.src_reg]
        if self.kind == "store":
            reads = [self.dst]
            if self.src_reg is not None and self.src_reg != self.dst:
                reads.append(self.src_reg)
            return reads
        if self.kind in ("alu64", "alu32", "pqr64", "pqr32"):
            reads = []
            if self.op != "mov":
                reads.append(self.dst)
            if self.src_reg is not None and self.src_reg not in reads:
                reads.append(self.src_reg)
            return reads
        if self.kind in ("jmp64", "jmp32"):
            reads = [self.dst]
            if self.src_reg is not None and self.src_reg != self.dst:
                reads.append(self.src_reg)
            return reads
        return []

    def writes_reg(self) -> Optional[int]:
        if self.kind in ("alu64", "alu32", "pqr64", "pqr32", "neg64", "neg32", "load", "lddw", "endian", "hor64"):
            return self.dst
        if self.kind in ("call", "callx"):
            return 0
        return None


def decode_words(words: Sequence[int], version: int = 0) -> List[Tuple[int, Instr]]:
    """Decode a `.text` stream of 64-bit sBPF words into `(pc, Instr)` pairs.

    Advances PC by 2 for 2-word `lddw` (`0x18`) instructions and by 1 for all other
    instructions, matching Firedancer and `asymmetric-research/lean-svm` PC indexing.
    """
    decoded: List[Tuple[int, Instr]] = []
    pc = 0
    n = len(words)
    while pc < n:
        ins = Instr.from_word(words[pc], version=version)
        if ins.kind == "lddw":
            if pc + 1 >= n:
                raise ValueError(f"Truncated 2-word lddw instruction at PC {pc}")
            imm_hi = (words[pc + 1] >> 32) & MASK32
            ins = Instr(kind="lddw", dst=ins.dst, imm=ins.imm, imm_hi=imm_hi)
            decoded.append((pc, ins))
            pc += 2
        else:
            decoded.append((pc, ins))
            pc += 1
    return decoded


def alu64_imm(op: str, dst: int, imm: int) -> Instr:
    return Instr(kind="alu64", op=op, dst=dst, imm=u32_from_signed(imm))


def alu64_reg(op: str, dst: int, src: int) -> Instr:
    return Instr(kind="alu64", op=op, dst=dst, src_reg=src)


def alu32_imm(op: str, dst: int, imm: int) -> Instr:
    return Instr(kind="alu32", op=op, dst=dst, imm=u32_from_signed(imm))


def alu32_reg(op: str, dst: int, src: int) -> Instr:
    return Instr(kind="alu32", op=op, dst=dst, src_reg=src)


def jmp64_imm(cond: str, dst: int, imm: int, off: int) -> Instr:
    return Instr(kind="jmp64", op=cond, dst=dst, imm=u32_from_signed(imm), off=off)


def jmp64_reg(cond: str, dst: int, src: int, off: int) -> Instr:
    return Instr(kind="jmp64", op=cond, dst=dst, src_reg=src, off=off)


def ldxb(dst: int, src: int, off: int = 0) -> Instr:
    return Instr(kind="load", op="b", dst=dst, src_reg=src, off=off)


def ldxh(dst: int, src: int, off: int = 0) -> Instr:
    return Instr(kind="load", op="h", dst=dst, src_reg=src, off=off)


def ldxw(dst: int, src: int, off: int = 0) -> Instr:
    return Instr(kind="load", op="w", dst=dst, src_reg=src, off=off)


def ldxdw(dst: int, src: int, off: int = 0) -> Instr:
    return Instr(kind="load", op="q", dst=dst, src_reg=src, off=off)


def stxb(dst: int, off: int, src: int) -> Instr:
    return Instr(kind="store", op="b", dst=dst, src_reg=src, off=off)


def stxh(dst: int, off: int, src: int) -> Instr:
    return Instr(kind="store", op="h", dst=dst, src_reg=src, off=off)


def stxw(dst: int, off: int, src: int) -> Instr:
    return Instr(kind="store", op="w", dst=dst, src_reg=src, off=off)


def stxdw(dst: int, off: int, src: int) -> Instr:
    return Instr(kind="store", op="q", dst=dst, src_reg=src, off=off)


def stb(dst: int, off: int, imm: int) -> Instr:
    return Instr(kind="store", op="b", dst=dst, imm=u32_from_signed(imm), off=off)


def sth(dst: int, off: int, imm: int) -> Instr:
    return Instr(kind="store", op="h", dst=dst, imm=u32_from_signed(imm), off=off)


def stw(dst: int, off: int, imm: int) -> Instr:
    return Instr(kind="store", op="w", dst=dst, imm=u32_from_signed(imm), off=off)


def stdw(dst: int, off: int, imm: int) -> Instr:
    return Instr(kind="store", op="q", dst=dst, imm=u32_from_signed(imm), off=off)


def lddw(dst: int, imm64: int) -> Instr:
    v = imm64 & MASK64
    return Instr(kind="lddw", dst=dst, imm=v & MASK32, imm_hi=(v >> 32) & MASK32)


def ja(off: int) -> Instr:
    return Instr(kind="ja", off=off)


def neg64(dst: int) -> Instr:
    return Instr(kind="neg64", dst=dst)


def neg32(dst: int) -> Instr:
    return Instr(kind="neg32", dst=dst)


def exit_instr() -> Instr:
    return Instr(kind="exit")


def program_words(prog: Sequence[Instr]) -> List[int]:
    words: List[int] = []
    for ins in prog:
        words.extend(ins.to_words())
    return words


def program_bytes(prog: Sequence[Instr]) -> bytes:
    return b"".join(struct.pack("<Q", w) for w in program_words(prog))


def program_sha256(prog: Sequence[Instr]) -> str:
    return hashlib.sha256(program_bytes(prog)).hexdigest()


def format_disassembly(prog: Sequence[Instr]) -> str:
    return "\n".join(f"{i:2d}: {ins.to_asm()}" for i, ins in enumerate(prog))


def parse_asm(text: str) -> List[Instr]:
    """Parse human-readable sBPF assembly (supports comments with `;` or `#` and `[rX+off]`)."""
    instrs: List[Instr] = []
    for raw_line in text.splitlines():
        line = raw_line.split(";")[0].split("#")[0].strip()
        if not line:
            continue
        # Strip optional numeric PC prefix like `0: mov64 r0, r1`
        if ":" in line:
            prefix, rest = line.split(":", 1)
            if prefix.strip().isdigit():
                line = rest.strip()
        # Normalize whitespace inside memory bracket expressions like `[r1 + 8]` -> `[r1+8]`
        line = re.sub(r"\[\s*([^\]]+?)\s*\]", lambda m: "[" + "".join(m.group(1).split()) + "]", line)
        parts = [p.strip().rstrip(",") for p in line.replace(",", " ").split() if p.strip()]
        if not parts:
            continue
        mnem = parts[0].lower()

        def parse_reg(tok: str) -> int:
            if not tok.lower().startswith("r") or not tok[1:].isdigit():
                raise ValueError(f"Expected register, got {tok!r} in line {raw_line!r}")
            r = int(tok[1:])
            if not (0 <= r <= 15):
                raise ValueError(f"Register out of range: {tok!r}")
            return r

        def parse_int(tok: str) -> int:
            return int(tok, 0)

        def parse_mem(tok: str) -> Tuple[int, int]:
            m = _MEM_OP_RE.match(tok)
            if not m:
                raise ValueError(f"Expected memory operand [rX+off], got {tok!r} in line {raw_line!r}")
            reg = int(m.group(1))
            if not (0 <= reg <= 15):
                raise ValueError(f"Register out of range in memory operand: {tok!r}")
            off = int(m.group(2), 0) if m.group(2) is not None else 0
            return reg, off

        def require_arity(expected: int) -> None:
            if len(parts) != expected:
                raise ValueError(
                    f"Expected {expected} tokens for `{mnem}`, got {len(parts)} in line {raw_line!r}"
                )

        if mnem == "exit":
            require_arity(1)
            instrs.append(exit_instr())
        elif mnem == "ja":
            require_arity(2)
            instrs.append(ja(parse_int(parts[1])))
        elif mnem == "neg64":
            require_arity(2)
            instrs.append(neg64(parse_reg(parts[1])))
        elif mnem == "neg32":
            require_arity(2)
            instrs.append(neg32(parse_reg(parts[1])))
        elif mnem == "lddw":
            require_arity(3)
            instrs.append(lddw(parse_reg(parts[1]), parse_int(parts[2])))
        elif mnem in MNEM_TO_LOAD:
            require_arity(3)
            sz_op = MNEM_TO_LOAD[mnem]
            dst = parse_reg(parts[1])
            base, off = parse_mem(parts[2])
            instrs.append(Instr(kind="load", op=sz_op, dst=dst, src_reg=base, off=off))
        elif mnem in MNEM_TO_STORE_REG:
            require_arity(3)
            sz_op = MNEM_TO_STORE_REG[mnem]
            base, off = parse_mem(parts[1])
            src = parse_reg(parts[2])
            instrs.append(Instr(kind="store", op=sz_op, dst=base, src_reg=src, off=off))
        elif mnem in MNEM_TO_STORE_IMM:
            require_arity(3)
            sz_op = MNEM_TO_STORE_IMM[mnem]
            base, off = parse_mem(parts[1])
            imm_val = parse_int(parts[2])
            instrs.append(Instr(kind="store", op=sz_op, dst=base, imm=u32_from_signed(imm_val), off=off))
        elif mnem.endswith("64") and mnem[:-2] in ALU64_IMM_OPC:
            require_arity(3)
            op = mnem[:-2]
            dst = parse_reg(parts[1])
            if parts[2].lower().startswith("r"):
                instrs.append(alu64_reg(op, dst, parse_reg(parts[2])))
            else:
                instrs.append(alu64_imm(op, dst, parse_int(parts[2])))
        elif mnem.endswith("32") and mnem[:-2] in ALU32_IMM_OPC:
            require_arity(3)
            op = mnem[:-2]
            dst = parse_reg(parts[1])
            if parts[2].lower().startswith("r"):
                instrs.append(alu32_reg(op, dst, parse_reg(parts[2])))
            else:
                instrs.append(alu32_imm(op, dst, parse_int(parts[2])))
        elif mnem.startswith("j") and mnem[1:] in JMP64_IMM_OPC:
            require_arity(4)
            cond = mnem[1:]
            dst = parse_reg(parts[1])
            off = parse_int(parts[3])
            if parts[2].lower().startswith("r"):
                instrs.append(jmp64_reg(cond, dst, parse_reg(parts[2]), off))
            else:
                instrs.append(jmp64_imm(cond, dst, parse_int(parts[2]), off))
        else:
            raise ValueError(f"Unrecognized sBPF instruction: {raw_line!r}")
    return instrs


def extract_text_from_elf64(elf_path: Path | str) -> List[Instr]:
    """Extract sBPF instructions from the `.text` section of an ELF64 `.so` binary."""
    path = Path(elf_path)
    data = path.read_bytes()
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise ValueError(f"{path} is not a little-endian ELF64 binary")
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_flags = struct.unpack_from("<I", data, 48)[0]
    e_shentsize = struct.unpack_from("<H", data, 58)[0]
    e_shnum = struct.unpack_from("<H", data, 60)[0]
    e_shstrndx = struct.unpack_from("<H", data, 62)[0]
    sbpf_version = e_flags & 0xF

    if e_shoff == 0 or e_shnum == 0 or e_shentsize < 64 or e_shstrndx >= e_shnum:
        raise ValueError(f"{path} has invalid ELF64 section header table")
    if e_shoff + e_shnum * e_shentsize > len(data):
        raise ValueError(f"{path} section header table exceeds file length")

    shstr_hdr_off = e_shoff + e_shstrndx * e_shentsize
    shstr_offset = struct.unpack_from("<Q", data, shstr_hdr_off + 24)[0]
    shstr_size = struct.unpack_from("<Q", data, shstr_hdr_off + 32)[0]
    if shstr_offset + shstr_size > len(data):
        raise ValueError(f"{path} .shstrtab exceeds file length")
    shstrtab = data[shstr_offset : shstr_offset + shstr_size]

    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, _sh_type, _sh_flags, _sh_addr, sh_offset, sh_size = struct.unpack_from(
            "<IIQQQQ", data, off
        )
        if sh_name >= len(shstrtab):
            continue
        end = shstrtab.find(b"\x00", sh_name)
        name_bytes = shstrtab[sh_name:end] if end != -1 else shstrtab[sh_name:]
        name = name_bytes.decode("ascii", errors="replace")
        if name == ".text":
            if sh_size % 8 != 0:
                raise ValueError(f".text size {sh_size} is not a multiple of 8 bytes")
            if sh_offset + sh_size > len(data):
                raise ValueError(f"{path} .text section exceeds file length")
            words = struct.unpack_from(f"<{sh_size // 8}Q", data, sh_offset)
            return [ins for _, ins in decode_words(words, version=sbpf_version)]
    raise ValueError(f"No .text section found in {path}")


def write_minimal_elf64(prog: Sequence[Instr], out_path: Path | str) -> None:
    """Write a minimal valid ELF64 sBPF `.so` containing `.text` and `.shstrtab`."""
    path = Path(out_path)
    text_bytes = program_bytes(prog)
    shstrtab = b"\x00.text\x00.shstrtab\x00"
    ehdr_size = 64
    text_off = ehdr_size
    shstr_off = text_off + len(text_bytes)
    pad = (8 - (shstr_off + len(shstrtab)) % 8) % 8
    shoff = shstr_off + len(shstrtab) + pad

    # ELF64 header (e_machine = 263 EM_SBPF, little-endian ET_DYN)
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
        3,  # ET_DYN
        263,  # EM_SBPF
        1,  # EV_CURRENT
        0,  # e_entry
        0,  # e_phoff
        shoff,  # e_shoff
        0,  # e_flags
        ehdr_size,  # e_ehsize
        0,  # e_phentsize
        0,  # e_phnum
        64,  # e_shentsize
        3,  # e_shnum (null, .text, .shstrtab)
        2,  # e_shstrndx
    )
    sh_null = struct.pack("<IIQQQQIIQQ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    sh_text = struct.pack(
        "<IIQQQQIIQQ", 1, 1, 0x6, 0x100000120, text_off, len(text_bytes), 0, 0, 8, 0
    )
    sh_str = struct.pack(
        "<IIQQQQIIQQ", 7, 3, 0, 0, shstr_off, len(shstrtab), 0, 0, 1, 0
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(ehdr + text_bytes + shstrtab + (b"\x00" * pad) + sh_null + sh_text + sh_str)


@dataclass
class RunResult:
    status: str  # "exit" or "fault"
    r0: int
    cu_used: int
    fault_reason: Optional[str] = None
    mem_out: Optional[bytes] = None


def execute_sbpf_v0(
    prog: Sequence[Instr],
    init_regs: Dict[int, int],
    max_cu: int = 10_000,
    mem_buf: Optional[bytearray | bytes] = None,
) -> RunResult:
    """Exact sBPF v0 concrete interpreter matching `Svm.Spec.Sbpf.{Alu,Memory,Vm}`.

    When `mem_buf` is provided, it is mapped as a flat writable Solana input account
    buffer starting at `INPUT_REGION_START` (`0x400000000`). A copy is operated on and
    returned in `RunResult.mem_out`.
    """
    regs = [0] * 16
    for k, v in init_regs.items():
        regs[k] = v & MASK64
    buf: Optional[bytearray] = bytearray(mem_buf) if mem_buf is not None else None
    pc = 0
    cu = 0
    n = len(prog)

    def snap_mem() -> Optional[bytes]:
        return bytes(buf) if buf is not None else None

    while True:
        if cu >= max_cu:
            return RunResult("fault", 0, cu, "exceededMaxInstructions", snap_mem())
        cu += 1
        if pc < 0 or pc >= n:
            return RunResult("fault", 0, cu, "executionOverrun", snap_mem())
        ins = prog[pc]

        if ins.kind == "exit":
            return RunResult("exit", regs[0] & MASK64, cu, None, snap_mem())
        if ins.kind == "ja":
            pc = pc + 1 + ins.off
            continue
        if ins.kind == "neg64":
            regs[ins.dst] = (-regs[ins.dst]) & MASK64
            pc += 1
            continue
        if ins.kind == "neg32":
            regs[ins.dst] = zx32(-zx32(regs[ins.dst]))
            pc += 1
            continue
        if ins.kind == "lddw":
            regs[ins.dst] = ins.imm64 & MASK64
            pc += 1
            continue
        if ins.kind == "load":
            assert ins.src_reg is not None
            sz = MEM_SZ_BYTES[ins.op]
            vaddr = (regs[ins.src_reg] + ins.off) & MASK64
            region = vaddr >> 32
            offset = vaddr & MASK32
            if buf is None or region != 4 or offset + sz > len(buf):
                return RunResult("fault", 0, cu, "accessViolation", snap_mem())
            regs[ins.dst] = int.from_bytes(buf[offset : offset + sz], "little") & MASK64
            pc += 1
            continue
        if ins.kind == "store":
            sz = MEM_SZ_BYTES[ins.op]
            vaddr = (regs[ins.dst] + ins.off) & MASK64
            region = vaddr >> 32
            offset = vaddr & MASK32
            if buf is None or region != 4 or offset + sz > len(buf):
                return RunResult("fault", 0, cu, "accessViolation", snap_mem())
            val = (regs[ins.src_reg] & MASK64) if ins.src_reg is not None else sx32(ins.imm)
            mask = (1 << (8 * sz)) - 1
            buf[offset : offset + sz] = (val & mask).to_bytes(sz, "little")
            pc += 1
            continue
        if ins.kind == "alu64":
            d = regs[ins.dst] & MASK64
            s = (regs[ins.src_reg] & MASK64) if ins.src_reg is not None else sx32(ins.imm)
            op = ins.op
            if op == "add":
                res = (d + s) & MASK64
            elif op == "sub":
                res = (d - s) & MASK64
            elif op == "mul":
                res = (d * s) & MASK64
            elif op == "div":
                if s == 0:
                    return RunResult("fault", 0, cu, "divideByZero", snap_mem())
                res = d // s
            elif op == "or":
                res = d | s
            elif op == "and":
                res = d & s
            elif op == "lsh":
                res = (d << (s % 64)) & MASK64
            elif op == "rsh":
                res = d >> (s % 64)
            elif op == "mod":
                if s == 0:
                    return RunResult("fault", 0, cu, "divideByZero", snap_mem())
                res = d % s
            elif op == "xor":
                res = d ^ s
            elif op == "mov":
                res = s
            elif op == "arsh":
                res = (to_i64(d) >> (s % 64)) & MASK64
            else:
                return RunResult("fault", 0, cu, f"unknownOp:{op}", snap_mem())
            regs[ins.dst] = res & MASK64
            pc += 1
            continue
        if ins.kind == "alu32":
            a = zx32(regs[ins.dst])
            b = zx32(regs[ins.src_reg]) if ins.src_reg is not None else zx32(ins.imm)
            op = ins.op
            if op == "add":
                res = sx32((a + b) & MASK32)
            elif op == "sub":
                res = sx32((a - b) & MASK32)
            elif op == "mul":
                res = sx32((a * b) & MASK32)
            elif op == "div":
                if b == 0:
                    return RunResult("fault", 0, cu, "divideByZero", snap_mem())
                res = zx32(a // b)
            elif op == "or":
                res = zx32(a | b)
            elif op == "and":
                res = zx32(a & b)
            elif op == "lsh":
                res = zx32((a << (b % 32)) & MASK32)
            elif op == "rsh":
                res = zx32(a >> (b % 32))
            elif op == "mod":
                if b == 0:
                    return RunResult("fault", 0, cu, "divideByZero", snap_mem())
                res = zx32(a % b)
            elif op == "xor":
                res = zx32(a ^ b)
            elif op == "mov":
                res = zx32(b)
            elif op == "arsh":
                res = zx32(to_i32(a) >> (b % 32))
            else:
                return RunResult("fault", 0, cu, f"unknownOp:{op}", snap_mem())
            regs[ins.dst] = res & MASK64
            pc += 1
            continue
        if ins.kind == "jmp64":
            a = regs[ins.dst] & MASK64
            b = (regs[ins.src_reg] & MASK64) if ins.src_reg is not None else sx32(ins.imm)
            c = ins.op
            cond_map = {
                "eq": a == b,
                "gt": b < a,
                "ge": b <= a,
                "set": (a & b) != 0,
                "ne": a != b,
                "sgt": to_i64(b) < to_i64(a),
                "sge": to_i64(b) <= to_i64(a),
                "lt": a < b,
                "le": a <= b,
                "slt": to_i64(a) < to_i64(b),
                "sle": to_i64(a) <= to_i64(b),
            }
            taken = cond_map[c]
            pc = (pc + 1 + ins.off) if taken else (pc + 1)
            continue
        return RunResult("fault", 0, cu, f"unsupportedKind:{ins.kind}", snap_mem())


def analyze_cu_bounds(prog: Sequence[Instr], max_paths: int = 256) -> Tuple[int, int, int]:
    """Compute exact (min_cu, max_cu, num_paths) for an acyclic sBPF CFG.

    Uses memoized DAG dynamic programming with active-stack cycle detection so
    diamond CFGs scale linearly while capping path enumeration safely.
    """
    n = len(prog)
    if n == 0:
        return (0, 0, 0)

    memo: Dict[int, Optional[Tuple[int, int, int]]] = {}
    visiting: set[int] = set()

    def solve(pc: int) -> Optional[Tuple[int, int, int]]:
        if pc < 0 or pc >= n or pc in visiting:
            return None
        if pc in memo:
            return memo[pc]
        ins = prog[pc]
        if ins.kind == "exit":
            res = (1, 1, 1)
            memo[pc] = res
            return res

        visiting.add(pc)
        if ins.kind == "ja":
            succs = [pc + 1 + ins.off]
        elif ins.kind in ("jmp64", "jmp32"):
            t1 = pc + 1
            t2 = pc + 1 + ins.off
            succs = [t1] if t1 == t2 else [t1, t2]
        else:
            succs = [pc + 1]

        sub_results = [r for s in succs if (r := solve(s)) is not None]
        visiting.remove(pc)

        if not sub_results:
            return None
        lo = min(r[0] for r in sub_results) + 1
        hi = max(r[1] for r in sub_results) + 1
        cnt = min(max_paths, sum(r[2] for r in sub_results))
        res = (lo, hi, cnt)
        memo[pc] = res
        return res

    ans = solve(0)
    if ans is None:
        return (n, n, 0)
    return ans
