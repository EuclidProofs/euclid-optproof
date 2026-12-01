#!/usr/bin/env python3
"""Download deployed Solana program binaries (ELF .so) from mainnet into scan/bin/.

Usage:  python3 scan/dump_programs.py [RPC_URL]
Only the Python standard library is needed. Handles both the upgradeable
loader (program -> programdata account, 45-byte header) and legacy loaders.
"""
import base64, hashlib, json, sys, time, urllib.request
from pathlib import Path

RPC = sys.argv[1] if len(sys.argv) > 1 else "https://api.mainnet-beta.solana.com"
OUT = Path(__file__).resolve().parent / "bin"
PROGRAMS = {
    "jupiter_v6":         "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4",
    "raydium_amm_v4":     "675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8",
    "raydium_clmm":       "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK",
    "raydium_cpmm":       "CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C",
    "orca_whirlpool":     "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc",
    "meteora_dlmm":       "LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo",
    "pump_fun":           "6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P",
    "pump_amm":           "pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA",
    "phoenix":            "PhoeNiXZ8ByJGLkxNfZRnkUfjvmuYqLR89jjFHGqdXY",
    "openbook_v2":        "opnb2LAfJYbRMAHHvqjCwQxanZn7ReEHp1k81EohpZb",
    "drift_v2":           "dRiftyHA39MWEi3m9aunc5MzRF1JYuBsbn6VPcn33UH",
    "kamino_lend":        "KLend2g3cP87fffoy8q1mQqGKjrxjC8boSyAYavgmjD",
    "marginfi_v2":        "MFv2hWf31Z9kbCa1snEPYctwafyhdvnV7FZnsebVacA",
    "marinade":           "MarBmsSgKXdrN1egZf5sqe1TMai9K1rChYNDJgjq7aD",
    "token_2022":         "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
    "token_metadata":     "metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s",
    "squads_v4":          "SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf",
    "spl_token":          "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
    "assoc_token":        "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL",
    "spl_memo":           "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr",
}
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

def b58encode(b: bytes) -> str:
    n = int.from_bytes(b, "big"); s = ""
    while n: n, r = divmod(n, 58); s = B58[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s

def rpc(method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    for attempt in range(4):
        try:
            req = urllib.request.Request(RPC, body, {"Content-Type": "application/json", "User-Agent": "euclid-scan"})
            with urllib.request.urlopen(req, timeout=120) as r:
                out = json.load(r)
            if "error" in out: raise RuntimeError(out["error"])
            return out["result"]
        except Exception as e:
            if attempt == 3: raise
            time.sleep(2 * (attempt + 1))

def account(addr):
    v = rpc("getAccountInfo", [addr, {"encoding": "base64"}])["value"]
    if v is None: raise RuntimeError("account not found")
    return v["owner"], base64.b64decode(v["data"][0])

OUT.mkdir(parents=True, exist_ok=True)
manifest = {}
for name, pid in PROGRAMS.items():
    try:
        owner, data = account(pid)
        if owner == "BPFLoaderUpgradeab1e11111111111111111111111":
            pd_addr = b58encode(data[4:36])
            _, pd = account(pd_addr)
            elf, slot = pd[45:], int.from_bytes(pd[4:12], "little")
        else:
            elf, slot, pd_addr = data, None, None
        if elf[:4] == b"\x7fELF":  # trim loader padding: ELF ends with its section header table
            import struct
            shoff, = struct.unpack_from("<Q", elf, 0x28)
            shentsize, shnum = struct.unpack_from("<HH", elf, 0x3A)
            end = shoff + shentsize * shnum
            if 0 < end <= len(elf): elf = elf[:end]
        if elf[:4] != b"\x7fELF": raise RuntimeError(f"not an ELF (owner {owner})")
        (OUT / f"{name}.so").write_bytes(elf)
        manifest[name] = {"program_id": pid, "loader": owner, "programdata": pd_addr,
                          "last_deploy_slot": slot, "bytes": len(elf), "sha256": hashlib.sha256(elf).hexdigest()}
        print(f"ok    {name:18} {len(elf):>9,} bytes")
    except Exception as e:
        manifest[name] = {"program_id": pid, "error": str(e)}
        print(f"FAIL  {name:18} {e}")
    time.sleep(0.5)
(OUT / "manifest.json").write_text(json.dumps({"rpc": RPC, "fetched_unix": int(time.time()), "programs": manifest}, indent=2))
print(f"\nwrote {OUT}/manifest.json")
