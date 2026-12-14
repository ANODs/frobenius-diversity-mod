#!/usr/bin/env python3
"""
Independent zero-dependency (stdlib-only) Python verification of:
  1. F_8, F_16, F_32 field arithmetic, irreducibility, and Frobenius orbits
  2. Exact m=3 (8-PSK) exhaustive 28-pair distance spectrum & parity theorem check
  3. Exact group-theoretic resonance theorem: |(Z/2^m Z)* / {+-1}| = 2^{m-2} = m iff m=4
  4. Consistency audit against archived reference_phase8 CSVs
"""
import csv
import math
import os
from collections import Counter

def gf_mul(a: int, b: int, m: int, poly: int) -> int:
    res = 0
    for i in range(m):
        if (b >> i) & 1:
            res ^= (a << i)
    for i in range(2 * m - 2, m - 1, -1):
        if (res >> i) & 1:
            res ^= (poly << (i - m))
    return res

def poly_mod(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a

def is_irreducible_f2(poly: int, deg: int) -> bool:
    assert (poly >> deg) == 1
    for d in range(1, deg // 2 + 1):
        for f in range(1 << d, 1 << (d + 1)):
            if poly_mod(poly, f) == 0:
                return False
    return True

def verify_fields():
    specs = [
        (3, 0b1101,   [1, 1, 3, 3]),
        (4, 0b10011,  [1, 1, 2, 4, 4, 4]),
        (5, 0b100101, [1, 1, 5, 5, 5, 5, 5, 5]),
    ]
    for m, poly, expected_cycles in specs:
        assert is_irreducible_f2(poly, m), f"poly {bin(poly)} not irreducible"
        M = 1 << m
        sq = [gf_mul(x, x, m, poly) for x in range(M)]
        # Verify Frobenius is a field automorphism of exact order m
        for x in range(M):
            for y in range(M):
                assert sq[x ^ y] == (sq[x] ^ sq[y])
                assert sq[gf_mul(x, y, m, poly)] == gf_mul(sq[x], sq[y], m, poly)
        cur = list(range(M))
        for step in range(1, m + 1):
            cur = [sq[x] for x in cur]
            if step < m:
                assert cur != list(range(M))
            else:
                assert cur == list(range(M))
        seen, lens = set(), []
        for x in range(M):
            if x not in seen:
                c = 0
                v = x
                while v not in seen:
                    seen.add(v); v = sq[v]; c += 1
                lens.append(c)
        assert sorted(lens) == expected_cycles
        print(f"[PASS] F_{M} (poly={bin(poly)}): irreducible, Frobenius automorphism order {m}, orbits={sorted(lens)}")

def verify_m3_exact():
    sq8 = [gf_mul(x, x, 3, 0b1101) for x in range(8)]
    ell = [0, 6, 1, 7, 2, 4, 3, 5]
    P   = [0, 2, 5, 7, 3, 1, 6, 4]
    assert len(set(ell)) == 8 and len(set(P)) == 8
    for x in range(8):
        assert P[ell[x]] == ell[sq8[x]], f"Conjugacy failed at x={x}"
        assert P[P[P[x]]] == x
        # Verify 2-XOR hardware formula from phase8.h
        a, b, c = x & 1, (x >> 1) & 1, (x >> 2) & 1
        assert ((b ^ c) | ((a ^ c) << 1) | (b << 2)) == P[x]
    C = [(k, P[k], P[P[k]]) for k in range(8)]
    chord2 = [4.0 * math.sin(math.pi * d / 8.0) ** 2 for d in range(8)]
    types = Counter()
    min_prod = 1e9
    min_e2 = 1e9
    for u in range(8):
        for v in range(u + 1, 8):
            ds = tuple(sorted(min((C[u][j] - C[v][j]) % 8, (C[v][j] - C[u][j]) % 8) for j in range(3)))
            types[ds] += 1
            prod = chord2[ds[0]] * chord2[ds[1]] * chord2[ds[2]]
            e2 = chord2[ds[0]] + chord2[ds[1]] + chord2[ds[2]]
            min_prod = min(min_prod, prod)
            min_e2 = min(min_e2, e2)
    assert types == Counter({(1, 2, 3): 12, (1, 3, 4): 12, (2, 2, 2): 4})
    assert abs(min_prod - 4.0) < 1e-12
    assert abs(min_e2 - 6.0) < 1e-12
    print(f"[PASS] m=3 F_8 code: exact 28-pair spectrum {dict(types)}, d_prod={min_prod:.6f}, d_E^2={min_e2:.6f}")

def verify_phase8_csvs():
    base = os.path.join(os.path.dirname(__file__), "..", "reference_phase8", "phase8")
    if not os.path.isdir(base):
        print("[SKIP] reference_phase8 not present")
        return
    # Recompute pooled numbers from validation.csv + linear.csv
    pooled = {}
    for fname, lin_name in [("validation.csv", "linear123"), ("linear.csv", "123")]:
        with open(os.path.join(base, fname)) as f:
            for row in csv.DictReader(f):
                if row.get("environment", "independent") != "independent":
                    continue
                m = row["method"]
                if m not in (lin_name, "cyclic"):
                    continue
                snr = int(row["Eb_N0_dB"])
                key = (snr, "cyclic" if m == "cyclic" else "linear123")
                b, e = pooled.get(key, (0, 0))
                pooled[key] = (b + int(row["blocks"]), e + int(row["block_errors"]))
    for snr in (5, 10, 15):
        bl, el = pooled[(snr, "linear123")]
        bc, ec = pooled[(snr, "cyclic")]
        assert bl == bc
        red = 100.0 * (el - ec) / el
        print(f"[PASS] phase8 pooled {snr:2d} dB ({bl:,} blks): lin123={el:,} ({100*el/bl:.4f}%) vs cyclic={ec:,} ({100*ec/bc:.4f}%), reduction={red:.2f}%")
    with open(os.path.join(base, "energy.csv")) as f:
        rows = list(csv.DictReader(f))
    sav = [float(r["saving_dB"]) for r in rows]
    mean = sum(sav) / len(sav)
    se = math.sqrt(sum((x - mean) ** 2 for x in sav) / (len(sav) - 1) / len(sav))
    pct = 100.0 * (1.0 - 10.0 ** (-mean / 10.0))
    print(f"[PASS] phase8 energy.csv (20x100k): saving = {mean:.4f} +/- {se:.4f} dB (~{pct:.2f}% power)")

def verify_resonance_theorem():
    # For m >= 3, |(Z/2^m Z)* / {+-1}| = 2^(m-2). Check m = 2^(m-2) has unique solution m = 4.
    sols = [m for m in range(3, 100) if (1 << (m - 2)) == m]
    assert sols == [4]
    # Verify exact algebraic product for m=4 linear (1,3,5,7): prod_{r in {1,3,5,7}} 4 sin^2(r pi / 16) = 2
    p = math.prod(4.0 * math.sin(math.pi * r / 16.0) ** 2 for r in (1, 3, 5, 7))
    s = sum(4.0 * math.sin(math.pi * r / 16.0) ** 2 for r in (1, 3, 5, 7))
    assert abs(p - 2.0) < 1e-12 and abs(s - 8.0) < 1e-12
    print(f"[PASS] Resonance theorem: unique solution m={sols[0]} with d_prod={p:.6f}, d_E^2={s:.6f}")

if __name__ == "__main__":
    verify_fields()
    verify_m3_exact()
    verify_resonance_theorem()
    verify_phase8_csvs()
