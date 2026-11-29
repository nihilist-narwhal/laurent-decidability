#!/usr/bin/env python3
"""Exp 12 (Wild Hypothesis #2): Multi-Power Artin-Schreier Intersections
  W_r(z, D) = { y in t^{-D} O_K / O_K : y, z*y, z^2*y, ..., z^r*y in wp(K) + O_K }
  (and odd-power version W_r^odd(z, D) = { y : y, z*y, z^3*y, ..., z^{2r-1}*y in wp(K) + O_K })
probing Algebraic z in F_p(t)^h vs Transcendental z in F_p((t)) at unbounded pole depth D -> oo!

Recall Wave 6 Probe 4B proved W_1(z, D) = R_1 cap R_z collapses identically to
dim = max(0, floor((D-2)/4)) across ALL square units z = w^2 (algebraic AND transcendental!).
Does W_2(z, D), W_3(z, D), or W_r^odd(z, D) BREAK that collapse and separate algebraic
z (finite degree over F_p(t)) from transcendental z?!
"""

from __future__ import annotations
from typing import Dict, List
from laurent_lib import Laurent, as_pole_class, rank_mod


def pole_only_class(f: Laurent) -> Dict[int, int]:
    """Pole-only AS class of f mod (wp(K) + O_K): ignore k >= 0!"""
    p = f.p
    out: Dict[int, int] = {}
    for k, c in f.coeffs.items():
        if k >= 0:
            continue
        m = -k
        while m % p == 0:
            m //= p
        out[-m] = (out.get(-m, 0) + c) % p
    return {k: v for k, v in out.items() if v != 0}


def build_unit_suite_p2(prec: int = 80) -> Dict[str, Laurent]:
    """Square units z = w^2 in 1 + t^2 F_2[[t^2]] (so W_1(z, D) is nontrivial!),
    plus non-square units, spanning rational, deg-2 AS, deg-3, deg-4, and 3 transcendentals."""
    p = 2
    t_ser = Laurent.monom(2, 1, 1, prec)
    one = Laurent.const(2, 1, prec)

    def sq(w: Laurent) -> Laurent:
        return (w * w).truncate(prec)

    out: Dict[str, Laurent] = {}
    # 1. Rational poly: w = 1 + t => z = 1 + t^2 (deg 1 over F_2(t)!)
    out["rat_(1+t)^2"] = sq(Laurent(2, {0: 1, 1: 1}, prec))
    # 2. Rational frac: w = 1/(1 + t + t^3) => z = 1/(1 + t^2 + t^6)
    w_rat = Laurent(2, {0: 1, 1: 1, 3: 1}, prec).inv().truncate(prec)
    out["rat_1/(1+t+t^3)^2"] = sq(w_rat)
    # 3. Algebraic deg 2 (Artin-Schreier): w = 1 + sum_{k >= 0} t^{2^k} solves w^2 + w = t => z = w^2 solves z^2 + z = t^2!
    w_as = Laurent(2, {0: 1, **{2 ** k: 1 for k in range(10) if 2 ** k < prec}}, prec)
    assert ((w_as * w_as + w_as) - t_ser).truncate(prec - 2).is_zero()
    out["alg_deg2_AS^2"] = sq(w_as)
    # 4. Algebraic deg 3: w^3 + t*w + 1 = 0 => z = w^2 solves z^3 + t^2*z + 1 = 0!
    w_c = one
    for _ in range(9):
        fw = (w_c * w_c * w_c + t_ser * w_c + one).truncate(prec)
        dfw = (w_c * w_c + t_ser).truncate(prec)
        w_c = (w_c - fw * dfw.inv()).truncate(prec)
    assert (w_c.pow_int(3) + t_ser * w_c + one).truncate(prec - 2).is_zero()
    out["alg_deg3_cub^2"] = sq(w_c)
    # 5. Algebraic deg 4 (Moore-4): w = 1 + sum t^{4^k} solves w^4 + w = t!
    w_q4 = Laurent(2, {0: 1, **{4 ** k: 1 for k in range(6) if 4 ** k < prec}}, prec)
    out["alg_deg4_M4^2"] = sq(w_q4)
    # 6. Transcendental: w = 1 + sum_{n >= 1} t^{n^2}
    w_sq = Laurent(2, {0: 1, **{n * n: 1 for n in range(1, 20) if n * n < prec}}, prec)
    out["trans_t^(n^2)^2"] = sq(w_sq)
    # 7. Transcendental: w = 1 + sum_{n >= 1} t^{n!}
    fac_co = {0: 1}
    f = 1
    for n in range(1, 10):
        f *= n
        if f < prec:
            fac_co[f] = 1
    out["trans_t^(n!)^2"] = sq(Laurent(2, fac_co, prec))
    # 8. Transcendental: w = 1 + t + sum_{q prime} t^q (ensure v(w-1)=1 so matches!)
    def is_prime(n: int) -> bool:
        return n >= 2 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))

    pr_co = {0: 1, 1: 1, **{n: 1 for n in range(2, prec) if is_prime(n)}}
    out["trans_t^(prime)^2"] = sq(Laurent(2, pr_co, prec))
    return out


def compute_dim_Wr(p: int, z: Laurent, powers: List[int], D: int) -> int:
    """Compute exact dim_{F_p} { y in t^{-D} O / O : forall e in powers, z^e * y in wp(K) + O_K }."""
    z_pows = [z.pow_int(e).truncate(D + 2) for e in powers]
    # Basis of t^{-D} O / O: t^{-1}, t^{-2}, ..., t^{-D}
    rows: List[List[int]] = []
    for zp in z_pows:
        imgs = [pole_only_class(zp * Laurent.monom(p, -k, 1, D + 2)) for k in range(1, D + 1)]
        keys = sorted({kk for dd in imgs for kk in dd})
        for kk in keys:
            row = [dd.get(kk, 0) for dd in imgs]
            if any(row):
                rows.append(row)
    rk = rank_mod(rows, D, p) if rows else 0
    return D - rk


def run_p2_experiments() -> None:
    print("\n================ PART A: CHAR-2 MULTI-POWER AS INTERSECTIONS W_r(z, D) ================")
    suite = build_unit_suite_p2(prec=80)
    Ds = [4, 8, 12, 16, 20, 24, 28, 32]

    for label, powers in [
        ("W_1: [0, 1] (Wave 6 baseline: max(0, floor((D-2)/4)))", [0, 1]),
        ("W_2: [0, 1, 2]", [0, 1, 2]),
        ("W_3: [0, 1, 2, 3]", [0, 1, 2, 3]),
        ("W_2^odd: [0, 1, 3]", [0, 1, 3]),
        ("W_3^odd: [0, 1, 3, 5]", [0, 1, 3, 5]),
        ("W_4: [0, 1, 2, 3, 4]", [0, 1, 2, 3, 4]),
    ]:
        print(f"\n--- {label} ---")
        header = f"  {'z candidate':20s} | " + " ".join(f"D={D:2d}" for D in Ds)
        print(header)
        print("  " + "-" * (len(header) - 2))
        for name, z in suite.items():
            dims = [compute_dim_Wr(2, z, powers, D) for D in Ds]
            print(f"  {name:20s} | " + " ".join(f"{dm:4d}" for dm in dims))


def run_p3_experiments() -> None:
    print("\n================ PART B: CHAR-3 MULTI-POWER AS INTERSECTIONS (z = w^3) ================")
    prec = 60
    p = 3
    t_ser = Laurent.monom(3, 1, 1, prec)
    one = Laurent.const(3, 1, prec)

    def cube(w: Laurent) -> Laurent:
        return w.frob(1).truncate(prec)

    # Suite of cube units z = w^3 in F_3((t))
    suite3: Dict[str, Laurent] = {}
    suite3["rat_(1+t)^3"] = cube(Laurent(3, {0: 1, 1: 1}, prec))
    suite3["rat_1/(1+t+t^2)^3"] = cube(Laurent(3, {0: 1, 1: 1, 2: 1}, prec).inv().truncate(prec))
    # Algebraic deg 2 (quadratic): w^2 = 1 + t => Hensel root in 1 + t F_3[[t]]!
    w_q2 = one
    for _ in range(8):
        fw = (w_q2 * w_q2 - (one + t_ser)).truncate(prec)
        dfw = w_q2.scale(2)
        w_q2 = (w_q2 - fw * dfw.inv()).truncate(prec)
    assert (w_q2 * w_q2 - one - t_ser).truncate(prec - 2).is_zero()
    suite3["alg_deg2_sqrt^3"] = cube(w_q2)
    # Algebraic deg 3 (Artin-Schreier): w^3 - w = t => w = 1 - sum_{k >= 0} t^{3^k}
    w_as3 = Laurent(3, {0: 1, **{3 ** k: 2 for k in range(6) if 3 ** k < prec}}, prec)
    assert (w_as3.wp() - t_ser).truncate(prec - 2).is_zero()
    suite3["alg_deg3_AS^3"] = cube(w_as3)
    # Transcendental: w = 1 + sum t^{n^2}
    suite3["trans_t^(n^2)^3"] = cube(Laurent(3, {0: 1, **{n * n: 1 for n in range(1, 15) if n * n < prec}}, prec))
    # Transcendental: w = 1 + sum t^{n!}
    fac3 = {0: 1}
    f = 1
    for n in range(1, 8):
        f *= n
        if f < prec:
            fac3[f] = 1
    suite3["trans_t^(n!)^3"] = cube(Laurent(3, fac3, prec))

    Ds3 = [6, 9, 12, 15, 18, 21, 24, 27]
    for label, powers in [
        ("Char-3 W_1: [0, 1]", [0, 1]),
        ("Char-3 W_2: [0, 1, 2]", [0, 1, 2]),
        ("Char-3 W_3: [0, 1, 2, 3]", [0, 1, 2, 3]),
    ]:
        print(f"\n--- {label} ---")
        header = f"  {'z candidate':20s} | " + " ".join(f"D={D:2d}" for D in Ds3)
        print(header)
        print("  " + "-" * (len(header) - 2))
        for name, z in suite3.items():
            dims = [compute_dim_Wr(3, z, powers, D) for D in Ds3]
            print(f"  {name:20s} | " + " ".join(f"{dm:4d}" for dm in dims))


def main() -> None:
    print("Exp 12: Multi-Power Artin-Schreier Intersections W_r(z, D) — Algebraic vs Transcendental")
    run_p2_experiments()
    run_p3_experiments()


if __name__ == "__main__":
    main()
