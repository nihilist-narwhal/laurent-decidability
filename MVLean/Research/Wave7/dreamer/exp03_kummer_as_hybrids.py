#!/usr/bin/env python3
r"""Exp 03: Kummer-Artin-Schreier Hybrids & Asymmetric t-Broken Heisenberg Valuation Traps
in F_p((t)) tested against H vs S1-S4.

Part A: Kummer-AS hybrids:
  (1) x^p - x = w^ell + t and x^p - x = w^{-1} + t*w (image structure mod wp);
  (2) Moving-depth reciprocal-t hybrid: y*w^{-1} + t*y*w in wp(K) across v(w) in [-(d-1)..d];
  (3) Kummer-coupled AS: w^ell = 1 + u*y AND y*w + t*w^{-1} in wp(K).

Part B: Asymmetric & higher-r t-broken Heisenberg pairs (directly probing v4 Q3!):
  Recall Wave 6 Pod 3 proved H_p(w*y, y, t*y) /\ H_p(w^{-1}*y, y, t*y) traps -(d+1) <= v(w) <= d+1
  yet has 0 solutions uniformly. We test:
    - Pair(r1, r2): H_p(w*y, y, t^{r1}*y) /\ H_p(w^{-1}*y, y, t^{r2}*y)
      for (r1, r2) in {(1,1), (1,2), (1,3), (2,2), (2,3), (1,p), (p,p), (1, inf [i.e. 0])}!
    - Plus Kummer-constrained Heisenberg: w in (K^*)^ell /\ H_p(w*y, y, t*y) /\ H_p(w^{-1}*y, y, 0).
"""

from __future__ import annotations
from typing import Dict, List, Optional, Tuple
from laurent_lib import (
    Laurent,
    as_pole_class,
    benchmarks,
    is_coprime_power,
    is_in_wp,
    solve_wp,
)


def check_heis(a: Laurent, b: Laurent, c: Laurent) -> bool:
    """Exact test of H_p(a, b, c) <=> exists z1, z2 in K: wp(z1)=a and wp(z2)=z1*b + c.
    Notice: z1 is unique up to z1 -> z1 + k (k in F_p), so H_p(a, b, c) holds iff
    a in wp(K) AND exists k in F_p such that (z1_0 + k)*b + c in wp(K)!
    """
    p = a.p
    z1 = solve_wp(a)
    if z1 is None:
        return False
    base = z1 * b + c
    for k in range(p):
        cand = base if k == 0 else base + b.scale(k)
        if is_in_wp(cand):
            return True
    return False


def part_a_kummer_as_hybrids() -> None:
    print("\n================ PART A: KUMMER-AS & RECIPROCAL-t HYBRIDS ================")

    # A1: Pure Kummer-AS image [w^ell + t]_wp and [w^{-1} + t*w]_wp
    for p, ell, M in [(2, 3, 2), (3, 2, 2), (5, 2, 1)]:
        exps = list(range(-M, 1))
        total = p ** len(exps)
        im_kum = set()
        im_rec = set()
        prec = 10
        for mask in range(1, total):
            tmp = mask
            coeffs = {}
            for ex in exps:
                c = tmp % p
                tmp //= p
                if c:
                    coeffs[ex] = c
            w = Laurent(p, coeffs, prec + ell * M + 4)
            v1 = w.pow_int(ell) + Laurent.monom(p, 1, 1, prec)
            im_kum.add(tuple(sorted(as_pole_class(v1).items())))
            v2 = w.inv() + w.shift(1)
            im_rec.add(tuple(sorted(as_pole_class(v2).items())))
        print(
            f"  p={p}, ell={ell}, dom=t^({-M})O\\{{0}} (|dom|={total-1}): "
            f"|[w^{ell}+t]_wp|={len(im_kum)}, |[w^(-1)+t*w]_wp|={len(im_rec)}"
        )

    # A2: Moving-depth reciprocal-t hybrid: y*w^{-1} + t*y*w in wp(K)
    print("\n--- A2: Moving-Depth Reciprocal-t Hybrid: y*w^{-1} + t*y*w in wp(K) ---")
    for p, k in [(2, 2), (2, 3), (3, 1), (3, 2)]:
        d = p ** k
        prec = max(4 * d + 20, 60)
        bms = benchmarks(p, k, prec)
        # Scan w = t^e * (c0 + c1*t + c2*t^2) across e in [-(d-1) .. d]
        L = 3 if p == 2 else 2
        total_u = (p - 1) * (p ** (L - 1))
        print(f"  p={p}, k={k} (d={d}), L={L} ({total_u} unit prefixes per v(w)=e):")
        h_map: Dict[int, int] = {}
        for name, y in bms.items():
            sol_by_e: Dict[int, int] = {}
            for e in range(-(d - 1), d + 1):
                cnt = 0
                for idx in range(total_u):
                    tmp = idx
                    c0 = (tmp % (p - 1)) + 1
                    tmp //= (p - 1)
                    coeffs = {e: c0}
                    for j in range(1, L):
                        cj = tmp % p
                        tmp //= p
                        if cj:
                            coeffs[e + j] = cj
                    w = Laurent(p, coeffs, prec)
                    expr = y * w.inv() + (y * w).shift(1)
                    if is_in_wp(expr):
                        cnt += 1
                if cnt:
                    sol_by_e[e] = cnt
            if name == "H":
                h_map = sol_by_e
            tag = "MATCHES H" if sol_by_e == h_map else "DIFFERS from H!"
            print(f"    {name:10s}: {sol_by_e} | {tag}")

    # A3: Kummer-AS hybrid kernel: w in (K^*)^ell AND y*w^{-1} + t*y*w in wp(K)
    print("\n--- A3: Kummer-Constrained Reciprocal Hybrid: w in (K^*)^ell /\\ y*w^{-1} + t*y*w in wp(K) ---")
    for p, ell, k in [(2, 3, 2), (2, 3, 3), (3, 2, 2)]:
        d = p ** k
        prec = max(4 * d + 20, 60)
        bms = benchmarks(p, k, prec)
        L = 4 if p == 2 else 2
        total_u = (p - 1) * (p ** (L - 1))
        print(f"  p={p}, ell={ell}, k={k} (d={d}):")
        h_map = {}
        for name, y in bms.items():
            sol_by_e: Dict[int, int] = {}
            for e in range(-(d - 1), d + 1):
                if e % ell != 0:
                    continue
                cnt = 0
                for idx in range(total_u):
                    tmp = idx
                    c0 = (tmp % (p - 1)) + 1
                    tmp //= (p - 1)
                    coeffs = {e: c0}
                    for j in range(1, L):
                        cj = tmp % p
                        tmp //= p
                        if cj:
                            coeffs[e + j] = cj
                    w = Laurent(p, coeffs, prec)
                    if not is_coprime_power(w, ell):
                        continue
                    expr = y * w.inv() + (y * w).shift(1)
                    if is_in_wp(expr):
                        cnt += 1
                if cnt:
                    sol_by_e[e] = cnt
            if name == "H":
                h_map = sol_by_e
            tag = "MATCHES H" if sol_by_e == h_map else "DIFFERS from H!"
            print(f"    {name:10s}: {sol_by_e} | {tag}")


def part_b_asymmetric_t_heisenberg() -> None:
    print("\n================ PART B: ASYMMETRIC t-BROKEN HEISENBERG PAIRS (v4 Q3) ================")
    # Test H_p(w*y, y, c1) /\ H_p(w^{-1}*y, y, c2) where c1 = t^{r1}*y, c2 = t^{r2}*y (or 0 if r is None)
    # First check p=2, k=2 (d=4) with exact precision: need unit length >= 2*d + 2!
    # Wait: let's check WHY (r1=1, r2=1) had 0 solutions AND whether asymmetric (r1, r2) gives NONZERO solutions!
    p = 2
    k = 2
    d = 4
    prec = 40
    bms = benchmarks(p, k, prec)
    # Exhaustive check over e in [-(d+1)..d+1] and unit prefixes of length L = 2*d = 8 (2^7 = 128 per e -> fast!)
    # Wait: by linearity/Hensel, let's check exact required precision:
    # For w = t^e * u, w*y has pole depth d - e, so z1 has pole depth (d-e)/2, z1*y has pole depth d + (d-e)/2.
    # For w^{-1}*y: pole depth d + e, z1' has pole depth (d+e)/2, z1'*y has pole depth d + (d+e)/2.
    # To affect poles of z1*y (up to -1), u terms up to degree <= 2*d matter (for e=0: d + d/2 = 6; for e=±5: up to 8-9).
    # Wait: even better! Instead of blindly brute-forcing all 2^10 masks, we can ALSO test if a GIVEN e has ANY solution
    # by exact linear algebra on the first step:
    # H_p(w*y, y, t^r*y) <=> w*y in wp(K) AND (z1 + k)*y + t^r*y in wp(K)!
    # Recall Wave 6 Theorem 4.3(4): H_p(u*y, y, f*y) <=> H_p((u + y^{-1}*wp(f))*y, y, 0)!
    # OH!! USE THAT EXACT ALGEBRAIC IDENTITY!!
    # Let f1 = t^{r1}, f2 = t^{r2} (or 0 if None).
    # Then:
    #   H_p(w*y, y, t^{r1}*y) <=> H_p((w + y^{-1}*wp(t^{r1}))*y, y, 0)
    #   H_p(w^{-1}*y, y, t^{r2}*y) <=> H_p((w^{-1} + y^{-1}*wp(t^{r2}))*y, y, 0)!
    # Notice: for r >= 1, wp(t^r) = t^{pr} - t^r has valuation r, so y^{-1}*wp(t^r) has valuation d + r!
    # Let's check exact solutions across (r1, r2) with L = 8 (128 unit masks) and L = 10 (512 masks) for promising pairs!

    pair_configs: List[Tuple[Optional[int], Optional[int]]] = [
        (1, 1),
        (1, 2),
        (1, 3),
        (2, 2),
        (2, 3),
        (2, 4),
        (1, None),
        (2, None),
        (3, None),
    ]
    print(f"p={p}, k={k} (d={d}): scanning e in [-{d+1}..{d+1}], L=9 (256 unit prefixes per e):")
    L = 9
    total_u = 2 ** (L - 1)
    for r1, r2 in pair_configs:
        row_out = []
        any_diff = False
        h_sols: Dict[int, int] = {}
        for name, y in bms.items():
            c1 = Laurent.zero(p, prec) if r1 is None else y.shift(r1)
            c2 = Laurent.zero(p, prec) if r2 is None else y.shift(r2)
            sol_by_e: Dict[int, int] = {}
            for e in range(-(d + 1), d + 2):
                cnt = 0
                for idx in range(total_u):
                    coeffs = {e: 1}
                    for j in range(1, L):
                        if (idx >> (j - 1)) & 1:
                            coeffs[e + j] = 1
                    w = Laurent(p, coeffs, prec)
                    if check_heis(w * y, y, c1) and check_heis(w.inv() * y, y, c2):
                        cnt += 1
                if cnt:
                    sol_by_e[e] = cnt
            if name == "H":
                h_sols = sol_by_e
            elif sol_by_e != h_sols:
                any_diff = True
            row_out.append(f"{name}:{sum(sol_by_e.values())}{list(sol_by_e.keys())[:4]}")
        flag = " *** DIFF! ***" if any_diff else ""
        print(f"  (r1={str(r1):4s}, r2={str(r2):4s}): " + " | ".join(row_out) + flag)

    # Also test p=3, k=1 (d=3) and k=2 (d=9) for asymmetric pairs!
    print("\n--- p=3, k=1 (d=3): scanning e in [-4..4], L=5 (162 unit prefixes per e) ---")
    p3 = 3
    d3 = 3
    prec3 = 35
    bms3 = benchmarks(p3, 1, prec3)
    L3 = 5
    total_u3 = 2 * (3 ** (L3 - 1))
    for r1, r2 in [(1, 1), (1, 2), (2, 2), (1, 3), (3, 3), (1, None), (2, None)]:
        row_out = []
        any_diff = False
        h_sols = {}
        for name, y in bms3.items():
            c1 = Laurent.zero(p3, prec3) if r1 is None else y.shift(r1)
            c2 = Laurent.zero(p3, prec3) if r2 is None else y.shift(r2)
            sol_by_e = {}
            for e in range(-(d3 + 1), d3 + 2):
                cnt = 0
                for idx in range(total_u3):
                    tmp = idx
                    c0 = (tmp % 2) + 1
                    tmp //= 2
                    coeffs = {e: c0}
                    for j in range(1, L3):
                        cj = tmp % 3
                        tmp //= 3
                        if cj:
                            coeffs[e + j] = cj
                    w = Laurent(p3, coeffs, prec3)
                    if check_heis(w * y, y, c1) and check_heis(w.inv() * y, y, c2):
                        cnt += 1
                if cnt:
                    sol_by_e[e] = cnt
            if name == "H":
                h_sols = sol_by_e
            elif sol_by_e != h_sols:
                any_diff = True
            row_out.append(f"{name}:{sum(sol_by_e.values())}{list(sol_by_e.keys())[:4]}")
        flag = " *** DIFF! ***" if any_diff else ""
        print(f"  (r1={str(r1):4s}, r2={str(r2):4s}): " + " | ".join(row_out) + flag)


def main() -> None:
    print("Exp 03: Kummer-Artin-Schreier Hybrids & Asymmetric t-Broken Heisenberg Pairs")
    part_a_kummer_as_hybrids()
    part_b_asymmetric_t_heisenberg()


if __name__ == "__main__":
    main()
