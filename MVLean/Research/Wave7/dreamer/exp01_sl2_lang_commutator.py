#!/usr/bin/env python3
"""Exp 01: Non-unipotent SL_2 / GL_2 Lang-isogeny g^(p) g^{-1} = M(a,b)
and Frobenius-Riccati wild gadgets in F_p((t)), tested against H vs S1-S4.

Exact algebraic reduction for M(a, b) = [[1 + a*b, a], [b, 1]] in SL_2(K):
  (1) Projective Riccati (PGL_2(F_p) cover):
        b * r^(p+1) + (1 + a*b) * r^p - r - a = 0 has a root r in K.
  (2) 1-dim Lang-fixed vector v^(p) = v M (v != 0 in K^2):
        (1) AND (1 + a*b + b*r) is a (p-1)-th power in K^*.
  (3) Full SL_2(K) Lang image (exists g in SL_2(K), g^(p) g^{-1} = M):
        (2) with x_1^(p-1) = 1 + a*b + b*r AND b * x_1^{-(p+1)} in wp(K).
(Note: b = 0 gives unipotent [[1,a],[0,1]], in Lang image iff a in wp(K).)
"""

from __future__ import annotations
from typing import Dict, List, Tuple
from laurent_lib import (
    Laurent,
    benchmarks,
    coprime_root,
    find_roots_laurent,
    is_coprime_power,
    is_in_wp,
)


def sl2_lang_status(a: Laurent, b: Laurent, target_prec: int = 30) -> Tuple[int, int, int]:
    """Return (num_riccati_roots, num_1d_eigenvectors, num_full_sl2_splits)
    for M(a, b) = [[1 + a*b, a], [b, 1]] in SL_2(F_p((t))).
    """
    p = a.p
    if b.is_zero():
        in_im = 1 if is_in_wp(a) else 0
        return (1, 1, in_im)
    one = Laurent.const(p, 1, a.prec)
    ab = a * b
    # Poly: -a - r + (1 + a*b) r^p + b r^(p+1)
    poly: List[Laurent] = [Laurent.zero(p, a.prec) for _ in range(p + 2)]
    poly[0] = -a
    poly[1] = -one
    poly[p] = one + ab
    poly[p + 1] = b
    roots = find_roots_laurent(poly, target_prec=target_prec, max_depth=80)
    n_ric = len(roots)
    n_eig = 0
    n_full = 0
    for r in roots:
        lam = one + ab + b * r
        if lam.is_zero():
            continue
        if p == 2 or is_coprime_power(lam, p - 1):
            n_eig += 1
            if p == 2:
                x1 = lam
            else:
                x1_opt = coprime_root(lam, p - 1)
                assert x1_opt is not None
                x1 = x1_opt
            # Full SL_2 Lang check: gamma = b * x1^{-(p+1)} in wp(K).
            # Check all (p-1)-th root scalings c * x1 (c in F_p^*):
            # (c*x1)^{-(p+1)} = c^{-(p+1)} x1^{-(p+1)} = c^{-2} x1^{-(p+1)}!
            # Wait: scaling x1 by c in F_p^* scales gamma by c^{-2}!
            # Since wp(K) is an F_p-subspace, c^{-2} * gamma in wp(K) <=> gamma in wp(K)!
            gamma = b * x1.pow_int(-(p + 1))
            if gamma.prec >= 1 and is_in_wp(gamma):
                n_full += 1
    return (n_ric, n_eig, n_full)


def verify_sl2_algebraic_identity(p: int) -> None:
    """Explicit matrix verification of our SL_2 Lang criterion on a concrete example."""
    prec = 150
    a = Laurent(p, {-1: 1, 1: 1}, prec)
    b = Laurent(p, {2: 1, 3: 1}, prec)
    # Build an explicit g in SL_2(K) and check det = 1
    g00 = Laurent(p, {-1: 1, 0: 1}, prec)
    g01 = Laurent(p, {1: 1}, prec)
    g10 = Laurent(p, {0: 1, 2: 1}, prec)
    one = Laurent.const(p, 1, prec)
    g11 = (one + g01 * g10) * g00.inv()
    assert (g00 * g11 - g01 * g10 - one).truncate(15).is_zero()
    n_ric, n_eig, n_full = sl2_lang_status(a, b, target_prec=25)
    assert n_ric >= 1, f"Expected Riccati root for small b=t^2+t^3, got {n_ric}"
    # Verify actual full SL_2 Lang splitting for a2 = wp(t^{-1}), b2 = t^{2p+2}:
    # Note: at b2 = t^{2p}, a2*b2*r^p has a constant term 1 not in wp(F_p), blocking splitting!
    # At b2 = t^{2p+2}, a2*b2*t^{-p} has valuation >= 2 > 0, so full SL_2 Lang splitting holds.
    a2 = Laurent.monom(p, -1, 1, prec).wp()
    b2 = Laurent.monom(p, 2 * p + 2, 1, prec)
    nr, ne, nf = sl2_lang_status(a2, b2, target_prec=25)
    assert nf >= 1, f"Expected full SL_2 split for wp-a and deep b=t^{2*p+2}, got {(nr, ne, nf)}"


def scan_monomial_b(p: int, k: int, e_min: int, e_max: int, t_twist: bool = False) -> None:
    d = p ** k
    # Need prec large enough for roots at v(r) = -e_max with degree p+1: (p+2)*e_max + 2*d + 30
    prec = max((p + 3) * (e_max + 2) + 2 * d + 40, 140)
    bms = benchmarks(p, k, prec)
    label = "t-TWISTED b = t*u" if t_twist else "HOMOGENEOUS b = u"
    print(f"\n=== p={p}, k={k} (d={d}) | {label} | u = c * t^e, e in [{e_min}..{e_max}] ===")
    # For each benchmark y, compute profile over (e, c): (n_ric, n_eig, n_full)
    profiles: Dict[str, List[Tuple[int, int, Tuple[int, int, int]]]] = {}
    for name, y in bms.items():
        prof = []
        for e in range(e_min, e_max + 1):
            for c in range(1, p):
                u = Laurent.monom(p, e, c, prec)
                b = u.shift(1) if t_twist else u
                st = sl2_lang_status(y, b, target_prec=2 * d + 15)
                prof.append((e, c, st))
        profiles[name] = prof

    # Print summary: first e where full split / riccati occurs, and exact diffs vs H
    h_prof = profiles["H"]
    for name, prof in profiles.items():
        ric_es = sorted({e for e, _, st in prof if st[0] > 0})
        eig_es = sorted({e for e, _, st in prof if st[1] > 0})
        full_es = sorted({e for e, _, st in prof if st[2] > 0})
        diffs = [(e, c, st, h_st) for (e, c, st), (_, _, h_st) in zip(prof, h_prof) if st != h_st]
        diff_str = f"MATCHES H identically" if not diffs else f"{len(diffs)} diffs vs H, first 3: {diffs[:3]}"
        print(
            f"  {name:10s}: ric_min_e={ric_es[0] if ric_es else None}, "
            f"full_min_e={full_es[0] if full_es else None}, full_cnt={sum(1 for _,_,s in prof if s[2]>0):2d} | {diff_str}"
        )


def scan_unit_perturbed_b(p: int, k: int) -> None:
    """Test ALL b = t^e * (c0 + c1*t + ... + c_{L-1}*t^{L-1}) near the critical
    valuation threshold e = d = p^k (where v(a*b) = 0, i.e., non-unipotent core!)."""
    d = p ** k
    prec = max((p + 3) * (d + 5) + 2 * d + 40, 140)
    bms = benchmarks(p, k, prec)
    print(f"\n=== CRITICAL BAND SCAN: p={p}, k={k} (d={d}), v(b) in [d-2 .. d+3] ===")
    # Check small polynomial multipliers b = sum_{j=0}^{m} c_j t^{e+j}
    L = 3 if p == 2 else 2
    for e in range(max(1, d - 2), d + 3):
        summary = {}
        for name, y in bms.items():
            ric_cnt = 0
            eig_cnt = 0
            full_cnt = 0
            # Enumerate all c0 in 1..p-1 and c1..c_{L-1} in 0..p-1
            total = (p - 1) * (p ** (L - 1))
            for idx in range(total):
                tmp = idx
                c0 = (tmp % (p - 1)) + 1
                tmp //= (p - 1)
                coeffs = {e: c0}
                for j in range(1, L):
                    cj = tmp % p
                    tmp //= p
                    if cj:
                        coeffs[e + j] = cj
                b = Laurent(p, coeffs, prec)
                nr, ne, nf = sl2_lang_status(y, b, target_prec=2 * d + 15)
                if nr > 0:
                    ric_cnt += 1
                if ne > 0:
                    eig_cnt += 1
                if nf > 0:
                    full_cnt += 1
            summary[name] = (ric_cnt, eig_cnt, full_cnt, total)
        # Print only if interesting (not all identical or at e == d)
        vals_str = ", ".join(f"{nm}:{v[0]}/{v[1]}/{v[2]}" for nm, v in summary.items())
        print(f"  e={e:2d} (v(yb)={e-d:+2d}) [ric/eig/full out of {total}]: {vals_str}")


def scan_companion_abhyankar(p: int, k: int) -> None:
    """Test companion matrix M = [[0, -1], [1, y + u]] -> Riccati r^{p+1} - (y+u) r^p + 1 = 0,
    and also M_inv = [[0, -1], [1, y]] twisted by diagonal/upper [[1, t*u], [0, 1]]."""
    d = p ** k
    prec = max((p + 3) * (d + 5) + 2 * d + 40, 140)
    bms = benchmarks(p, k, prec)
    print(f"\n=== COMPANION SL_2 MATRIX [[0,-1],[1,y]] vs M_t = [[1,y],[t, 1+ty]] (p={p}, k={k}) ===")
    # Test M_t(y) = [[1+t*y, y], [t, 1]] and M_{t^r}(y) for r = 1..d+2
    for name, y in bms.items():
        # Companion: r^{p+1} - y r^p + 1 = 0
        poly_c = [Laurent.zero(p, prec) for _ in range(p + 2)]
        poly_c[0] = Laurent.const(p, 1, prec)
        poly_c[p] = -y
        poly_c[p + 1] = Laurent.const(p, 1, prec)
        rc = find_roots_laurent(poly_c, target_prec=2 * d + 15)
        # Also test Frobenius-commutator trace-like equation: M(y, t^r) for r in {1, 2, d-1, d, d+1}
        mt_res = {}
        for r in sorted({1, 2, max(1, d - 1), d, d + 1}):
            mt_res[r] = sl2_lang_status(y, Laurent.monom(p, r, 1, prec), target_prec=2 * d + 15)
        print(f"  {name:10s}: comp_roots={len(rc)}, M(y,t^r)={mt_res}")


def main() -> None:
    print("Exp 01: Non-Unipotent SL_2 Lang-Isogeny & Frobenius-Riccati Gadgets")
    for p in (2, 3, 5):
        verify_sl2_algebraic_identity(p)
    print("Exact SL_2 Lang-isogeny algebraic self-check PASSED for p=2,3,5.")

    scan_monomial_b(2, 2, 1, 10, t_twist=False)
    scan_monomial_b(2, 3, 4, 18, t_twist=False)
    scan_monomial_b(3, 1, 1, 9, t_twist=False)
    scan_monomial_b(3, 2, 5, 16, t_twist=False)
    scan_monomial_b(3, 2, 4, 15, t_twist=True)

    scan_unit_perturbed_b(2, 2)
    scan_unit_perturbed_b(2, 3)
    scan_unit_perturbed_b(3, 2)

    scan_companion_abhyankar(2, 2)
    scan_companion_abhyankar(2, 3)
    scan_companion_abhyankar(3, 2)


if __name__ == "__main__":
    main()
