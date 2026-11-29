#!/usr/bin/env python3
"""
Deep dissection of RHeis1(y), Stab(RHeis1(y)), and T(y) for H vs S1, S2, S3, S4
at p=3 (k=1,2,3), p=5 (k=1,2), p=2 (k=2,3,4).
Tests:
1. Exact basis of RHeis1(y) and Stab(RHeis1(y))
2. Whether y^{-1}(1 - y^{-(p-1)/p}) (or similar FO-definable element from y) lies in Stab(RHeis1(y))
3. Whether Stab(RHeis1(y)) mod m^{...} is literally conjugated / isomorphic, or whether
   some FO property of Stab(RHeis1(y)) distinguishes H from S1, S2, S3, S4!
"""

from probe_3A_stabilizer import (
    gf_rref, nullspace, as_invariants, invert_unit_poly,
    compute_RHeis1_mod, compute_transporter, frob_poly, format_basis
)

def poly_mul_mod(a, b, max_e, p):
    res = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            e = e1 + e2
            if e <= max_e:
                res[e] = (res.get(e, 0) + v1 * v2) % p
    return {e: v for e, v in res.items() if v != 0}

def poly_inv_mod(a, max_shift, p):
    d = -min(a.keys())
    u_poly = {e + d: v % p for e, v in a.items()}
    inv_u = invert_unit_poly(u_poly, max_shift, p)
    return {n + d: v for n, v in inv_u.items()}

def poly_pow_mod(a, n, max_e, p):
    res = {0: 1}
    base = dict(a)
    while n > 0:
        if n & 1:
            res = poly_mul_mod(res, base, max_e, p)
        n >>= 1
        if n:
            base = poly_mul_mod(base, base, max_e, p)
    return res

def in_subspace(vec, rref, pivs, p):
    v = [x % p for x in vec]
    for r_idx, pc in enumerate(pivs):
        if v[pc] != 0:
            fac = v[pc]
            v = [(v[j] - fac * rref[r_idx][j]) % p for j in range(len(v))]
    return all(x == 0 for x in v)

def test_element_in_stab(poly, s_rref, s_pivs, N, p):
    vec = [poly.get(i, 0) % p for i in range(N)]
    return in_subspace(vec, s_rref, s_pivs, p)

def test_fo_candidates(p, k):
    d = p ** k
    N = 2 * d
    print(f"\n================ p={p}, k={k}, d={d} ================")
    cases = {}
    cases["H"] = {-d: 1}
    if p >= 3:
        cases["S4"] = {-d: 1, -(d // p): 1}
        cases["S4_2"] = {-d: 1, -(d // p): 2 % p}
        if k >= 2:
            # S2 at same depth d = p^k: e.g. (t^{-2} + wp(t^{-1}))^{p^{k-1}} = (t^{-p} + t^{-2} - t^{-1})^{p^{k-1}}
            cases["S2_mix"] = {-d: 1, -2*(d//p): 1, -(d//p): (-1)%p}
        cases["S3_r1"] = {-d: 1, -(d - p): 1} if d > p else {-d: 1, -(d - 1): 1}
        if k >= 2:
            cases["S3_rk-1"] = {-d: 1, -(d - d//p): 1}
        # Also S1 non-p-power at nearby depth? No, check same depth first and also S1 at d' = 2*p^{k-1} or similar
    else:
        # p = 2
        if k >= 2:
            cases["S4_3term"] = {-d: 1, -(d//2): 1, -(d//4): 1}
            cases["S4_tworay"] = {-d: 1, -(3*(d//4)): 1}
            cases["S3_r1"] = {-d: 1, -(d - 2): 1}
            cases["S3_rk-1"] = {-d: 1, -(d - d//2): 1} # note: at p=2, t^{-d}+t^{-d/2} is in wp(K)!
            if k >= 3:
                cases["S3_rk-2"] = {-d: 1, -(d - d//4): 1}

    results = {}
    for name, yd in cases.items():
        r, pr, w, pw, _, _ = compute_RHeis1_mod(yd, d, N, p)
        s, ps = compute_transporter(r, N, r, N, p)
        results[name] = (yd, r, pr, s, ps)
        missing = [i for i in range(N) if i not in ps]
        print(f"  [{name:10s}] dim(RHeis1)={len(r):2d}, dim(Stab)={len(s):2d}, Stab missing={missing}")
        if k == 3 and p == 3:
            # print non-monomial basis elements of Stab
            non_mono = [format_basis([row], 0)[0] for row in s if sum(1 for x in row if x != 0) > 1]
            print(f"               non-monomial Stab basis: {non_mono}")
            # Test y^{-1}(1 - y^{-(p-1)/p})
            yinv = poly_inv_mod(yd, N, p)
            y_root = {e // p: v for e, v in yd.items()} if all(e % p == 0 for e in yd) else None
            if y_root:
                yr_inv = poly_inv_mod(y_root, N, p)
                yr_inv_pm1 = poly_pow_mod(yr_inv, p - 1, N, p)
                one_minus = {0: 1}
                for e, v in yr_inv_pm1.items():
                    one_minus[e] = (one_minus.get(e, 0) - v) % p
                cand = poly_mul_mod(yinv, one_minus, N, p)
                in_s = test_element_in_stab(cand, s, ps, N, p)
                print(f"               y^{{-1}}(1 - y^{{-(p-1)/p}}) in Stab? {in_s}  (poly mod t^54: {sorted((e,v) for e,v in cand.items() if e < N and v!=0)[:6]})")
                # Also test plain y^{-1}
                print(f"               y^{{-1}} in Stab? {test_element_in_stab(yinv, s, ps, N, p)}")
                # Also test y^{-1} * (1 + c * y^{-(p-1)/p}) for all c
                hits = []
                for c in range(p):
                    om = {0: 1}
                    for e, v in yr_inv_pm1.items():
                        om[e] = (om.get(e, 0) + c * v) % p
                    cand2 = poly_mul_mod(yinv, om, N, p)
                    if test_element_in_stab(cand2, s, ps, N, p):
                        hits.append(c)
                print(f"               c in F_p with y^{{-1}}(1 + c*y^{{-(p-1)/p}}) in Stab: {hits}")
                # Check if Stab(y) * y = ... wait! Check y * Stab(y) or u_H vs u_y!
                # Check Stab(y) vs Stab(H) for all h in Stab(y)
        if p == 2 and k == 3:
            non_mono = [format_basis([row], 0)[0] for row in s if sum(1 for x in row if x != 0) > 1]
            print(f"               non-monomial Stab basis: {non_mono}")
            yinv = poly_inv_mod(yd, N, p)
            y_root = {e // p: v for e, v in yd.items()} if all(e % p == 0 for e in yd) else None
            if y_root:
                yr_inv = poly_inv_mod(y_root, N, p)
                # Try y^{-1}(1 + c * y^{-1/2})
                for c in [0, 1]:
                    om = {0: 1}
                    for e, v in yr_inv.items():
                        om[e] = (om.get(e, 0) + c * v) % p
                    cand = poly_mul_mod(yinv, om, N, p)
                    print(f"               c={c}: y^{{-1}}(1+c*y^{{-1/2}}) in Stab? {test_element_in_stab(cand, s, ps, N, p)}")

    # Compare S4 vs H on Stab, and also check what happens to y_1 = a * y_2 conjugation!
    # Wait: RHeis1 is NOT unit-invariant! Let's check RHeis1(y_4) vs RHeis1(y_H)!
    if p == 3 and k == 3:
        print("\n--- Detailed check at p=3, k=3: RHeis1(H) vs RHeis1(S4) ---")
        _, rH, pH, sH, psH = results["H"]
        _, rS4, pS4, sS4, psS4 = results["S4"]
        print("RHeis1(H) basis:")
        for b in format_basis(rH, 1, 15): print("  ", b)
        print("RHeis1(S4) basis:")
        for b in format_basis(rS4, 1, 15): print("  ", b)

if __name__ == "__main__":
    test_fo_candidates(3, 1)
    test_fo_candidates(3, 2)
    test_fo_candidates(3, 3)
    test_fo_candidates(2, 2)
    test_fo_candidates(2, 3)
    test_fo_candidates(2, 4)
