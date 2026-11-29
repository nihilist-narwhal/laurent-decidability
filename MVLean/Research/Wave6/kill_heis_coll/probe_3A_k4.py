#!/usr/bin/env python3
"""
Detailed structural analysis of RHeis1(y), Stab(RHeis1(y)), and T(y)
across k = 1, 2, 3, 4 (p=3) and k = 2, 3, 4, 5 (p=2) for H vs S1, S2, S3, S4.
"""

from probe_3A_stabilizer import (
    gf_rref, nullspace, as_invariants, invert_unit_poly,
    compute_RHeis1_mod, compute_transporter, frob_poly, format_basis
)

def analyze_k(p, k):
    d = p ** k
    N = 2 * d
    print(f"\n================ p={p}, k={k}, d={d} ================")
    yH = {-d: 1}
    if p >= 3:
        yS4 = {-d: 1, -(d // p): 1}
        # Also test S4_deep = t^{-p^k} + t^{-p^{k-2}} if k >= 2
        cands = [("H", yH), ("S4(t^-p+t^-1)", yS4)]
        if k >= 2:
            cands.append(("S4_2step(t^-p^2+t^-1)", {-d: 1, -(d // (p**2)): 1}))
            cands.append(("S3(1+t^{p^{k-1}})", {-d: 1, -(d - d // p): 1}))
            cands.append(("S3(1+t^p)", {-d: 1, -(d - p): 1}))
        # Also test S1 at same scale (e.g. d' = 2*p^{k-1})? Skip here, compare same d first
    else:
        cands = [("H", yH)]
        if k >= 2:
            cands.append(("S4_3term(4,2,1)", {-d: 1, -(d // 2): 1, -(d // 4): 1}))
            cands.append(("S4_tworay(4,3)", {-d: 1, -(3 * (d // 4)): 1}))
            cands.append(("S3(1+t^2)", {-d: 1, -(d - 2): 1}))
        if k >= 3:
            cands.append(("S4_841(8,4,1)", {-d: 1, -(d // 2): 1, -(d // 8): 1}))
            cands.append(("S4_821(8,2,1)", {-d: 1, -(d // 4): 1, -(d // 8): 1}))

    ref = None
    for name, yd in cands:
        r, pr, w, pw, _, _ = compute_RHeis1_mod(yd, d, N, p)
        s, ps = compute_transporter(r, N, r, N, p)
        missing = [i for i in range(N) if i not in ps]
        # Compute intersection with K^p (exps divisible by p)
        s_kp = [row for row in s if all(row[j] == 0 for j in range(N) if j % p != 0)]
        # Wait: need proper subspace intersection S cap K^p!
        # Put equations for j % p != 0 together with parity check of S
        H_s = nullspace(s, N, p)
        kp_eqs = H_s[:]
        for j in range(N):
            if j % p != 0:
                eq = [0] * N
                eq[j] = 1
                kp_eqs.append(eq)
        skp_basis = nullspace(kp_eqs, N, p)
        skp_rref, skp_pivs = gf_rref(skp_basis, p)

        # Also compute Stab(y) cap m_ideal: valuation spectrum = ps
        if ref is None:
            ref = (r, pr, s, ps, missing, skp_rref, skp_pivs)
            print(f"  [{name:22s}] dimR={len(r):2d} dimS={len(s):2d} dim(S∩Kp)={len(skp_rref):2d} | pivs(S∩Kp)={skp_pivs[:10]}")
            print(f"    missing(S) count={len(missing)}, max_missing={max(missing) if missing else -1}, tail={missing[-10:]}")
        else:
            r0, pr0, s0, ps0, miss0, skp0, skpp0 = ref
            print(f"  [{name:22s}] dimR={len(r):2d} dimS={len(s):2d} dim(S∩Kp)={len(skp_rref):2d} | R==H:{r==r0} S==H:{s==s0} valS==H:{ps==ps0} S∩Kp==H:{skp_rref==skp0} val(S∩Kp)==H:{skp_pivs==skpp0}")
            if ps != ps0:
                only_H = [x for x in ps0 if x not in ps]
                only_C = [x for x in ps if x not in ps0]
                print(f"    valS DIFF: in H not C: {only_H[:10]} | in C not H: {only_C[:10]}")
            elif s != s0:
                # find first differing basis row
                diffs = [(i, format_basis([s0[i]], 0)[0], format_basis([s[i]], 0)[0])
                         for i in range(len(s0)) if s0[i] != s[i]]
                print(f"    SAME valS, {len(diffs)} basis rows differ; first 3:")
                for idx, b0, bc in diffs[:3]:
                    print(f"      row {idx}: H='{b0}' vs C='{bc}'")
            if skp_rref != skp0 and skp_pivs == skpp0:
                diffs = [(i, format_basis([skp0[i]], 0)[0], format_basis([skp_rref[i]], 0)[0])
                         for i in range(len(skp0)) if skp0[i] != skp_rref[i]]
                print(f"    S∩Kp same val, {len(diffs)} rows differ; first 2: {diffs[:2]}")

if __name__ == "__main__":
    for k in [1, 2, 3, 4]:
        analyze_k(3, k)
    for k in [2, 3, 4, 5]:
        analyze_k(2, k)
