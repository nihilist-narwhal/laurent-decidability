#!/usr/bin/env python3
"""
Wave 7 Pod 3 (Target 3A.2 Deep Audit):
Dissecting the p=3 k=2 separation of M = y^2 * X^p * Z on R_y x R_y:
1. Test M = y^2 * X^p * Z (and y^a * X^{p^b} * Z^{p^c}, t^e * y^a * X^{p^b} * Z) across
   p=2 (k=2,3,4,5), p=3 (k=2,3,4), p=5 (k=2) on H, S_4, S_3, S_2, S_1!
2. Understand algebraically WHY H(9) gave |im|=1 while S4(9) gave |im|=3 at p=3, k=2,
   and check whether this SURVIVES or WASHES OUT at k=3, 4!
3. Also test moving-multiplier bilinear hyperquadrics (w y X, w^{-1} y Z, M(w, y) X Z)
   and Cartier-coupled bilinear systems!
"""

from itertools import product
from probe_3A_bilinear_moving import (
    ls_clean, ls_add, ls_sub, ls_mul, ls_frob, ls_wp,
    as_normal_form, is_as_zero, ls_val, mono,
    solve_as_affine, vec_to_ls, rref_fp
)


def make_cands(p, k):
    d = p ** k
    cands = {}
    cands[f"H({d})"] = mono(-d, 1, p)
    if p == 2 and k >= 2:
        y0 = ls_add(ls_add(mono(-4, 1, 2), mono(-2, 1, 2), 2), mono(-1, 1, 2), 2)
        cands[f"S4({d})"] = ls_frob(y0, 2, k - 2)
    elif p >= 3 and k >= 1:
        y0 = ls_add(mono(-p, 1, p), mono(-1, 1, p), p)
        cands[f"S4({d})"] = ls_frob(y0, p, k - 1)
    if k >= 2:
        cands[f"S3_k-1({d})"] = ls_add(mono(-d, 1, p), mono(-d + p ** (k - 1), 1, p), p)
        cands[f"S3_1({d})"] = ls_add(mono(-d, 1, p), mono(-d + p, 1, p), p)
        y2 = ls_add(mono(-1, 1, p), ls_wp(mono(-p, 1, p), p), p)
        cands[f"S2({d})"] = ls_frob(y2, p, k - 2)
    return cands


def analyze_frob_bilinear_span(p, y, a_pow, t_shift, fx, fz):
    """
    Compute the F_p-span (rank, exact basis of AS normal forms, and exact image if small)
    of { [t^{t_shift} * y^{a_pow} * x^{p^fx} * z^{p^fz}] mod wp(K) : x, z in R_y }.
    """
    d = -ls_val(y)
    # Build M = t^{t_shift} * y^{a_pow}
    M = mono(t_shift, 1, p)
    for _ in range(a_pow):
        M = ls_mul(M, y, p)
    d_M = -ls_val(M)
    px = p ** fx
    pz = p ** fz

    # Exact precision cutoffs for x, z in R_y:
    # Need y*x mod m^1 exact -> deg >= d
    # Need M * x^px * z^pz mod m^1 exact -> since v(x), v(z) >= 1,
    # v(x^px) >= px, v(z^pz) >= pz.
    # For t^e in x to contribute to M * x^px * z^pz mod m^1, need -d_M + e*px + pz <= 0 -> e <= (d_M - pz)//px.
    max_deg_x = max(d, (d_M - pz) // px + 1)
    max_deg_z = max(d, (d_M - px) // pz + 1)
    max_deg = max(max_deg_x, max_deg_z)

    _, bx_vecs = solve_as_affine(y, p, max_deg_x, ())
    _, bz_vecs = solve_as_affine(y, p, max_deg_z, ())
    bx = [ls_frob(vec_to_ls(v, p), p, fx) for v in bx_vecs]
    bz = [ls_frob(vec_to_ls(v, p), p, fz) for v in bz_vecs]

    # Collect all pairwise normal forms B(b_i, b_j) = [M * bx_i * bz_j]
    pair_nfs = []
    all_exps = set()
    nonzero_pairs = 0
    for xi in bx:
        if ls_val(xi) is None or ls_val(xi) + pz > d_M:
            continue
        for zj in bz:
            if ls_val(zj) is None or ls_val(xi) + ls_val(zj) > d_M:
                continue
            nf = as_normal_form(ls_mul(M, ls_mul(xi, zj, p, max_exp=d_M), p, max_exp=0), p)
            if nf:
                nonzero_pairs += 1
                pair_nfs.append(dict(nf))
                all_exps.update(e for e, _ in nf)

    exp_list = sorted(all_exps)
    if not exp_list:
        return 0, (), 0
    rows = [[d_nf.get(e, 0) % p for e in exp_list] for d_nf in pair_nfs]
    rref, pivs = rref_fp(rows, len(exp_list), p)
    # Canonical basis of F_p-span of the image
    span_basis = tuple(
        tuple((exp_list[c], rref[r][c]) for c in range(len(exp_list)) if rref[r][c] != 0)
        for r in range(len(pivs))
    )
    return len(pivs), span_basis, nonzero_pairs


def exp1_dissect_y2_xp_z():
    print("=" * 72)
    print("EXP 1: Dissecting M = t^s * y^a * X^{p^fx} * Z^{p^fz} on R_y x R_y across scales k")
    print("=" * 72)

    tests = [
        ("y^2 * X^p * Z", 2, 0, 1, 0),
        ("t * y^2 * X^p * Z", 2, 1, 1, 0),
        ("t^-1 * y^2 * X^p * Z", 2, -1, 1, 0),
        ("y^3 * X^p * Z", 3, 0, 1, 0),
        ("y^2 * X^{p^2} * Z", 2, 0, 2, 0),
    ]

    for p, ks in [(3, [2, 3]), (2, [3, 4]), (5, [2])]:
        for k in ks:
            d = p ** k
            cands = make_cands(p, k)
            print(f"\n--- Prime p={p}, k={k} (d={d}) ---")
            for label, a_pow, t_shift, fx, fz in tests:
                if p == 5 and a_pow == 3:
                    continue
                if p == 3 and k == 3 and a_pow == 3:
                    continue
                res = {}
                for name, y in cands.items():
                    rk, basis, nzp = analyze_frob_bilinear_span(p, y, a_pow, t_shift, fx, fz)
                    res[name] = (rk, basis)
                ref_rk, ref_b = res[f"H({d})"]
                parts = []
                for name, (rk, b) in res.items():
                    if b == ref_b:
                        parts.append(f"{name}:EQ(rk={rk})")
                    else:
                        parts.append(f"{name}:DIFF(rk={rk})")
                print(f"  {label:22s} [H rk={ref_rk}]: " + ", ".join(parts))
                if any(b != ref_b for _, b in res.values()) and ref_rk <= 4:
                    for name, (rk, b) in res.items():
                        print(f"      {name:14s}: rk={rk}, span={b[:4]}")


def exp2_explicit_p3_k2_k3_diagnosis():
    print("\n" + "=" * 72)
    print("EXP 2: Exact Diagnosis of y^2 * X^p * Z at p=3 (k=2,3) and p=5 (k=2)")
    print("=" * 72)
    # Check why H(9) had rk=0 while S4(9) had rk=1, and what happens at H(27) vs S4(27) vs S3(27) vs S2(27)
    for p, k in [(3, 2), (3, 3), (5, 2)]:
        d = p ** k
        cands = make_cands(p, k)
        print(f"\n  p={p}, k={k} (d={d}): exact min val of R_y and active generators for y^2 * X^p * Z:")
        for name, y in cands.items():
            # Find basis of R_y up to d
            _, bvecs = solve_as_affine(y, p, d, ())
            bls = [vec_to_ls(v, p) for v in bvecs]
            # Find those x with v(x) < 2*d / p (since v(y^2 * x^p * z) = -2d + p v(x) + v(z) <= 0 requires p v(x) + v(z) <= 2d)
            low_x = [(ls_val(b), b) for b in bls if ls_val(b) is not None and p * ls_val(b) < 2 * d]
            low_vals = sorted(set(v for v, _ in low_x))
            print(f"    {name:14s}: dim(R_y mod m^{d+1})={len(bls)}, low_vals(p*v<2d)={low_vals[:6]}")


if __name__ == "__main__":
    exp1_dissect_y2_xp_z()
    exp2_explicit_p3_k2_k3_diagnosis()
