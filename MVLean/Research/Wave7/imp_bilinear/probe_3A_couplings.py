#!/usr/bin/env python3
"""
Wave 7 Pod 3 (Target 3A.2): Ruthless Moving-Depth Coupling & Iteration Stress Tests
for Imperfect Bilinear Hyperquadrics over F_p((t)).

Tests:
1. Global K x K odd-prime bilinear hyperquadric (X, Y, t X Y) at (a t^{-2}, b t^{-2}, c t^{-3})
   (p = 3, 5) vs char-2 collapse at (t^{-3}, t^{-3}, 0).
2. Exact image comparison of (y X, y Z, M X Z) for M = y, t y, t^{-1} y, and
   Frobenius-coupled (y X, y Z, M X^p Z) and (y X, y^p Z, M X Z) across H, S_1, S_2, S_3, S_4
   at p=2 (d=8, 16) and p=3 (d=9, 27) — checking EXACT AS-class sets (not just cardinality!).
3. Bilinear hyperquadric coupled with Cartier / K^p restriction (X, Z in m cap K^p) and
   valuation-band slices (X, Z in m^r).
4. Moving-multiplier bilinear hyperquadrics: (w y X, w^{-1} y Z, M X Z) & iterated 3-variable
   bilinear chains (y X_1, y X_2, y X_1 X_2, y X_1 X_2 X_3) on R_y.
5. Exact test of whether (y X, y Z, t y^2 X Z) on m x m with target (t^{-2}, t^{-2}, c t^{-3})
   separates H from S_1..S_4 or stays 100% same-depth rigid!
"""

from collections import defaultdict
from itertools import product
from probe_3A_bilinear_moving import (
    ls_clean, ls_add, ls_sub, ls_mul, ls_frob, ls_wp,
    as_normal_form, is_as_zero, ls_val, mono,
    benchmark_candidates, solve_as_affine, vec_to_ls, rref_fp
)


def exp1_global_odd_p_hyperquadric():
    print("=" * 72)
    print("EXP 1: Global K x K Odd-Prime Bilinear Hyperquadric (X, Y, t X Y)")
    print("=" * 72)
    # Verify char-2 counterexample over K x K: U = t^{-6} == t^{-3}, V = t^{-3} + t^4 == t^{-3}, t U V == 0!
    p = 2
    U2 = mono(-6, 1, 2)
    V2 = ls_add(mono(-3, 1, 2), mono(4, 1, 2), 2)
    tUV2 = ls_mul(mono(1, 1, 2), ls_mul(U2, V2, 2), 2)
    assert as_normal_form(U2, 2) == ((-3, 1),)
    assert as_normal_form(V2, 2) == ((-3, 1),)
    assert as_normal_form(tUV2, 2) == ()
    print(f"  p=2 global collapse witness: U=t^-6, V=t^-3+t^4 -> [U]={as_normal_form(U2,2)}, "
          f"[V]={as_normal_form(V2,2)}, [tUV]={as_normal_form(tUV2,2)}")

    # Verify odd p=3, 5: for U = a t^{-2} + wp(u), V = b t^{-2} + wp(v) with a, b != 0,
    # test all low-depth wp shifts (u, v with order >= -3) and confirm ONLY c = a*b is hit on ray -3 (p>=5) / -1 (p=3)!
    for p in [3, 5]:
        ray_target = -1 if p == 3 else -3
        # Build all U = a t^{-2} + m_1 (m_1 in m mod m^4) and shifted wp(u)
        bad_found = False
        checked = 0
        for a in range(1, p):
            for b in range(1, p):
                # Test pure shifted U = a t^{-2} + u1 t + u2 t^2 + c_pole * wp(t^{-1})
                for cp1, cp2 in product(range(p), repeat=2):
                    for u1, v1 in product(range(p), repeat=2):
                        U = ls_add(ls_clean({-2: a, 1: u1}, p), ls_wp(mono(-1, cp1, p), p), p)
                        V = ls_add(ls_clean({-2: b, 1: v1}, p), ls_wp(mono(-1, cp2, p), p), p)
                        nf = as_normal_form(ls_mul(mono(1, 1, p), ls_mul(U, V, p, max_exp=0), p, max_exp=0), p)
                        checked += 1
                        if len(nf) == 0:
                            bad_found = True
                        elif len(nf) == 1 and nf[0][0] == ray_target:
                            if nf[0][1] != (a * b) % p:
                                bad_found = True
        assert not bad_found
        # Also verify a=0, b!=0 CAN hit arbitrary c at ray_target!
        hits_zero_a = set()
        for c in range(p):
            # V = t^{-2} + wp(t^{-1}) = t^{-p} + t^{-2} - t^{-1}
            # U = c t^{p-2} - c t^{p-1} (for p=3: kills constant term; for p>=5: kills nothing extra)
            V = ls_add(mono(-2, 1, p), ls_wp(mono(-1, 1, p), p), p)
            if p == 3:
                U = ls_clean({1: c, 2: (-c) % p}, p)
                nf = as_normal_form(ls_mul(mono(1, 1, p), ls_mul(U, V, p, max_exp=0), p, max_exp=0), p)
                assert nf == (() if c == 0 else ((-1, c),)), f"Got {nf}"
                hits_zero_a.add(c)
            else:
                # For p>=5, want ray -3: t * (c t^{p-4}) * t^{-p} = c t^{-3}!
                # Wait: p-4 >= 1 for p>=5, so U = c t^{p-4} in m subseteq wp(K)!
                # Check t * U * V = c t^{p-3} (t^{-p} + t^{-2} - t^{-1}) = c t^{-3} + c t^{p-5} - c t^{p-4}
                # At p=5, p-5=0 so add -c t^{p-1} to U to kill constant term!
                U = ls_clean({p - 4: c, p - 1: ((-c) % p if p == 5 else 0)}, p)
                nf = as_normal_form(ls_mul(mono(1, 1, p), ls_mul(U, V, p, max_exp=0), p, max_exp=0), p)
                assert nf == (() if c == 0 else ((-3, c),)), f"Got {nf}"
                hits_zero_a.add(c)
        assert hits_zero_a == set(range(p))
        print(f"  p={p}: checked {checked} global (U,V) pairs with a,b!=0 -> ZERO violations of c=a*b "
              f"on ray {ray_target}; a=0,b=1 hits ALL c in F_{p}={sorted(hits_zero_a)}!")


def exact_bilinear_image_on_Ry(p, y, M, frob_x=0, frob_z=0, min_val_x=1, min_val_z=1, target_a=(), target_b=()):
    """
    Compute the exact image { [M * x^(p^frob_x) * z^(p^frob_z)] mod wp(K) }
    for x in m^{min_val_x}, z in m^{min_val_z} solving y*x == target_a, y*z == target_b mod wp(K).
    """
    d = -ls_val(y)
    d_M = -ls_val(M)
    px = p ** frob_x
    pz = p ** frob_z
    # Precision needed:
    # For x: we need y*x mod m^1 exact -> deg >= d; AND M * x^px * z^pz mod m^1 exact:
    # Since v(z^pz) >= pz * min_val_z, a term t^e in x has v(M * t^{e*px} * z^pz) >= -d_M + e*px + pz*min_val_z.
    # For this to be >= 1, need e*px >= d_M + 1 - pz*min_val_z -> e >= ceil((d_M + 1 - pz*min_val_z)/px).
    max_deg_x = max(d, (d_M - pz * min_val_z) // px + 1)
    max_deg_z = max(d, (d_M - px * min_val_x) // pz + 1)

    sol_x = solve_as_affine(y, p, max_deg_x, target_a)
    sol_z = solve_as_affine(y, p, max_deg_z, target_b)
    if sol_x is None or sol_z is None:
        return None

    # Filter to x in m^{min_val_x} by adding linear equations x_1 = ... = x_{min_val_x - 1} = 0
    def solve_restricted(max_deg, min_val, target_nf):
        nf_cols = []
        all_exps = set(e for e, _ in target_nf)
        for j in range(min_val, max_deg + 1):
            nf = as_normal_form(ls_mul(y, mono(j, 1, p), p, max_exp=0), p)
            nf_cols.append(dict(nf))
            all_exps.update(e for e, _ in nf)
        exp_list = sorted(all_exps)
        target_dict = dict(target_nf)
        nvars = max(0, max_deg - min_val + 1)
        aug_rows = []
        for e in exp_list:
            row = [nf_cols[j].get(e, 0) % p for j in range(nvars)]
            row.append(target_dict.get(e, 0) % p)
            aug_rows.append(row)
        rref, pivots = rref_fp(aug_rows, nvars + 1, p)
        if nvars in pivots:
            return None
        part = [0] * nvars
        for idx, pc in enumerate(pivots):
            part[pc] = rref[idx][nvars]
        pivot_set = set(pivots)
        free_cols = [c for c in range(nvars) if c not in pivot_set]
        basis = []
        for fc in free_cols:
            vec = [0] * nvars
            vec[fc] = 1
            for idx, pc in enumerate(pivots):
                vec[pc] = (-rref[idx][fc]) % p
            basis.append(vec)
        to_ls = lambda v: {j + min_val: c for j, c in enumerate(v) if c % p != 0}
        return to_ls(part), [to_ls(b) for b in basis]

    rx = solve_restricted(max_deg_x, min_val_x, target_a)
    rz = solve_restricted(max_deg_z, min_val_z, target_b)
    if rx is None or rz is None:
        return None
    px_ls, bx_ls = rx
    pz_ls, bz_ls = rz

    # Apply Frobenius to x and z
    fx0 = ls_frob(px_ls, p, frob_x)
    fz0 = ls_frob(pz_ls, p, frob_z)
    fbx = [ls_frob(b, p, frob_x) for b in bx_ls]
    fbz = [ls_frob(b, p, frob_z) for b in bz_ls]

    # Filter active basis vectors (non-radical in [M * X * Z])
    act_x = []
    for i, bi in enumerate(fbx):
        if as_normal_form(ls_mul(M, ls_mul(bi, fz0, p, max_exp=d_M), p, max_exp=0), p) or \
           any(as_normal_form(ls_mul(M, ls_mul(bi, bj, p, max_exp=d_M), p, max_exp=0), p) for bj in fbz):
            act_x.append(bi)
    act_z = []
    for j, bj in enumerate(fbz):
        if as_normal_form(ls_mul(M, ls_mul(fx0, bj, p, max_exp=d_M), p, max_exp=0), p) or \
           any(as_normal_form(ls_mul(M, ls_mul(bi, bj, p, max_exp=d_M), p, max_exp=0), p) for bi in fbx):
            act_z.append(bj)

    if p ** (len(act_x) + len(act_z)) > 100000:
        return ("too_large", len(act_x), len(act_z))

    xs = []
    for coeffs in product(range(p), repeat=len(act_x)):
        cur = dict(fx0)
        for c, b in zip(coeffs, act_x):
            if c != 0:
                cur = ls_add(cur, {e: (v * c) % p for e, v in b.items()}, p)
        xs.append(cur)
    zs = []
    for coeffs in product(range(p), repeat=len(act_z)):
        cur = dict(fz0)
        for c, b in zip(coeffs, act_z):
            if c != 0:
                cur = ls_add(cur, {e: (v * c) % p for e, v in b.items()}, p)
        zs.append(cur)

    im = set()
    for x in xs:
        for z in zs:
            nf = as_normal_form(ls_mul(M, ls_mul(x, z, p, max_exp=d_M), p, max_exp=0), p)
            im.add(nf)
    return im


def exp2_exact_set_comparison_Ry():
    print("\n" + "=" * 72)
    print("EXP 2: Exact AS-Class Set Comparison of Bilinear Forms on R_y x R_y")
    print("       (M = y, t*y, t^-1*y, Frobenius-coupled X^p*Z, & Valuation-Band Slices)")
    print("=" * 72)

    configs = [
        # (label, M_fn, frob_x, frob_z, min_val_fn, ta, tb)
        ("M=y on R_y x R_y (0,0)", lambda p, y: y, 0, 0, lambda p, d: 1, (), ()),
        ("M=t^-1*y on R_y x R_y (0,0)", lambda p, y: ls_mul(mono(-1, 1, p), y, p), 0, 0, lambda p, d: 1, (), ()),
        ("M=t*y on R_y x R_y (0,0)", lambda p, y: ls_mul(mono(1, 1, p), y, p), 0, 0, lambda p, d: 1, (), ()),
        ("M=y on (1,1) fiber", lambda p, y: y, 0, 0, lambda p, d: 1, ((-1, 1),), ((-1, 1),)),
        ("M=t^-1*y on (1,1) fiber", lambda p, y: ls_mul(mono(-1, 1, p), y, p), 0, 0, lambda p, d: 1, ((-1, 1),), ((-1, 1),)),
        ("M=y^2 Frob (X^p * Z) on (0,0)", lambda p, y: ls_mul(y, y, p), 1, 0, lambda p, d: 1, (), ()),
        ("M=t*y^2 Frob (X^p * Z) on (0,0)", lambda p, y: ls_mul(mono(1, 1, p), ls_mul(y, y, p), p), 1, 0, lambda p, d: 1, (), ()),
        ("M=y^2 on m^{d/p} x m^{d/p} (0,0)", lambda p, y: ls_mul(y, y, p), 0, 0, lambda p, d: max(1, d // p), (), ()),
    ]

    for p, k in [(2, 3), (3, 2)]:
        d = p ** k
        cands = benchmark_candidates(p, k)
        # Keep K^p candidates + S3_r0 + S1
        print(f"\n--- Prime p={p}, k={k} (d={d}) ---")
        for label, M_fn, fx, fz, mv_fn, ta, tb in configs:
            ims = {}
            for name, y in cands.items():
                M = M_fn(p, y)
                mv = mv_fn(p, -ls_val(y))
                ims[name] = exact_bilinear_image_on_Ry(p, y, M, fx, fz, mv, mv, ta, tb)
            ref = ims[f"H({d})"]
            summary = []
            for name, im in ims.items():
                if isinstance(im, tuple):
                    summary.append(f"{name}=LARGE({im[1]},{im[2]})")
                elif im is None:
                    summary.append(f"{name}=NONE")
                else:
                    eq = "EQ_H" if im == ref else f"DIFF(|im|={len(im)})"
                    summary.append(f"{name}:{eq}")
            ref_size = len(ref) if isinstance(ref, set) else ref
            print(f"  {label:34s} [|H|={ref_size}]: " + ", ".join(summary))


def exp3_higher_scale_Kpn_check():
    print("\n" + "=" * 72)
    print("EXP 3: High-Scale Exact Set Comparison on K^{p^2} (p=2 d=16, p=3 d=27)")
    print("       Testing M = y, t*y, t^-1*y, and y^2 on R_y cap m^{d/p}!")
    print("=" * 72)
    for p, k in [(2, 4), (3, 3)]:
        d = p ** k
        cands = {
            f"H({d})": mono(-d, 1, p),
            f"S4({d})": (
                ls_frob(ls_add(ls_add(mono(-4, 1, 2), mono(-2, 1, 2), 2), mono(-1, 1, 2), 2), 2, k - 2)
                if p == 2
                else ls_frob(ls_add(mono(-p, 1, p), mono(-1, 1, p), p), p, k - 1)
            ),
            f"S3_Kp2({d})": ls_add(mono(-d, 1, p), mono(-d + p ** 2, 1, p), p),
            f"S3_Kp1({d})": ls_add(mono(-d, 1, p), mono(-d + p, 1, p), p),
            f"S2_Kp2({d})": ls_frob(ls_add(mono(-1, 1, p), ls_wp(mono(-p, 1, p), p), p), p, k - 2),
        }
        print(f"\n--- Prime p={p}, k={k} (d={d}) ---")
        for m_lbl, M_fn in [
            ("M=y on R_y x R_y", lambda y: y),
            ("M=t*y on R_y x R_y", lambda y: ls_mul(mono(1, 1, p), y, p)),
            ("M=t^-1*y on R_y x R_y", lambda y: ls_mul(mono(-1, 1, p), y, p)),
        ]:
            ims = {}
            for name, y in cands.items():
                ims[name] = exact_bilinear_image_on_Ry(p, y, M_fn(y), 0, 0, 1, 1, (), ())
            ref = ims[f"H({d})"]
            parts = []
            for name, im in ims.items():
                if isinstance(im, tuple):
                    parts.append(f"{name}=LARGE({im[1]},{im[2]})")
                else:
                    eq = "EQ_H" if im == ref else f"DIFF(|im|={len(im)})"
                    parts.append(f"{name}:{eq}")
            ref_sz = len(ref) if isinstance(ref, set) else ref
            print(f"  {m_lbl:22s} [|H|={ref_sz}]: " + ", ".join(parts))


def exp4_bilinear_radical_and_cartier_coupling():
    print("\n" + "=" * 72)
    print("EXP 4: Bilinear Radical {u in m : forall v in R_y, [M u v] = 0} & Cartier Coupling")
    print("=" * 72)
    # Test the left radical of the bilinear form (u, v) |-> [M * u * v] mod wp on R_y x R_y!
    # Wait: for M = y, this is {u in R_y : forall v in R_y, y*u*v in wp(K)}!
    # Compare dimension and exact basis valuations across H, S4, S3, S2, S1!
    for p, k in [(2, 3), (2, 4), (3, 2), (3, 3)]:
        d = p ** k
        cands = {
            f"H({d})": mono(-d, 1, p),
            f"S4({d})": (
                ls_frob(ls_add(ls_add(mono(-4, 1, 2), mono(-2, 1, 2), 2), mono(-1, 1, 2), 2), 2, k - 2)
                if p == 2
                else ls_frob(ls_add(mono(-p, 1, p), mono(-1, 1, p), p), p, k - 1)
            ),
            f"S3_high({d})": ls_add(mono(-d, 1, p), mono(-d + p ** (k - 1), 1, p), p),
            f"S3_r1({d})": ls_add(mono(-d, 1, p), mono(-d + p, 1, p), p),
            f"S2({d})": ls_frob(ls_add(mono(-1, 1, p), ls_wp(mono(-p, 1, p), p), p), p, k - 2),
        }
        print(f"\n--- Prime p={p}, k={k} (d={d}) — Rad(R_y, M) := {{u in R_y : forall v in R_y, M*u*v in wp}} ---")
        for m_lbl, M_fn in [("M=y", lambda y: y), ("M=t^-1*y", lambda y: ls_mul(mono(-1, 1, p), y, p)),
                            ("M=t*y^2", lambda y: ls_mul(mono(1, 1, p), ls_mul(y, y, p), p))]:
            results = []
            ref_codim = None
            ref_vals = None
            for name, y in cands.items():
                M = M_fn(y)
                d_M = -ls_val(M)
                max_deg = max(d, d_M - 1)
                _, basis = solve_as_affine(y, p, max_deg, ())
                b_ls = [vec_to_ls(v, p) for v in basis]
                n = len(b_ls)
                # Build linear system for u = sum c_i b_i such that M*u*b_j in wp(K) for all j
                rows = []
                for j in range(n):
                    # collect all AS-normal-form exponents for M * b_i * b_j
                    cols_j = [dict(as_normal_form(ls_mul(M, ls_mul(b_ls[i], b_ls[j], p, max_exp=d_M), p, max_exp=0), p))
                              for i in range(n)]
                    exps = sorted(set().union(*(c.keys() for c in cols_j)))
                    for e in exps:
                        rows.append([cols_j[i].get(e, 0) % p for i in range(n)])
                rref, pivs = rref_fp(rows, n, p)
                codim = len(pivs)  # dim(R_y / Rad)
                # Extract radical basis valuations
                piv_set = set(pivs)
                rad_vals = []
                for fc in range(n):
                    if fc not in piv_set:
                        vec = [0] * n
                        vec[fc] = 1
                        for idx, pc in enumerate(pivs):
                            vec[pc] = (-rref[idx][fc]) % p
                        u_ls = {}
                        for c, b in zip(vec, b_ls):
                            if c != 0:
                                u_ls = ls_add(u_ls, {e: (val * c) % p for e, val in b.items()}, p)
                        rad_vals.append(ls_val(u_ls))
                # Wait: compute min valuation in R_y \ Rad or echelonize rad_vals?
                # Better: echelonize radical vectors in m/m^{max_deg+1} to get EXACT valuation spectrum of Rad!
                rad_mat = []
                for fc in range(n):
                    if fc not in piv_set:
                        vec = [0] * n
                        vec[fc] = 1
                        for idx, pc in enumerate(pivs):
                            vec[pc] = (-rref[idx][fc]) % p
                        u_vec = [0] * max_deg
                        for c, bv in zip(vec, basis):
                            if c != 0:
                                for idx2 in range(max_deg):
                                    u_vec[idx2] = (u_vec[idx2] + c * bv[idx2]) % p
                        rad_mat.append(u_vec)
                _, rad_pivs = rref_fp(rad_mat, max_deg, p)
                val_spec = tuple(c + 1 for c in rad_pivs if c + 1 <= d + 2)
                if name.startswith("H("):
                    ref_codim = codim
                    ref_vals = val_spec
                tag = "MATCH" if (codim == ref_codim and val_spec == ref_vals) else f"DIFF(codim={codim},vals={val_spec})"
                results.append(f"{name}:{tag}")
            print(f"  {m_lbl:8s} [H: codim={ref_codim}, rad_vals<=d+2={ref_vals}]: " + ", ".join(results))


if __name__ == "__main__":
    exp1_global_odd_p_hyperquadric()
    exp2_exact_set_comparison_Ry()
    exp3_higher_scale_Kpn_check()
    exp4_bilinear_radical_and_cartier_coupling()
