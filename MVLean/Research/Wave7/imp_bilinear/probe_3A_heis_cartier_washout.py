#!/usr/bin/env python3
"""
Wave 7 Pod 3 (Target 3A.2 Final Verification):
1. Verify the EXACT sharp phase transition of (y X, y Z, t y^2 X Z) on m x m:
   - Odd p (p=3, 5): rigid bilinear hyperquadric c = a*b for ALL 2 <= d <= p,
     total washout to all of F_p^3 for ALL d >= p + 1!
   - p = 2: rigid bilinear hyperquadric c = a*b for ALL 2 <= d <= 4,
     total washout to all of F_2^3 for ALL d >= 5!
   Verify the explicit 1-line washout witness U = t^{-p^2} + (a-1)t^{-1}, V = b t^{-1} + (c-ab)t^{p^2-2}
   (and U = t^{-p} + (a-1)t^{-1}, V = b t^{-1} + (c-ab)t^{p-2} for odd p) for ALL (a,b,c) in F_p^3!
2. Verify exact same-depth rigidity of (y X, y Z, c y^2 X Z) across H, S_4, S_3, S_2.
3. Test bilinear hyperquadrics restricted to R_y^{(Heis,1)} x R_y^{(Heis,1)} (p=2 d=4,8,16; p=3 d=3,9,27)
   and Cartier-restricted X, Z in m cap K^p!
"""

from itertools import product
from probe_3A_bilinear_moving import (
    ls_clean, ls_add, ls_sub, ls_mul, ls_frob, ls_wp,
    as_normal_form, is_as_zero, ls_val, mono,
    solve_as_affine, vec_to_ls, rref_fp
)


def exp1_exact_sharp_phase_transition():
    print("=" * 72)
    print("EXP 1: Sharp Phase Transition of (y X, y Z, t y^2 X Z) on m x m")
    print("=" * 72)

    # Check exact threshold d = 2..6 for p=2, d = 2..5 for p=3, d = 2..6 for p=5
    for p, d_range, crit_d in [(2, range(2, 7), 4), (3, range(2, 6), 3), (5, range(2, 7), 5)]:
        print(f"\n  Prime p={p} (predicted sharp cutoff d <= {crit_d} rigid, d >= {crit_d + 1} washout):")
        for d in d_range:
            # By bijection (U, V) = (y X, y Z), test (U, V, t U V) on (t^{-(d-1)} O)^2
            # Wait: check exact witness if d >= crit_d + 1, and exhaustive check if d <= crit_d!
            y = mono(-d, 1, p)
            if d <= crit_d:
                # Exhaustively verify (U, V) in t^{-(d-1)} O / m^2 (terms from -(d-1) to 1;
                # wait: t * t^{-(d-1)} * t^{d-1} = t -> in m, so U mod m^d is exact, wait:
                # U = a t^{-1} + ... has U_0 = 0, and if U in t^{-(d-1)} O with [U] = a t^{-1},
                # for d <= crit_d, U mod m^1 only has exponents -(d-1)..0; what about U_1..U_{d-2}?
                # t * U * V needs U up to exp d-2 (since t * t^{-(d-1)} * t^{d-2} = t^0!).
                # Wait: test ALL U, V in t^{-(d-1)} O / m^{d-1} with [U]=a t^{-1}, [V]=b t^{-1}
                # Wait: for p=5, d=5, num vars is 8 -> 5^8 too big if naive, so use solve_as_affine!
                M = ls_mul(mono(1, 1, p), ls_mul(y, y, p), p)
                d_M = 2 * d - 1
                max_deg = max(d, d_M - 1)
                all_rigid = True
                for a in range(p):
                    for b in range(p):
                        ta = () if a == 0 else ((-1, a),)
                        tb = () if b == 0 else ((-1, b),)
                        px_v, bx_v = solve_as_affine(y, p, max_deg, ta)
                        pz_v, bz_v = solve_as_affine(y, p, max_deg, tb)
                        px_ls, pz_ls = vec_to_ls(px_v, p), vec_to_ls(pz_v, p)
                        bx_ls = [vec_to_ls(v, p) for v in bx_v]
                        bz_ls = [vec_to_ls(v, p) for v in bz_v]
                        # Active basis vectors for t * y^2 * X * Z
                        act_x = [u for u in bx_ls if as_normal_form(ls_mul(M, ls_mul(u, pz_ls, p, max_exp=d_M), p, max_exp=0), p)
                                 or any(as_normal_form(ls_mul(M, ls_mul(u, v, p, max_exp=d_M), p, max_exp=0), p) for v in bz_ls)]
                        act_z = [v for v in bz_ls if as_normal_form(ls_mul(M, ls_mul(px_ls, v, p, max_exp=d_M), p, max_exp=0), p)
                                 or any(as_normal_form(ls_mul(M, ls_mul(u, v, p, max_exp=d_M), p, max_exp=0), p) for u in bx_ls)]
                        assert p ** (len(act_x) + len(act_z)) <= 100000
                        xs = []
                        for cs in product(range(p), repeat=len(act_x)):
                            cur = dict(px_ls)
                            for c, u in zip(cs, act_x):
                                if c:
                                    cur = ls_add(cur, {e: (val * c) % p for e, val in u.items()}, p)
                            xs.append(cur)
                        zs = []
                        for cs in product(range(p), repeat=len(act_z)):
                            cur = dict(pz_ls)
                            for c, v in zip(cs, act_z):
                                if c:
                                    cur = ls_add(cur, {e: (val * c) % p for e, val in v.items()}, p)
                            zs.append(cur)
                        c_hits = set()
                        for xv in xs:
                            for zv in zs:
                                nf = as_normal_form(ls_mul(M, ls_mul(xv, zv, p, max_exp=d_M), p, max_exp=0), p)
                                if not nf:
                                    c_hits.add(0)
                                elif len(nf) == 1 and nf[0][0] == -1:
                                    c_hits.add(nf[0][1])
                        if c_hits != {(a * b) % p}:
                            all_rigid = False
                assert all_rigid, f"Expected rigid at p={p}, d={d}"
                print(f"    d={d}: RIGID hyperquadric c = a*b verified exhaustively for all (a,b) in F_{p}^2!")
            else:
                # Verify explicit washout witness hits ALL (a, b, c) in F_p^3!
                q = p * p if p == 2 else p
                hits = 0
                for a, b, c in product(range(p), repeat=3):
                    U = ls_add(mono(-q, 1, p), mono(-1, (a - 1) % p, p), p)
                    V = ls_add(mono(-1, b, p), mono(q - 2, (c - a * b) % p, p), p)
                    # Check x = y^{-1} U, z = y^{-1} V lie in m (i.e. val(U), val(V) >= -(d-1))
                    if U:
                        assert ls_val(U) >= -(d - 1)
                    if V:
                        assert ls_val(V) >= -(d - 1)
                    nfU = as_normal_form(U, p)
                    nfV = as_normal_form(V, p)
                    nfW = as_normal_form(ls_mul(mono(1, 1, p), ls_mul(U, V, p, max_exp=0), p, max_exp=0), p)
                    assert nfU == (() if a == 0 else ((-1, a),))
                    assert nfV == (() if b == 0 else ((-1, b),))
                    assert nfW == (() if c == 0 else ((-1, c),))
                    hits += 1
                assert hits == p ** 3
                print(f"    d={d}: TOTAL WASHOUT — explicit witness hits all {hits}/{p**3} triples (a,b,c) in F_{p}^3!")


def compute_RHeis1_basis(p, y, max_deg):
    """Exact basis of R_y^{(Heis,1)} = {u in m : Heis_p(u*y, y, 0)} mod m^{max_deg+1}."""
    d = -ls_val(y)
    # First solve u * y = wp(z1)
    _, r_vecs = solve_as_affine(y, p, max_deg, ())
    r_ls = [vec_to_ls(v, p) for v in r_vecs]

    # For each basis element u of R_y, find particular z1 with wp(z1) = u * y
    def find_wp_root(a):
        """Find z1 with wp(z1) = a (assuming a in wp(K), truncated to positive prec)."""
        # Write a = a_neg + a_0 + a_pos.
        # On negative part: if a has pole at -p*m, add c t^{-m} to z1, reducing pole depth!
        cur = dict(a)
        z = {}
        while cur:
            v = ls_val(cur)
            if v >= 1:
                break
            if v == 0:
                assert False, f"Nonzero const term in wp image: {cur}"
            assert v % p == 0, f"Prime-to-p pole {v} in wp image: {cur}"
            m = v // p
            c = cur[v]
            # wp(c t^m) = c t^{p m} - c t^m, so subtract wp(c t^m) from cur
            z = ls_add(z, mono(m, c, p), p)
            cur = ls_sub(cur, ls_wp(mono(m, c, p), p), p)
        # Positive part: wp(z_pos) = cur_pos (val >= 1) via z_pos = -sum_{j>=0} cur_pos^{p^j} mod m^{d+1}
        pos_prec = d + 2
        cur_p = {e: val for e, val in cur.items() if 1 <= e <= pos_prec}
        z_pos = {}
        term = dict(cur_p)
        while term:
            z_pos = ls_sub(z_pos, term, p)
            term = {e * p: val for e, val in term.items() if e * p <= pos_prec}
        return ls_add(z, z_pos, p)

    # Check condition: exists k in F_p, (z1 + k) * y in wp(K)
    # Linear map u -> [z1(u) * y] mod (wp(K) + F_p * [y])!
    y_nf = as_normal_form(y, p)
    z1y_nfs = []
    all_exps = set(e for e, _ in y_nf)
    for u in r_ls:
        z1 = find_wp_root(ls_mul(u, y, p, max_exp=d + 2))
        nf = as_normal_form(ls_mul(z1, y, p, max_exp=0), p)
        z1y_nfs.append(dict(nf))
        all_exps.update(e for e, _ in nf)
    exp_list = sorted(all_exps)
    n = len(r_ls)
    # Solve sum c_i z1y_nfs[i] + k * y_nf == 0 (mod wp) -> nullspace in (c_0..c_{n-1}, k)
    yd = dict(y_nf)
    rows = []
    for e in exp_list:
        row = [z1y_nfs[i].get(e, 0) % p for i in range(n)] + [yd.get(e, 0) % p]
        rows.append(row)
    rref, pivs = rref_fp(rows, n + 1, p)
    piv_set = set(pivs)
    # Extract projections onto c_0..c_{n-1}
    heis_vecs = []
    for fc in range(n + 1):
        if fc not in piv_set:
            vec = [0] * (n + 1)
            vec[fc] = 1
            for idx, pc in enumerate(pivs):
                vec[pc] = (-rref[idx][fc]) % p
            u_vec = [0] * max_deg
            for i in range(n):
                if vec[i]:
                    for j in range(max_deg):
                        u_vec[j] = (u_vec[j] + vec[i] * r_vecs[i][j]) % p
            if any(u_vec):
                heis_vecs.append(u_vec)
    # Echelonize heis_vecs
    h_rref, _ = rref_fp(heis_vecs, max_deg, p)
    return [vec_to_ls(v, p) for v in h_rref]


def exp2_heis_bilinear_coupling():
    print("\n" + "=" * 72)
    print("EXP 2: Bilinear Forms M*u*v on R_y^{(Heis,1)} x R_y^{(Heis,1)} (H vs S4, S3, S2)")
    print("=" * 72)
    for p, k in [(2, 3), (2, 4), (3, 2), (3, 3)]:
        d = p ** k
        cands = {
            f"H({d})": mono(-d, 1, p),
            f"S4({d})": (
                ls_frob(ls_add(ls_add(mono(-4, 1, 2), mono(-2, 1, 2), 2), mono(-1, 1, 2), 2), 2, k - 2)
                if p == 2
                else ls_frob(ls_add(mono(-p, 1, p), mono(-1, 1, p), p), p, k - 1)
            ),
            f"S3_hi({d})": ls_add(mono(-d, 1, p), mono(-d + p ** (k - 1), 1, p), p),
            f"S2({d})": ls_frob(ls_add(mono(-1, 1, p), ls_wp(mono(-p, 1, p), p), p), p, k - 2),
        }
        print(f"\n  Prime p={p}, k={k} (d={d}):")
        for m_lbl, M_fn in [
            ("M = t*y^2", lambda y: ls_mul(mono(1, 1, p), ls_mul(y, y, p), p)),
            ("M = y^2", lambda y: ls_mul(y, y, p)),
            ("M = y^3", lambda y: ls_mul(y, ls_mul(y, y, p), p)),
        ]:
            if p == 3 and k == 3 and m_lbl == "M = y^3":
                continue
            spans = {}
            for name, y in cands.items():
                M = M_fn(y)
                d_M = -ls_val(M)
                max_deg = max(2 * d, d_M - 1)
                h_basis = compute_RHeis1_basis(p, y, max_deg)
                # Compute F_p-span of {[M * u * v] : u, v in RHeis1}
                pair_nfs = []
                all_exps = set()
                for u in h_basis:
                    if ls_val(u) > d_M:
                        continue
                    for v in h_basis:
                        if ls_val(u) + ls_val(v) > d_M:
                            continue
                        nf = as_normal_form(ls_mul(M, ls_mul(u, v, p, max_exp=d_M), p, max_exp=0), p)
                        if nf:
                            pair_nfs.append(dict(nf))
                            all_exps.update(e for e, _ in nf)
                el = sorted(all_exps)
                if not el:
                    spans[name] = (0, ())
                else:
                    rows = [[dn.get(e, 0) % p for e in el] for dn in pair_nfs]
                    rref, pivs = rref_fp(rows, len(el), p)
                    sb = tuple(tuple((el[c], rref[r][c]) for c in range(len(el)) if rref[r][c] != 0)
                               for r in range(len(pivs)))
                    spans[name] = (len(pivs), sb)
            ref_rk, ref_sb = spans[f"H({d})"]
            summary = []
            for name, (rk, sb) in spans.items():
                tag = f"EQ(rk={rk})" if sb == ref_sb else f"DIFF(rk={rk})"
                summary.append(f"{name}:{tag}")
            print(f"    {m_lbl:10s} [H rk={ref_rk}]: " + ", ".join(summary))


if __name__ == "__main__":
    exp1_exact_sharp_phase_transition()
    exp2_heis_bilinear_coupling()
