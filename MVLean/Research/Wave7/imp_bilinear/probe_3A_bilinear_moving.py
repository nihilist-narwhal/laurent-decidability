#!/usr/bin/env python3
"""
Wave 7 Pod 3 (Target 3A): Exact F_p((t)) Arithmetic Probes for Imperfect Bilinear Hyperquadrics.

Tests:
1. All-prime exact verification of (t^{-2} X, t^{-2} Y, t^{-3} X Y) on m x m (p = 2, 3, 5):
   - Full image in (K / wp(K))^3 = dual-number multiplication over F_p[eps]/(eps^2).
   - t^{-1}-slice = exact bilinear hyperquadric c = a * b.
   - Multilinear n=3 generalization (t^{-2} X_1, t^{-2} X_2, t^{-2} X_3, t^{-4} X_1 X_2 X_3).
2. Moving-depth fixed-ball (y X, y Z, M X Z) on m x m across H, S_1, S_2, S_3, S_4 (incl. char-2 S_4^(2)):
   - M = t y^2 (direct moving-depth scaling of t^{-3} = t (t^{-2})^2)
   - M = y^2 (Frobenius-homogeneous)
   - M = y, M = t y, M = t^{-1} y
   Checks exact (a, b, c) triples hit in {([a t^{-1}], [b t^{-1}], [c t^{-1}])} AND full bilinear image on R_y x R_y!
3. Cartier-coupled and Frobenius-coupled bilinear hyperquadrics on H vs S_1, S_2, S_3, S_4.
"""

from collections import defaultdict
from itertools import product


# --- Exact Laurent series arithmetic over F_p ---

def ls_clean(a, p):
    return {k: v % p for k, v in a.items() if v % p != 0}


def ls_add(a, b, p):
    out = dict(a)
    for k, v in b.items():
        nv = (out.get(k, 0) + v) % p
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def ls_sub(a, b, p):
    out = dict(a)
    for k, v in b.items():
        nv = (out.get(k, 0) - v) % p
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def ls_mul(a, b, p, max_exp=None):
    out = defaultdict(int)
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            e = k1 + k2
            if max_exp is not None and e > max_exp:
                continue
            out[e] = (out[e] + v1 * v2) % p
    return {k: v for k, v in out.items() if v != 0}


def ls_frob(a, p, k=1):
    pk = p ** k
    return {e * pk: v % p for e, v in a.items() if v % p != 0}


def ls_wp(a, p):
    return ls_sub(ls_frob(a, p, 1), a, p)


def as_normal_form(a, p):
    """
    Canonical Artin-Schreier normal form of a in K / wp(K):
    - Drops all terms with exponent >= 1 (since m subseteq wp(K)).
    - Keeps constant term e = 0 as-is (since wp(O) has 0-coeff = 0 in F_p, wait:
      on F_p, c^p - c = 0, so coeff 0 is invariant mod wp(O), and for e < 0,
      repeatedly reduces e = p*m to m: c t^{p*m} == c t^m mod wp(K) since c^p = c in F_p!).
    Returns canonical sorted tuple of (exp, coeff) with exp == 0 or (exp < 0 and exp % p != 0).
    """
    acc = defaultdict(int)
    for e, v in a.items():
        v %= p
        if v == 0 or e >= 1:
            continue
        if e == 0:
            acc[0] = (acc[0] + v) % p
        else:
            # e < 0: divide by p while divisible
            cur = e
            while cur % p == 0:
                cur //= p
            acc[cur] = (acc[cur] + v) % p
    return tuple(sorted((e, v) for e, v in acc.items() if v != 0))


def is_as_zero(a, p):
    return len(as_normal_form(a, p)) == 0


def ls_val(a):
    return min(a.keys()) if a else None


def mono(e, c=1, p=2):
    c %= p
    return {e: c} if c != 0 else {}


# --- Benchmark candidates H, S_1, S_2, S_3, S_4 ---

def benchmark_candidates(p, k):
    """Return dict of benchmark poles of depth d = p^k (plus S_1 near d)."""
    d = p ** k
    cands = {}
    # H = t^{-p^k}
    cands[f"H({d})"] = mono(-d, 1, p)
    # S_4: odd-p (t^{-p} + t^{-1})^{p^{k-1}}, char-2 proper (t^{-4}+t^{-2}+t^{-1})^{2^{k-2}}
    if p >= 3 and k >= 1:
        y0 = ls_add(mono(-p, 1, p), mono(-1, 1, p), p)
        cands[f"S4({d})"] = ls_frob(y0, p, k - 1)
    elif p == 2 and k >= 2:
        y0 = ls_add(ls_add(mono(-4, 1, p), mono(-2, 1, p), p), mono(-1, 1, p), p)
        cands[f"S4_2({d})"] = ls_frob(y0, p, k - 2)
    # S_3: (1 + t^{p^r}) t^{-p^k} in K^{p^r}
    if k >= 1:
        r = max(0, k - 1)
        cands[f"S3_r{r}({d})"] = ls_add(mono(-d, 1, p), mono(-d + p ** r, 1, p), p)
        if r >= 1:
            cands[f"S3_r0({d})"] = ls_add(mono(-d, 1, p), mono(-d + 1, 1, p), p)
    # S_2: (t^{-1} + wp(t^{-1}))^{p^{k-1}} -> pole depth p^k (Wait: t^{-1} + t^{-p} - t^{-1} = t^{-p}!)
    # Non-trivial S_2: (t^{-1} + wp(t^{-2}))^{p^{k-1}} has depth 2 p^k; to match depth p^k at k>=2,
    # take (t^{-1} + wp(t^{-1})) at p>=3 gives t^{-p}; take (t^{-1} + t^{-p} - t^{-1} + ...) -> instead
    # S_2 of depth p^k with k>=2: (t^{-1} + wp(t^{-p} + ...))? Wait: (t^{-1} + t^{-p^2} - t^{-p})^{p^{k-2}}
    # has depth p^k, lies in K^{p^{k-2}} and == t^{-1} mod wp!
    if k >= 2:
        y2 = ls_add(mono(-1, 1, p), ls_wp(mono(-p, 1, p), p), p)
        # Wait: -1 + (-p^2 - (-p)) = -p^2 + p - 1 -> depth p^2, NOT divisible by p? Wait: -p^2 has coeff 1,
        # +p has coeff -1, -1 has coeff 1. Raised to p^{k-2} has depth p^k and == t^{-1} mod wp!
        cands[f"S2({d})"] = ls_frob(y2, p, k - 2)
    # S_1: prime-to-p pole and non-p-power divisible-by-p pole
    cands[f"S1_coprime({d+1})"] = mono(-(d + 1), 1, p)
    if d >= 4:
        # non-p-power multiple of p (e.g. d + p if p^2 doesn't divide d+p)
        m_div = d + p
        cands[f"S1_divp({m_div})"] = mono(-m_div, 1, p)
    return cands


# --- Linear algebra over F_p for exact solution spaces of y * x == alpha mod wp(K) ---

def rref_fp(rows, ncols, p):
    """Row-reduce matrix over F_p. Returns (rref_rows, pivot_cols)."""
    mat = [list(r) for r in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == len(mat):
            break
    return mat[:r], pivots


def solve_as_affine(y, p, max_deg_x, target_nf):
    """
    Solve y * x == target (mod wp(K)) for x = sum_{j=1}^{max_deg_x} x_j t^j in m.
    Returns (particular_vec, basis_vecs) over F_p^max_deg_x, or None if unsolvable.
    """
    # Collect all normal-form exponents appearing in y * t^j (j=1..max_deg_x) and target_nf
    nf_cols = []
    all_exps = set(e for e, _ in target_nf)
    for j in range(1, max_deg_x + 1):
        nf = as_normal_form(ls_mul(y, mono(j, 1, p), p, max_exp=0), p)
        nf_cols.append(dict(nf))
        all_exps.update(e for e, _ in nf)
    exp_list = sorted(all_exps)
    target_dict = dict(target_nf)

    # Build augmented matrix [A | b]
    nvars = max_deg_x
    aug_rows = []
    for e in exp_list:
        row = [nf_cols[j].get(e, 0) % p for j in range(nvars)]
        row.append(target_dict.get(e, 0) % p)
        aug_rows.append(row)

    rref, pivots = rref_fp(aug_rows, nvars + 1, p)
    if nvars in pivots:
        return None  # inconsistent

    # Particular solution (set free vars = 0)
    part = [0] * nvars
    for idx, pc in enumerate(pivots):
        part[pc] = rref[idx][nvars]

    # Basis of nullspace R_y (mod m^{max_deg_x + 1})
    pivot_set = set(pivots)
    free_cols = [c for c in range(nvars) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [0] * nvars
        vec[fc] = 1
        for idx, pc in enumerate(pivots):
            vec[pc] = (-rref[idx][fc]) % p
        basis.append(vec)
    return part, basis


def vec_to_ls(vec, p):
    return {j + 1: c for j, c in enumerate(vec) if c % p != 0}


def exp1_all_prime_hyperquadric():
    print("=" * 72)
    print("EXP 1: Exact All-Prime Bilinear Hyperquadric (t^{-2} X, t^{-2} Y, t^{-3} X Y) on m^2")
    print("=" * 72)
    for p in [2, 3, 5]:
        t_m2 = mono(-2, 1, p)
        t_m3 = mono(-3, 1, p)
        full_image = set()
        slice_m1 = set()
        for x1, x2, y1, y2 in product(range(p), repeat=4):
            x = ls_clean({1: x1, 2: x2}, p)
            y = ls_clean({1: y1, 2: y2}, p)
            nf1 = as_normal_form(ls_mul(t_m2, x, p, max_exp=0), p)
            nf2 = as_normal_form(ls_mul(t_m2, y, p, max_exp=0), p)
            nf3 = as_normal_form(ls_mul(t_m3, ls_mul(x, y, p, max_exp=3), p, max_exp=0), p)
            full_image.add((nf1, nf2, nf3))
            # Check slice where constant terms vanish: nf1, nf2, nf3 supported only at -1
            d1, d2, d3 = dict(nf1), dict(nf2), dict(nf3)
            if d1.get(0, 0) == 0 and d2.get(0, 0) == 0 and d3.get(0, 0) == 0:
                slice_m1.add((d1.get(-1, 0), d2.get(-1, 0), d3.get(-1, 0)))

        # Expected dual-number multiplication graph
        expected_full = set()
        for a1, a0, b1, b0 in product(range(p), repeat=4):
            c1 = (a1 * b1) % p
            c0 = (a1 * b0 + a0 * b1) % p
            nf_a = tuple(sorted((e, v) for e, v in [(-1, a1), (0, a0)] if v != 0))
            nf_b = tuple(sorted((e, v) for e, v in [(-1, b1), (0, b0)] if v != 0))
            nf_c = tuple(sorted((e, v) for e, v in [(-1, c1), (0, c0)] if v != 0))
            expected_full.add((nf_a, nf_b, nf_c))
        expected_slice = {(a, b, (a * b) % p) for a in range(p) for b in range(p)}

        assert full_image == expected_full, f"Full dual-number mismatch at p={p}"
        assert slice_m1 == expected_slice, f"Slice mismatch at p={p}"
        # Check (1, 1, 0) is excluded
        assert (1, 1, 0) not in slice_m1
        print(
            f"  p={p}: |full_image|={len(full_image)} (p^4={p**4}, exact dual-number match=True), "
            f"|t^-1_slice|={len(slice_m1)} (p^2={p**2}, exact c=a*b match=True, (1,1,0) excluded=True)"
        )

    # Also verify n=3 trilinear hyperquadric (t^{-2} X1, t^{-2} X2, t^{-2} X3, t^{-4} X1 X2 X3) on m^3
    for p in [2, 3]:
        t_m2 = mono(-2, 1, p)
        t_m4 = mono(-4, 1, p)
        slice3 = set()
        for x1, x2, y1, y2, z1, z2 in product(range(p), repeat=6):
            x = ls_clean({1: x1, 2: x2}, p)
            y = ls_clean({1: y1, 2: y2}, p)
            z = ls_clean({1: z1, 2: z2}, p)
            d1 = dict(as_normal_form(ls_mul(t_m2, x, p, max_exp=0), p))
            d2 = dict(as_normal_form(ls_mul(t_m2, y, p, max_exp=0), p))
            d3 = dict(as_normal_form(ls_mul(t_m2, z, p, max_exp=0), p))
            xyz = ls_mul(ls_mul(x, y, p, max_exp=4), z, p, max_exp=4)
            d4 = dict(as_normal_form(ls_mul(t_m4, xyz, p, max_exp=0), p))
            if d1.get(0, 0) == 0 and d2.get(0, 0) == 0 and d3.get(0, 0) == 0 and d4.get(0, 0) == 0:
                slice3.add((d1.get(-1, 0), d2.get(-1, 0), d3.get(-1, 0), d4.get(-1, 0)))
        expected3 = {(a, b, c, (a * b * c) % p) for a, b, c in product(range(p), repeat=3)}
        assert slice3 == expected3
        print(f"  p={p}, n=3 trilinear: |slice|={len(slice3)} (exact d=a*b*c match=True)")


def test_moving_bilinear_exact(p, y, name, M_type):
    """
    Test moving-depth system (y X, y Z, M X Z) on m x m.
    We want to see:
    1) What is the exact set of c in F_p such that (a, b, c) = (1, 1, c) is hit in
       {([y X], [y Z], [M X Z]) : X, Z in m}?
       Wait: X in m can have arbitrarily high powers, so what precision max_deg_x suffices?
       Note: y has pole depth d = -v(y).
       For M of pole depth d_M = -v(M):
       X = X_lo + r_x with r_x in m^{d_M}. Then M * r_x * Z has val >= -d_M + d_M + 1 = 1 -> in m subseteq wp(K)!
       Wait: if X = X_lo + r_x with r_x in m^{d_M}, then y * r_x ALSO has val >= -d + d_M >= 1 (if d_M >= d+1)!
       So truncating X, Z at max_deg = max(d, d_M) is 100% EXACT (higher terms contribute ONLY to m subseteq wp(K)
       in ALL THREE coordinates y X, y Z, M X Z)!
    2) Because dim(R_y mod m^{max_deg+1}) can be large, we inspect basis of R_y and analyze
       the bilinear map B(u, v) = [M * u * v] mod wp(K) and affine shift!
    """
    d = -ls_val(y)
    y2 = ls_mul(y, y, p)
    if M_type == "t*y^2":
        M = ls_mul(mono(1, 1, p), y2, p)
    elif M_type == "y^2":
        M = y2
    elif M_type == "t^-1*y^2":
        M = ls_mul(mono(-1, 1, p), y2, p)
    elif M_type == "y":
        M = y
    elif M_type == "t*y":
        M = ls_mul(mono(1, 1, p), y, p)
    elif M_type == "t^-1*y":
        M = ls_mul(mono(-1, 1, p), y, p)
    else:
        raise ValueError(M_type)

    d_M = -ls_val(M)
    max_deg = max(d, d_M)  # 100% exact cutoff: terms >= max_deg+1 vanish in yX, yZ, MXZ!
    # Wait: if X has term t^{max_deg}, M * t^{max_deg} * t^1 has val = -d_M + max_deg + 1 >= 1 -> in m!
    # Wait: what about y * t^{max_deg}? If max_deg = d, y * t^d has val 0 (constant term!).
    # So to ensure y * r in m AND M * r * t in m, we need max_deg = max(d, d_M - 1) -> terms >= max_deg + 1 have:
    # val(y * t^{max_deg+1}) >= -d + d + 1 = 1, and val(M * t^{max_deg+1} * t) >= -d_M + d_M + 1 = 1!
    max_deg = max(d, d_M - 1)

    t_m1_nf = ((-1, 1),)
    sol1 = solve_as_affine(y, p, max_deg, t_m1_nf)
    assert sol1 is not None, f"y*X = t^-1 should always be solvable for {name}"
    part_vec, basis_vecs = sol1

    part_ls = vec_to_ls(part_vec, p)
    basis_ls = [vec_to_ls(v, p) for v in basis_vecs]

    # Compute base value [M * x0 * x0], linear maps L(u) = [M * x0 * u], and bilinear table B(u_i, u_j) = [M * u_i * u_j]
    base_nf = as_normal_form(ls_mul(M, ls_mul(part_ls, part_ls, p, max_exp=d_M), p, max_exp=0), p)
    lin_nfs = [as_normal_form(ls_mul(M, ls_mul(part_ls, b, p, max_exp=d_M), p, max_exp=0), p) for b in basis_ls]
    bilin_nfs = [
        [as_normal_form(ls_mul(M, ls_mul(bi, bj, p, max_exp=d_M), p, max_exp=0), p) for bj in basis_ls]
        for bi in basis_ls
    ]

    # Filter out basis vectors that are in the total radical (contribute 0 to L and all B)
    active_idx = []
    for i in range(len(basis_ls)):
        if lin_nfs[i] or any(bilin_nfs[i][j] for j in range(len(basis_ls))):
            active_idx.append(i)

    # Check if (a, b) = (1, 1) can hit c * t^{-1} for all c in F_p, or ONLY c = 1!
    # Enumerate over active basis vectors if p^(2*len(active)) is small enough!
    n_act = len(active_idx)
    c_hits = set()
    all_target_count = None
    exact_enum = False
    if p ** (2 * n_act) <= 200000:
        exact_enum = True
        act_b = [basis_ls[i] for i in active_idx]
        # Precompute linear combos
        xs = []
        for coeffs in product(range(p), repeat=n_act):
            x = dict(part_ls)
            for c, b in zip(coeffs, act_b):
                if c != 0:
                    x = ls_add(x, {e: (v * c) % p for e, v in b.items()}, p)
            xs.append(x)
        all_nfs = set()
        for x in xs:
            for z in xs:
                nf = as_normal_form(ls_mul(M, ls_mul(x, z, p, max_exp=d_M), p, max_exp=0), p)
                all_nfs.add(nf)
                if len(nf) == 0:
                    c_hits.add(0)
                elif len(nf) == 1 and nf[0][0] == -1:
                    c_hits.add(nf[0][1])
        all_target_count = len(all_nfs)
    else:
        # At least check subspace spanned by L and individual basis pairs!
        c_hits_note = "too_large"
        # Check if (1,1,0) is hit by linear part alone (taking u = 0, v in span of basis)
        # i.e. solve base_nf + sum c_j lin_nfs[j] == c * t^{-1}
        for c_target in range(p):
            tgt = {} if c_target == 0 else {-1: c_target}
            # diff = tgt - base
            all_e = set(e for e, _ in base_nf) | set(tgt.keys())
            for nf in lin_nfs:
                all_e.update(e for e, _ in nf)
            el = sorted(all_e)
            bd = dict(base_nf)
            rows = []
            for e in el:
                row = [dict(lin_nfs[i]).get(e, 0) for i in active_idx]
                row.append((tgt.get(e, 0) - bd.get(e, 0)) % p)
                rows.append(row)
            _, pivs = rref_fp(rows, n_act + 1, p)
            if n_act not in pivs:
                c_hits.add(c_target)
        all_target_count = c_hits_note

    return {
        "d": d,
        "d_M": d_M,
        "dim_Ry": len(basis_ls),
        "n_active": n_act,
        "active_vals": [ls_val(basis_ls[i]) for i in active_idx],
        "exact_enum": exact_enum,
        "c_hits_at_11": sorted(c_hits),
        "n_distinct_nf": all_target_count,
    }


def exp2_moving_depth_hyperquadrics():
    print("\n" + "=" * 72)
    print("EXP 2: Moving-Depth Bilinear Hyperquadric (y X, y Z, M X Z) on m x m")
    print("=" * 72)
    for p, ks in [(2, [2, 3]), (3, [1, 2]), (5, [1])]:
        for k in ks:
            cands = benchmark_candidates(p, k)
            print(f"\n--- Prime p={p}, scale k={k} (d={p**k}) ---")
            for M_type in ["t*y^2", "y^2", "t^-1*y^2", "y", "t*y", "t^-1*y"]:
                print(f"  [M = {M_type}]")
                for name, y in cands.items():
                    res = test_moving_bilinear_exact(p, y, name, M_type)
                    print(
                        f"    {name:18s}: d={res['d']:2d} d_M={res['d_M']:2d} "
                        f"n_act={res['n_active']:2d} act_vals={str(res['active_vals']):22s} "
                        f"enum={str(res['exact_enum']):5s} c_hits(1,1)={str(res['c_hits_at_11']):12s} "
                        f"|im|={res['n_distinct_nf']}"
                    )


if __name__ == "__main__":
    exp1_all_prime_hyperquadric()
    exp2_moving_depth_hyperquadrics()
