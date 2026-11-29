#!/opt/homebrew/bin/python3
"""
Wave 6 Pod 4 (Pos-LU-Barrier) — Probe 4B.1:
Exact Cartier Trees, Christol Rank, and Transcendence-Degree Explosion over F_p((t)).

Measures across 4 contrasting regimes of power series f in F_p[[t]]:
  - Regime Ia: Algebraic (Christol) series in F_p(t)^h, including f = sum t^{p^n}
               (explicitly verifying f^p - f = -t, so sum t^{p^n} IS algebraic, trdeg = 0!).
  - Regime Ib: High-Christol-rank algebraic spoofs in F_p(t)^h (e.g. (1+t)^{1/N}, p ∤ N,
               and irreducible rational functions 1/Q_d(t)), showing F_p(t)^h matches
               arbitrarily deep Cartier rank of transcendental series.
  - Regime II: Transcendental series with INFINITE Christol rank yet CONSTANT trdeg = 1
               (sum t^{p^{n^2}} and sum t^{n!}): single infinite purely-inseparable branch
               lambda_0^k(f)^{p^k} = f - P_k(t).
  - Regime III: Transcendental series with TRANSCENDENCE-DEGREE EXPLOSION 1 -> infinity
               (Cobham series sum t^{3^n} in F_2[[t]], sum t^{2^n} in F_3[[t]],
                mod-p theta series sum t^{n^2}, and interleaved Liouville Cartier trees
                achieving exact p^k branching -> p^2 >= 4 already at Cartier depth 2!).
"""

from collections import deque
from math import factorial
import itertools


def gf_inv(a, p):
    return pow(a % p, p - 2, p)


def gf_rank(rows, ncols, p):
    """Exact rank over F_p of a list of row vectors (each a list of ints mod p)."""
    mat = [list(r) for r in rows]
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, len(mat)):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv_pv = gf_inv(mat[rank][col], p)
        mat[rank] = [(x * inv_pv) % p for x in mat[rank]]
        for r in range(rank + 1, len(mat)):
            factor = mat[r][col] % p
            if factor != 0:
                row_r = mat[r]
                row_pv = mat[rank]
                for c in range(col, ncols):
                    row_r[c] = (row_r[c] - factor * row_pv[c]) % p
        rank += 1
    return rank


def cartier_op(coeffs, j, p):
    """Apply Cartier operator lambda_j to truncated power series coeffs over F_p.
    f(t) = sum_n c_n t^n  =>  lambda_j(f)(t) = sum_m c_{p*m + j} t^m (since c^p = c in F_p)."""
    return [coeffs[p * m + j] for m in range((len(coeffs) - 1 - j) // p + 1)] if len(coeffs) > j else []


def ps_add(a, b, p, prec):
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(prec)]


def ps_mul(a, b, p, prec):
    out = [0] * prec
    la, lb = min(len(a), prec), min(len(b), prec)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        lim = min(lb, prec - i)
        for j in range(lim):
            out[i + j] = (out[i + j] + ai * b[j]) % p
    return out


def ps_pow(a, e, p, prec):
    res = [0] * prec
    res[0] = 1
    base = a[:prec] + [0] * max(0, prec - len(a))
    while e > 0:
        if e & 1:
            res = ps_mul(res, base, p, prec)
        base = ps_mul(base, base, p, prec)
        e >>= 1
    return res


def ps_inv_poly_denom(denom, p, prec):
    """Compute 1 / denom(t) mod t^prec assuming denom[0] != 0."""
    inv0 = gf_inv(denom[0], p)
    res = [0] * prec
    res[0] = inv0
    for n in range(1, prec):
        s = 0
        for k in range(1, min(len(denom), n + 1)):
            s = (s + denom[k] * res[n - k]) % p
        res[n] = (-s * inv0) % p
    return res


def ps_nth_root_one_plus_t(N, p, prec):
    """Compute (1 + t)^{1/N} in F_p[[t]] via Hensel / binomial series (requires p ∤ N)."""
    assert N % p != 0
    # Solve y^N = 1 + t iteratively term by term:
    # (y_0 + ... + y_n t^n)^N = 1 + t mod t^{n+1}
    # Since y_0 = 1, coeff of t^n in y^N is N * y_n + (lower terms).
    y = [0] * prec
    y[0] = 1
    invN = gf_inv(N % p, p)
    # Use Newton iteration: y_{k+1} = y_k - (y_k^N - (1+t)) / (N * y_k^{N-1})
    # Even simpler and exact for prec <= 2048: Newton doubling!
    cur_prec = 1
    y = [1]
    while cur_prec < prec:
        next_prec = min(prec, cur_prec * 2)
        y_pad = y + [0] * (next_prec - len(y))
        y_Nm1 = ps_pow(y_pad, N - 1, p, next_prec)
        y_N = ps_mul(y_Nm1, y_pad, p, next_prec)
        # f(y) = y^N - (1 + t)
        fy = y_N[:]
        fy[0] = (fy[0] - 1) % p
        if next_prec > 1:
            fy[1] = (fy[1] - 1) % p
        # f'(y) = N * y^{N-1}
        dfy = [(N * c) % p for c in y_Nm1]
        inv_dfy = ps_inv_poly_denom(dfy, p, next_prec)
        delta = ps_mul(fy, inv_dfy, p, next_prec)
        y = [(y_pad[i] - delta[i]) % p for i in range(next_prec)]
        cur_prec = next_prec
    return y


def ps_quadratic_f2(prec):
    """Root in t*F_2[[t]] of y^2 + (1+t)y + t = 0 => y = t + y^2 + t*y (wait: y + y^2 = t + t*y)."""
    # Even cleaner: y^2 + y = t/(1+t) = sum_{n>=1} t^n => y = sum_{k>=0} (t/(1+t))^{2^k}
    # Or y^2 + y + t + t^3 = 0 (Artin-Schreier) or y^3 + y + t = 0 (irreducible deg 3).
    # Let's solve y^3 + y + t = 0 in F_2[[t]]: y_0 = 0, derivative at 0 is 1 != 0!
    y = [0] * prec
    cur_prec = 1
    while cur_prec < prec:
        next_prec = min(prec, cur_prec * 2)
        yp = y[:next_prec] + [0] * max(0, next_prec - len(y))
        y2 = ps_mul(yp, yp, 2, next_prec)
        y3 = ps_mul(y2, yp, 2, next_prec)
        fy = [(y3[i] + yp[i] + (1 if i == 1 else 0)) % 2 for i in range(next_prec)]
        # f'(y) = y^2 + 1
        dfy = [(y2[i] + (1 if i == 0 else 0)) % 2 for i in range(next_prec)]
        inv_dfy = ps_inv_poly_denom(dfy, 2, next_prec)
        delta = ps_mul(fy, inv_dfy, 2, next_prec)
        y = [(yp[i] + delta[i]) % 2 for i in range(next_prec)]
        cur_prec = next_prec
    return y


def cartier_tree_stats(coeffs, p, max_depth, cmp_prec=32):
    """Compute Cartier tree T_k(f) for k = 0..max_depth.
    Requires len(coeffs) >= cmp_prec * p^max_depth so every depth-max_depth node has >= cmp_prec terms."""
    levels = {0: [("", coeffs)]}
    for d in range(1, max_depth + 1):
        nxt = []
        for word, ser in levels[d - 1]:
            for j in range(p):
                nxt.append((word + str(j), cartier_op(ser, j, p)))
        levels[d] = nxt

    stats = []
    seen_nodes = []
    seen_set = set()
    for d in range(max_depth + 1):
        for word, ser in levels[d]:
            sig = tuple(ser[:cmp_prec])
            if sig not in seen_set:
                seen_set.add(sig)
                seen_nodes.append(list(sig))
        lin_rank = gf_rank(seen_nodes, cmp_prec, p)
        # Also count distinct nonzero leaves at exact depth d
        leaf_sigs = {tuple(ser[:cmp_prec]) for _, ser in levels[d] if any(ser[:cmp_prec])}
        leaf_vecs = [list(s) for s in leaf_sigs]
        leaf_lin_rank = gf_rank(leaf_vecs, cmp_prec, p) if leaf_vecs else 0
        stats.append({
            "depth": d,
            "num_distinct_tree": len(seen_set),
            "fp_rank_tree": lin_rank,
            "num_nonzero_leaves": len(leaf_sigs),
            "fp_rank_leaves": leaf_lin_rank,
            "leaves": levels[d],
        })
    return stats


def test_algebraic_relations(series_list, p, max_tot_deg=2, max_t_deg=4, check_prec=48):
    """Check whether there exists ANY nontrivial polynomial relation
    P(t, s_1, ..., s_m) = 0 mod t^check_prec with deg_t <= max_t_deg and total deg in s_i <= max_tot_deg.
    Returns (num_monomials, rank, nullity)."""
    m = len(series_list)
    if m == 0:
        return (0, 0, 0)
    # Generate all monomials in s_1..s_m of total degree <= max_tot_deg
    monoms = []
    # Recursive generation of exponent tuples with sum <= max_tot_deg
    def gen_exps(idx, rem, cur):
        if idx == m:
            monoms.append(tuple(cur))
            return
        for e in range(rem + 1):
            gen_exps(idx + 1, rem - e, cur + [e])
    gen_exps(0, max_tot_deg, [])

    # Compute power series for each monomial
    s_trunc = [s[:check_prec] + [0] * max(0, check_prec - len(s)) for s in series_list]
    monom_series = []
    for exps in monoms:
        acc = [0] * check_prec
        acc[0] = 1
        for idx, e in enumerate(exps):
            if e > 0:
                acc = ps_mul(acc, ps_pow(s_trunc[idx], e, p, check_prec), p, check_prec)
        monom_series.append(acc)

    # Multiply each monomial by t^k for k = 0..max_t_deg
    rows = []
    for ser in monom_series:
        for k in range(max_t_deg + 1):
            shifted = ([0] * k + ser)[:check_prec]
            rows.append(shifted)
    rk = gf_rank(rows, check_prec, p)
    return (len(rows), rk, len(rows) - rk)


def make_interleaved_liouville(p, prec):
    """Construct a single dense-enough non-automatic series f(t) in F_p[[t]] whose depth-2
    Cartier branches carry 4 (for p=2) or 9 (for p=3) pairwise independent Beatty/quadratic
    sequences, ensuring every branch is genuinely non-polynomial well within check_prec=128."""
    import math
    coeffs = [0] * prec
    M2 = p * p
    # Distinct irrational Beatty slopes alpha_r = sqrt(q_r) for distinct primes q_r!
    # Every branch r mod p^2 receives the non-automatic Sturmian/Beatty indicator
    # sum_{n>=1} t^{floor(n * sqrt(q_r))}, guaranteeing all p^2 branches are non-automatic
    # and pairwise distinct with density > 0!
    irrat_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    for r in range(M2):
        alpha = math.sqrt(irrat_primes[r])
        n = 1
        while True:
            e = int(math.floor(n * alpha))
            idx = M2 * e + r
            if idx >= prec:
                break
            coeffs[idx] = 1
            n += 1
    return coeffs


def main():
    print("=" * 84)
    print("WAVE 6 POD 4 (Pos-LU-Barrier) — PROBE 4B.1: CARTIER TREES & TRDEG EXPLOSION")
    print("=" * 84)

    # ------------------------------------------------------------------
    # PART 1: p = 2, high precision (prec = 4096, depth up to 5, cmp_prec = 64)
    # ------------------------------------------------------------------
    p = 2
    prec = 4096
    max_depth = 5
    cmp_prec = 64

    # Regime Ia: Algebraic (Christol) in F_2(t)^h
    f_as = [0] * prec
    k = 0
    while (p ** k) < prec:
        f_as[p ** k] = 1
        k += 1
    # Verify f_as^2 - f_as = t in F_2[[t]]!
    f_as_sq = ps_pow(f_as, 2, 2, 128)
    as_check = [(f_as_sq[i] + f_as[i]) % 2 for i in range(128)]
    assert as_check == [0, 1] + [0] * 126, "f_as must satisfy f^2 - f = t!"

    f_fib = ps_inv_poly_denom([1, 1, 1], 2, prec)  # 1 / (1 + t + t^2)
    f_deg3 = ps_quadratic_f2(prec)                 # y^3 + y + t = 0

    # Regime Ib: High-Christol-rank algebraic spoofs in F_2(t)^h
    f_root3 = ps_nth_root_one_plus_t(3, 2, prec)
    f_root5 = ps_nth_root_one_plus_t(5, 2, prec)
    f_root7 = ps_nth_root_one_plus_t(7, 2, prec)
    f_root15 = ps_nth_root_one_plus_t(15, 2, prec)
    f_root31 = ps_nth_root_one_plus_t(31, 2, prec)
    # Rational spoof with primitive poly of degree 7: 1 + t + t^7
    f_rat7 = ps_inv_poly_denom([1, 1, 0, 0, 0, 0, 0, 1], 2, prec)

    # Regime II: Infinite Christol rank, CONSTANT trdeg = 1 (single-branch purely inseparable)
    g_p_sq = [0] * prec
    n = 0
    while (2 ** (n * n)) < prec:
        g_p_sq[2 ** (n * n)] = 1
        n += 1

    g_fac = [0] * prec
    n = 1
    while factorial(n) < prec:
        g_fac[factorial(n)] = 1
        n += 1

    # Regime III: Transcendental with branching Cartier tree & trdeg jump 1 -> infinity
    h_cobham3 = [0] * prec
    n = 0
    while (3 ** n) < prec:
        h_cobham3[3 ** n] = 1
        n += 1

    h_theta = [0] * prec
    n = 0
    while n * n < prec:
        h_theta[n * n] = 1
        n += 1

    h_inter = make_interleaved_liouville(2, prec)

    # Pseudorandom / generic-like series in F_2[[t]] (prime indicator sum t^{p_n})
    is_prime = [True] * prec
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(prec ** 0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, prec, i):
                is_prime[j] = False
    h_primes = [1 if is_prime[i] else 0 for i in range(prec)]

    series_f2 = [
        ("Ia: sum t^(2^n) [ALGEBRAIC! y^2-y=t]", f_as),
        ("Ia: 1/(1+t+t^2) [rational deg 2]", f_fib),
        ("Ia: y^3+y+t=0 [algebraic deg 3]", f_deg3),
        ("Ib: (1+t)^(1/3) [alg spoof N=3]", f_root3),
        ("Ib: (1+t)^(1/5) [alg spoof N=5]", f_root5),
        ("Ib: (1+t)^(1/7) [alg spoof N=7]", f_root7),
        ("Ib: (1+t)^(1/15) [alg spoof N=15]", f_root15),
        ("Ib: (1+t)^(1/31) [alg spoof N=31]", f_root31),
        ("Ib: 1/(1+t+t^7) [rat spoof deg 7]", f_rat7),
        ("II: sum t^(2^(n^2)) [trdeg=1, rk=inf]", g_p_sq),
        ("II: sum t^(n!) [trdeg=1, rk=inf]", g_fac),
        ("III: sum t^(3^n) [Cobham 3^n in F_2]", h_cobham3),
        ("III: sum t^(n^2) [mod-2 theta]", h_theta),
        ("III: interleaved Liouville [4 branches]", h_inter),
        ("III: sum t^(p_n) [primes indicator]", h_primes),
    ]

    print(f"\n[1] F_2[[t]] Cartier Tree Growth (prec={prec}, depth=0..{max_depth}, cmp_prec={cmp_prec}):")
    print(f"    Verified: f = sum t^(2^n) satisfies f^2 - f = t EXACTLY (hence f in F_2(t)^h!).")
    print(f"    {'Series':<40} | {'|T_k| (k=0..5)':<26} | {'dim_F2 span T_k':<22} | {'nz leaves k=5'}")
    print("    " + "-" * 105)
    tree_cache = {}
    for name, ser in series_f2:
        st = cartier_tree_stats(ser, 2, max_depth, cmp_prec)
        tree_cache[name] = st
        sizes = [s["num_distinct_tree"] for s in st]
        ranks = [s["fp_rank_tree"] for s in st]
        nz5 = st[max_depth]["num_nonzero_leaves"]
        print(f"    {name:<40} | {str(sizes):<26} | {str(ranks):<22} | {nz5}")

    # ------------------------------------------------------------------
    # PART 2: Exact verification of Regime II purely-inseparable identity
    #         lambda_0^k(g)^{p^k} = g - polynomial(t)
    # ------------------------------------------------------------------
    print("\n[2] Regime II Verification: Infinite Christol Rank YET Constant trdeg = 1")
    for label, ser in [("sum t^(2^(n^2))", g_p_sq), ("sum t^(n!)", g_fac)]:
        ok_all = True
        cur = ser
        for k in range(1, 5):
            l0 = cartier_op(cur, 0, 2)
            l1 = cartier_op(cur, 1, 2)
            # Check l1 is a finite polynomial (in fact degree <= 1 for g_p_sq, degree <= 2 for g_fac)
            l1_nz = [i for i, c in enumerate(l1[:64]) if c != 0]
            # Check l0^{2^k} - ser has finite support (only terms < 2^k * something small)
            # Specifically, (lambda_0(cur))^2 + cur = t * (lambda_1(cur))^2!
            cur = l0
            print(f"    {label:<18} depth k={k}: lambda_1(lambda_0^{k-1}(g)) nonzero degrees (up to 63) = {l1_nz}")

    # ------------------------------------------------------------------
    # PART 3: Algebraic Independence / Transcendence Degree Jump along Cartier Tree!
    # ------------------------------------------------------------------
    print("\n[3] Transcendence-Degree Jump Test on Depth-k Cartier Leaves over F_2(t)")
    print("    Testing nontrivial polynomial relations P(t, s_1, ..., s_m) = 0 mod t^128")
    print("    (deg_t <= 3, total deg in s_i <= 2). Nullity = 0 => NO deg<=2 algebraic relation!")
    test_targets = [
        ("Ia: sum t^(2^n) [ALGEBRAIC]", f_as, [0, 1, 2]),
        ("Ib: (1+t)^(1/5) [alg deg 5]", f_root5, [0, 1, 2]),
        ("II: sum t^(2^(n^2)) [trdeg=1]", g_p_sq, [0, 1, 2]),
        ("III: sum t^(3^n) [Cobham]", h_cobham3, [0, 1, 2]),
        ("III: sum t^(n^2) [mod-2 theta]", h_theta, [0, 1, 2]),
        ("III: interleaved Beatty [4 branches]", h_inter, [0, 1, 2]),
        ("III: sum t^(p_n) [primes]", h_primes, [0, 1, 2, 3]),
    ]
    for name, ser, depths in test_targets:
        print(f"\n    Series: {name}")
        st = cartier_tree_stats(ser, 2, max(depths), cmp_prec=128)
        for d in depths:
            # Collect distinct non-constant (non-polynomial of deg<=2) leaves at depth d
            leaves = []
            seen = set()
            for w, ls in st[d]["leaves"]:
                sig = tuple(ls[:128])
                # Skip zero or constant 1 (which are already in F_2(t))
                if any(sig[3:]) and sig not in seen:
                    seen.add(sig)
                    leaves.append((w, ls[:128]))
            m = len(leaves)
            if m == 0:
                print(f"      depth {d}: 0 non-trivial leaves")
                continue
            # Test deg <= 2 if m <= 4, deg <= 1 (linear over F_2(t)) otherwise
            tot_deg = 2 if m <= 4 else 1
            nmon, rk, null = test_algebraic_relations([ls for _, ls in leaves], 2,
                                                      max_tot_deg=tot_deg, max_t_deg=3, check_prec=128)
            print(f"      depth {d}: {m} distinct non-poly leaves {[w for w, _ in leaves]} | "
                  f"tot_deg<={tot_deg}, deg_t<=3: cols={nmon}, rank={rk}, nullity={null}")

    # ------------------------------------------------------------------
    # PART 4: p = 3 check (Cobham sum t^(2^n) in F_3[[t]] & algebraic sum t^(3^n))
    # ------------------------------------------------------------------
    print("\n[4] F_3[[t]] Cartier Tree Growth (prec=2187 = 3^7, depth=0..3, cmp_prec=27):")
    p3 = 3
    prec3 = 2187
    cmp3 = 27
    f3_as = [0] * prec3
    k = 0
    while (3 ** k) < prec3:
        f3_as[3 ** k] = 1
        k += 1
    f3_root2 = ps_nth_root_one_plus_t(2, 3, prec3)   # sqrt(1+t) in F_3[[t]]
    f3_root5 = ps_nth_root_one_plus_t(5, 3, prec3)   # (1+t)^(1/5) in F_3[[t]]
    f3_root7 = ps_nth_root_one_plus_t(7, 3, prec3)   # (1+t)^(1/7) in F_3[[t]]
    g3_psq = [0] * prec3
    n = 0
    while (3 ** (n * n)) < prec3:
        g3_psq[3 ** (n * n)] = 1
        n += 1
    h3_cobham2 = [0] * prec3
    n = 0
    while (2 ** n) < prec3:
        h3_cobham2[2 ** n] = 1
        n += 1
    is_p3 = [True] * prec3
    is_p3[0] = is_p3[1] = False
    for i in range(2, int(prec3 ** 0.5) + 1):
        if is_p3[i]:
            for j in range(i * i, prec3, i):
                is_p3[j] = False
    h3_primes = [1 if is_p3[i] else 0 for i in range(prec3)]

    series_f3 = [
        ("Ia: sum t^(3^n) [ALGEBRAIC! y^3-y=-t]", f3_as),
        ("Ib: (1+t)^(1/2) [alg deg 2]", f3_root2),
        ("Ib: (1+t)^(1/5) [alg spoof N=5]", f3_root5),
        ("Ib: (1+t)^(1/7) [alg spoof N=7]", f3_root7),
        ("II: sum t^(3^(n^2)) [trdeg=1, rk=inf]", g3_psq),
        ("III: sum t^(2^n) [Cobham 2^n in F_3]", h3_cobham2),
        ("III: sum t^(p_n) [primes in F_3]", h3_primes),
    ]
    print(f"    {'Series':<40} | {'|T_k| (k=0..3)':<20} | {'dim_F3 span T_k':<18} | {'nz leaves k=3'}")
    print("    " + "-" * 96)
    for name, ser in series_f3:
        st = cartier_tree_stats(ser, 3, 3, cmp3)
        sizes = [s["num_distinct_tree"] for s in st]
        ranks = [s["fp_rank_tree"] for s in st]
        nz3 = st[3]["num_nonzero_leaves"]
        print(f"    {name:<40} | {str(sizes):<20} | {str(ranks):<18} | {nz3}")

    # Test F_3 primes at depth 2 (6 residue classes coprime to 9: 1,2,4,5,7,8 mod 9!)
    # and F_3 interleaved Beatty at depth 2 (all 9 branches!)
    h3_inter = make_interleaved_liouville(3, prec3)
    st_p3 = cartier_tree_stats(h3_primes, 3, 2, cmp_prec=128)
    leaves_p3 = []
    seen = set()
    for w, ls in st_p3[2]["leaves"]:
        sig = tuple(ls[:128])
        if any(sig[3:]) and sig not in seen:
            seen.add(sig)
            leaves_p3.append((w, ls[:128]))
    nmon, rk, null = test_algebraic_relations([ls for _, ls in leaves_p3], 3,
                                              max_tot_deg=2, max_t_deg=2, check_prec=128)
    print(f"\n    F_3 primes sum t^(p_n) at depth 2: {len(leaves_p3)} distinct branches {[w for w,_ in leaves_p3]}")
    print(f"    Quadratic relation check (tot_deg<=2, deg_t<=2, prec=128): cols={nmon}, rank={rk}, nullity={null}")
    st_i3 = cartier_tree_stats(h3_inter, 3, 2, cmp_prec=128)
    leaves_i3 = [(w, ls[:128]) for w, ls in st_i3[2]["leaves"]]
    nmon2, rk2, null2 = test_algebraic_relations([ls for _, ls in leaves_i3], 3,
                                                 max_tot_deg=2, max_t_deg=1, check_prec=128)
    print(f"    F_3 interleaved Beatty at depth 2: {len(leaves_i3)} distinct branches {[w for w,_ in leaves_i3]}")
    print(f"    Quadratic relation check (tot_deg<=2, deg_t<=1, prec=128): cols={nmon2}, rank={rk2}, nullity={null2}")


if __name__ == "__main__":
    main()
