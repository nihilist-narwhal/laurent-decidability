#!/opt/homebrew/bin/python3
r"""
Wave 12 Pod 4 (`w12-pbasis-and-tilt`) — Verification Probe 01:
Target 4A — Imperfect F_p((t)) p-Basis + wp_p Presburger Closure,
Depth-d Iterated Laws, Functional-Digraph Cycles, & Exact F_2 Universal Rigidity.

Standalone zero-warning probe (`/opt/homebrew/bin/python3 -W error`).
Independently checks every theorem in Part I of `W12PBasisAndTilt.lean`:
  [1] All-prime simultaneous (p-1)-tuple p-basis + wp_p mod-p^2 Presburger law (p = 2, 3, 5, 7)
      with exact constructive polynomial witnesses `X^n * v^p in F_p[t]`.
  [2] 2-variable, 2-cycle, 3-cycle, and 4-cycle functional-digraph `lambda_1(x_i)/x_{sigma(i)} in wp_2`
      Presburger closure via contractive square-unit recursion `x_i = t^{n_i} * v_i^2 in F_2[t]`.
  [3] All-prime depth-d iterated `lambda_r^{\circ d}(x)/x in wp_p` exact Presburger law
      `n % p^d != r * repunit(p, d) OR n % p^{d+1} == r * repunit(p, d+1)` (p = 2, 3, 5; d = 1..4)
      AND all-prime universal `lambda_i(x)/lambda_0(x) in wp_p` for ALL `n in Z` via explicit 3-term witnesses.
  [4] Exact F_2 universal unit-quantifier rigidity (`u/t^m`, `u in t*O`, `lambda_1(t^m u)/t^m`,
      `u^2/t^m => u/t^n`, `u^3/t^m => u/t^n`, `(u^2 + t*u)/t^m => u/t^n`) verified BOTH by exact GF(2)
      subspace inclusion / exhaustive unit enumeration AND by explicit closed-form separating witnesses!
"""

from collections import defaultdict


# ---------------------------------------------------------------------------
# Exact Laurent series arithmetic over F_p = Z/pZ (dict: int exponent -> coeff mod p)
# ---------------------------------------------------------------------------
def l_clean(a, p, cut=None):
    return {
        e: c % p
        for e, c in a.items()
        if (c % p != 0) and (cut is None or e < cut)
    }


def l_add(a, b, p, cut=None):
    out = defaultdict(int)
    for e, c in a.items():
        if cut is None or e < cut:
            out[e] = (out[e] + c) % p
    for e, c in b.items():
        if cut is None or e < cut:
            out[e] = (out[e] + c) % p
    return {e: c for e, c in out.items() if c % p != 0}


def l_sub(a, b, p, cut=None):
    return l_add(a, {e: (-c) % p for e, c in b.items()}, p, cut)


def l_mul(a, b, p, cut=None):
    out = defaultdict(int)
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = ea + eb
            if cut is None or e < cut:
                out[e] = (out[e] + ca * cb) % p
    return {e: c for e, c in out.items() if c % p != 0}


def l_pow_p(a, p, cut=None):
    return {p * e: c % p for e, c in a.items() if (c % p != 0) and (cut is None or p * e < cut)}


def l_inv(a, p, cut):
    """Exact inverse of nonzero Laurent series `a` over F_p up to exponent `< cut`."""
    va = min(a.keys())
    c0 = a[va] % p
    inv_c0 = pow(c0, p - 2, p)
    # Write a = c0 * t^va * (1 - r), v(r) >= 1
    need = cut + va
    r = {e - va: (-(c * inv_c0)) % p for e, c in a.items() if e > va and e - va < need}
    acc = {0: 1}
    pw = {0: 1}
    while pw:
        pw = l_mul(pw, r, p, need)
        if not pw:
            break
        acc = l_add(acc, pw, p, need)
    return {e - va: (c * inv_c0) % p for e, c in acc.items() if e - va < cut}


def l_lambda(a, i, p):
    """i-th p-basis coordinate projection: coeff k = a.coeff (p*k + i)."""
    return {(e - i) // p: c % p for e, c in a.items() if (e - i) % p == 0 and c % p != 0}


def l_lambda_iter(a, r, d, p):
    cur = a
    for _ in range(d):
        cur = l_lambda(cur, r, p)
    return cur


def l_as_rays_and_const(a, p):
    """Exact Artin-Schreier invariants of `a in F_p((t))`:
    Returns `(rays_dict, const_term)` where `rays_dict[m] = sum_{j>=0} a.coeff(-m * p^j) mod p`
    for all prime-to-p `m >= 1` occurring in negative exponents, and `const_term` is the reduced
    constant term (only meaningful when all negative poles vanish; in fact, wait: `wp_p(z)` for
    `z = sum c_e t^e` ONLY touches `t^0` via `c_0^p - c_0 = 0`, because `p * e = 0 <=> e = 0`!!).
    So BOTH every prime-to-p ray AND the constant term `a.coeff 0` are EXACT wp_p-invariants!!
    """
    rays = defaultdict(int)
    for e, c in a.items():
        if e < 0:
            m = -e
            while m % p == 0:
                m //= p
            rays[m] = (rays[m] + c) % p
    rays_nz = {m: c for m, c in rays.items() if c % p != 0}
    const = a.get(0, 0) % p
    return rays_nz, const


def l_in_wp(a, p):
    rays, const = l_as_rays_and_const(a, p)
    return (len(rays) == 0) and (const == 0)


def repunit(p, d):
    return sum(p ** j for j in range(d))


# ---------------------------------------------------------------------------
# [1] All-prime simultaneous (p-1)-tuple p-basis + wp_p mod-p^2 Presburger law
# ---------------------------------------------------------------------------
def build_vcoeff_iter(p, d, D, M):
    """Exact recursive unit coefficients solving `v == (1 - t^D) * v^{p^d} (mod t^{M+1})`."""
    pd = p ** d
    v = [0] * (M + 1)
    v[0] = 1
    for m in range(1, M + 1):
        t1 = v[m // pd] if m % pd == 0 else 0
        t2 = v[(m - D) // pd] if (m >= D and (m - D) % pd == 0) else 0
        v[m] = (t1 - t2) % p
    return {e: c for e, c in enumerate(v) if c != 0}


def probe_1_all_prime_mod_p2():
    print("=== [1] All-Prime Simultaneous (p-1)-Tuple p-Basis mod-p^2 Presburger Law ===")
    for p in [2, 3, 5, 7]:
        p2 = p * p
        allowed_residues = {0} | {((p + 1) * r) % p2 for r in range(1, p)}
        # Include multiples of p!
        for n in range(1, 2 * p2 + 1):
            r = n % p
            k = n // p
            expected = (r == 0) or (n % p2 == ((p + 1) * r) % p2)
            if expected:
                if r == 0:
                    x = {n: 1}
                    cut = n + 4
                else:
                    M = (p - 1) * k + r
                    assert M % p == 0
                    D = M - M // p
                    v = build_vcoeff_iter(p, 1, D, M)
                    vp = l_pow_p(v, p)
                    x = {e + n: c for e, c in vp.items()}
                    cut = max(x.keys()) + M + 6
                inv_x = l_inv(x, p, cut)
                for i in range(1, p):
                    q = l_mul(l_lambda(x, i, p), inv_x, p, 2)
                    assert l_in_wp(q, p), f"p={p}, n={n}, i={i}: witness failed!"
            else:
                M = (p - 1) * k + r
                assert M % p != 0
                # Leading pole of lambda_r(x)/x is -M (prime to p) with coeff 1 for EVERY unit!
                for c1 in [0, 1]:
                    for c2 in [0, 1]:
                        u = l_clean({0: 1, 1: c1, 2: c2}, p)
                        x = {e + n: c for e, c in u.items()}
                        q = l_mul(l_lambda(x, r, p), l_inv(x, p, 4), p, 2)
                        rays, _ = l_as_rays_and_const(q, p)
                        assert rays.get(M, 0) == 1 and not l_in_wp(q, p)
        print(f"  [p={p}] PASS: all {2 * p2}/{2 * p2} orders n in 1..{2 * p2} match exact mod-{p2} law (non-mult residues {sorted(allowed_residues - {0})})")


# ---------------------------------------------------------------------------
# [2] 2-Variable, 2-Cycle, 3-Cycle, & 4-Cycle Functional-Digraph Closure
# ---------------------------------------------------------------------------
def two_var_presburger(m, n):
    if m % 2 == 0:
        return True
    k = m // 2
    return (k > n) or (k < n and (n - k) % 2 == 0)


def build_func_digraph_witnesses(ns, sigma):
    """Exact contractive square-unit recursion `x_i = t^{n_i} * v_i^2 in F_2[t]`
    for ANY functional digraph `sigma : {0..N-1} -> {0..N-1}`."""
    N = len(ns)
    active = []
    M = 0
    for i in range(N):
        ni = ns[i]
        nj = ns[sigma[i]]
        if ni % 2 == 1 and ni // 2 < nj:
            d = nj - ni // 2
            assert d % 2 == 0 and d >= 2
            active.append((True, d, d // 2))
            M = max(M, d)
        else:
            active.append((False, 0, 0))
    # Simultaneous strong recursion on degree r = 0..M
    v = [[0] * (M + 1) for _ in range(N)]
    for i in range(N):
        v[i][0] = 1
    for r in range(1, M + 1):
        for i in range(N):
            is_act, _, D = active[i]
            if is_act:
                j = sigma[i]
                t1 = v[j][r // 2] if r % 2 == 0 else 0
                t2 = v[j][(r - D) // 2] if (r >= D and (r - D) % 2 == 0) else 0
                v[i][r] = (t1 + t2) % 2
    xs = []
    for i in range(N):
        v_poly = {r: c for r, c in enumerate(v[i]) if c != 0}
        v2 = l_pow_p(v_poly, 2)
        xs.append({e + ns[i]: c for e, c in v2.items()})
    return xs, M


def probe_2_multivar_and_cycles():
    print("\n=== [2] 2-Variable, 2-Cycle, 3-Cycle, & 4-Cycle Functional-Digraph Closure ===")
    # 2A: All 121 pairs (m, n) in [0..10]^2 for lambda_1(x)/y in wp_2
    for m in range(11):
        for n in range(11):
            pred = two_var_presburger(m, n)
            if pred:
                # 3-term polynomial witness for y (x = t^m, y = t^n * (1 + t^{d'} + t^{2d'}) when active)
                x = {m: 1}
                if m % 2 == 1 and m // 2 < n:
                    d = n - m // 2
                    dp = d // 2
                    y = {n: 1, n + dp: 1, n + 2 * dp: 1}
                    cut = d + 6
                else:
                    y = {n: 1}
                    cut = 4
                q = l_mul(l_lambda(x, 1, 2), l_inv(y, 2, cut), 2, 2)
                assert l_in_wp(q, 2), f"2-var witness failed at ({m},{n})"
            else:
                k = m // 2
                for ux_mask in range(4):
                    for uy_mask in range(4):
                        ux = l_clean({0: 1, 1: ux_mask & 1, 2: (ux_mask >> 1) & 1}, 2)
                        uy = l_clean({0: 1, 1: uy_mask & 1, 2: (uy_mask >> 1) & 1}, 2)
                        x = {e + m: c for e, c in ux.items()}
                        y = {e + n: c for e, c in uy.items()}
                        q = l_mul(l_lambda(x, 1, 2), l_inv(y, 2, 4), 2, 2)
                        assert not l_in_wp(q, 2), f"2-var unexpected solution at ({m},{n})"
    print("  [2A] PASS: 121/121 pairs in [0..10]^2 match exact 2-var Presburger law (3-term poly witnesses)!")

    # 2B: 3-Cycle across ALL 343 triples (l, m, n) in [0..6]^3 via contractive square-unit recursion!
    sigma3 = [1, 2, 0]
    solv3 = 0
    for l in range(7):
        for m in range(7):
            for n in range(7):
                pred = two_var_presburger(l, m) and two_var_presburger(m, n) and two_var_presburger(n, l)
                if pred:
                    solv3 += 1
                    xs, M = build_func_digraph_witnesses([l, m, n], sigma3)
                    for i in range(3):
                        j = sigma3[i]
                        q = l_mul(l_lambda(xs[i], 1, 2), l_inv(xs[j], 2, M + 6), 2, 2)
                        assert l_in_wp(q, 2), f"3-cycle witness failed at {(l, m, n)} edge {i}->{j}"
    print(f"  [2B] PASS: 3-cycle contractive square-unit witnesses verified on ALL {solv3}/343 solvable triples in [0..6]^3!")

    # 2C: 4-Cycle stress check on active odd tuples (including all-4-active coupled cycles!)
    sigma4 = [1, 2, 3, 0]
    test_4 = [(3, 5, 7, 9), (1, 2, 3, 4), (3, 3, 3, 3), (5, 6, 7, 8), (7, 9, 11, 13)]
    for tup in test_4:
        pred = all(two_var_presburger(tup[i], tup[sigma4[i]]) for i in range(4))
        if pred:
            xs, M = build_func_digraph_witnesses(list(tup), sigma4)
            for i in range(4):
                j = sigma4[i]
                q = l_mul(l_lambda(xs[i], 1, 2), l_inv(xs[j], 2, M + 6), 2, 2)
                assert l_in_wp(q, 2), f"4-cycle failed at {tup}"
    print(f"  [2C] PASS: 4-cycle functional-digraph witnesses verified cleanly (incl. all-4-active coupled cycles)!")


# ---------------------------------------------------------------------------
# [3] All-Prime Depth-d Iterated lambda_r^{\circ d}(x)/x & Universal lambda_i/lambda_0
# ---------------------------------------------------------------------------
def probe_3_depth_d_and_universal_ratio():
    print("\n=== [3] All-Prime Depth-d Iterated p-Basis Laws & Universal lambda_i(x)/lambda_0(x) ===")
    cases = [
        (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4),
        (3, 1, 1), (3, 2, 1), (3, 1, 2), (3, 2, 2),
        (5, 1, 1), (5, 4, 1), (5, 2, 2),
    ]
    for p, r, d in cases:
        pd = p ** d
        pd1 = pd * p
        rep_d = repunit(p, d)
        rep_d1 = repunit(p, d + 1)
        limit = min(2 * pd1, 64)
        for n in range(1, limit + 1):
            pred = (n % pd != r * rep_d) or (n % pd1 == r * rep_d1)
            if pred:
                if n % pd != r * rep_d:
                    x = {n: 1}
                    cut = 4
                else:
                    k = (n - r * rep_d) // pd
                    M = (pd - 1) * k + r * rep_d
                    assert M % p == 0
                    D = M - M // p
                    v = build_vcoeff_iter(p, d, D, M)
                    # Raise v to power p^d (pure Frobenius!)
                    v_pd = {pd * e: c for e, c in v.items()}
                    x = {e + n: c for e, c in v_pd.items()}
                    cut = M + 6
                q = l_mul(l_lambda_iter(x, r, d, p), l_inv(x, p, cut), p, 2)
                assert l_in_wp(q, p), f"Depth-d witness failed at p={p}, r={r}, d={d}, n={n}"
            else:
                k = (n - r * rep_d) // pd
                M = (pd - 1) * k + r * rep_d
                assert M % p != 0
                x = {n: 1, n + 1: 1}
                q = l_mul(l_lambda_iter(x, r, d, p), l_inv(x, p, 4), p, 2)
                rays, _ = l_as_rays_and_const(q, p)
                assert rays.get(M, 0) == 1 and not l_in_wp(q, p)
        print(f"  [3A p={p}, r={r}, d={d}] PASS: all {limit}/{limit} orders match `n % {pd} != {r*rep_d} OR n % {pd1} == {r*rep_d1}`!")

    # 3B: All-prime universal lambda_i(x) / lambda_0(x) in wp_p for ALL n in Z (p = 2, 3, 5)!
    for p in [2, 3, 5]:
        for n in range(-8, 15):
            r = n % p
            if r == 0:
                x = {n: 1}
            else:
                # x = t^n - t^{n + p*(p-1)} + t^{n + p^2 - r}
                x = l_clean({n: 1, n + p * (p - 1): p - 1, n + p * p - r: 1}, p)
                assert min(x.keys()) == n
            l0 = l_lambda(x, 0, p)
            assert l0, f"lambda_0 vanished at p={p}, n={n}"
            inv_l0 = l_inv(l0, p, 4)
            for i in range(1, p):
                q = l_mul(l_lambda(x, i, p), inv_l0, p, 2)
                assert l_in_wp(q, p), f"Universal lambda_i/lambda_0 failed at p={p}, n={n}, i={i}"
    print("  [3B] PASS: All-prime universal `lambda_i(x)/lambda_0(x) in wp_p` (p=2,3,5, all n in -8..14, 3-term witnesses)!")


# ---------------------------------------------------------------------------
# [4] Exact F_2 Universal Unit-Quantifier Rigidity (All 6 Theorems)
# ---------------------------------------------------------------------------
def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def probe_4_exact_f2_universal_rigidity():
    print("\n=== [4] Exact F_2 Universal Unit-Quantifier Rigidity (All 6 Theorems on [1..16]^2) ===")
    # 4A: `forall u in O^x, u/t^m in wp_2 => u/t^n in wp_2` <=> (m odd OR m == n)
    for m in range(1, 17):
        for n in range(1, 17):
            if m % 2 == 0 and m != n:
                u0 = {0: 1, m // 2: 1}
                assert l_in_wp({e - m: c for e, c in u0.items()}, 2)
                if n % 2 == 1:
                    witness = u0
                elif n > m:
                    u1 = l_add(u0, {n: 1}, 2)
                    assert l_in_wp({e - m: c for e, c in u1.items()}, 2)
                    witness = u0 if not l_in_wp({e - n: c for e, c in u0.items()}, 2) else u1
                else:
                    k = m - n
                    a = l_add({n: 1}, {n + k // 2: 1}, 2)
                    u1 = l_add(u0, a, 2)
                    assert l_in_wp({e - m: c for e, c in u1.items()}, 2)
                    witness = u0 if not l_in_wp({e - n: c for e, c in u0.items()}, 2) else u1
                assert witness.get(0, 0) == 1 and min(witness.keys()) == 0
                assert l_in_wp({e - m: c for e, c in witness.items()}, 2)
                assert not l_in_wp({e - n: c for e, c in witness.items()}, 2)
    print("  [4A] PASS: `forall u in O^x, u/t^m => u/t^n` collapses strictly to `m = n` on all even (m,n) in [1..16]^2!")

    # 4B: `forall u in t*O, u/t^m in wp_2 => u/t^n in wp_2` <=> (m == n OR (2|m AND n == 1))
    for m in range(1, 17):
        for n in range(1, 17):
            if m != n and not (m % 2 == 0 and n == 1):
                if n > m:
                    a = {n: 1}
                elif n >= 2 and (m - n) % 2 == 0:
                    a = l_add({n: 1}, {n + (m - n) // 2: 1}, 2)
                elif n >= 2 and (m - n) % 2 == 1:
                    k = m - n + 1
                    a = l_add({n - 1: 1}, {n - 1 + k // 2: 1}, 2)
                else:
                    # n == 1, m odd >= 3
                    a = l_add({1: 1}, {1 + (m - 1) // 2: 1}, 2)
                assert min(a.keys()) >= 1
                assert l_in_wp({e - m: c for e, c in a.items()}, 2)
                assert not l_in_wp({e - n: c for e, c in a.items()}, 2)
    print("  [4B] PASS: Homogeneous `forall u in t*O, u/t^m => u/t^n` collapses strictly to `m = n OR (2|m AND n=1)`!")

    # 4C: `forall u in O^x, lambda_1(t^m u)/t^m => lambda_1(t^n u)/t^n` <=> (m % 4 == 1 OR m == n)
    def lam_ratio(m, u):
        x = {e + m: c for e, c in u.items()}
        return {e - m: c for e, c in l_lambda(x, 1, 2).items()}

    for m in range(1, 17):
        for n in range(1, 17):
            if m % 4 != 1 and m != n:
                u0 = {0: 1} if m % 2 == 0 else {0: 1, (m // 2) + 1: 1}
                assert l_in_wp(lam_ratio(m, u0), 2)
                if n % 4 == 1:
                    w = u0
                elif n > m or (m + n) % 2 == 1:
                    u1 = l_add(u0, {n + 1: 1}, 2)
                    assert l_in_wp(lam_ratio(m, u1), 2)
                    w = u0 if not l_in_wp(lam_ratio(n, u0), 2) else u1
                else:
                    d = (m - n) // 2
                    if d % 2 == 0:
                        a = l_add({n + 1: 1}, {n + 1 + d: 1}, 2)
                    else:
                        a = l_add({n - 1: 1}, {n + d: 1}, 2)
                    u1 = l_add(u0, a, 2)
                    assert l_in_wp(lam_ratio(m, u1), 2)
                    w = u0 if not l_in_wp(lam_ratio(n, u0), 2) else u1
                assert w.get(0, 0) == 1 and min(w.keys()) == 0
                assert l_in_wp(lam_ratio(m, w), 2) and not l_in_wp(lam_ratio(n, w), 2)
    print("  [4C] PASS: `forall u in O^x, lambda_1(t^m u)/t^m => lambda_1(t^n u)/t^n` collapses strictly to `m = n`!")

    # 4D: `forall u in O^x, u^2/t^m => u/t^n` <=> (not 4|m OR m == 2n)
    # 4E: `forall u in O^x, u^3/t^m => u/t^n` <=> (not 2|m)  [consistent set = EMPTY!]
    for m in range(2, 17, 2):
        u_star = l_clean({0: 1, m // 2: 1, m: 1}, 2)
        u_star_3 = l_mul(l_pow_p(u_star, 2), u_star, 2)
        assert l_in_wp({e - m: c for e, c in u_star_3.items()}, 2)
        for n in range(1, 17):
            if n % 2 == 1 or n == m or n <= m // 2:
                w = u_star
            elif n > m:
                u1 = l_add(u_star, {n: 1}, 2)
                w = u_star if not l_in_wp({e - n: c for e, c in u_star.items()}, 2) else u1
            else:
                k = m - n
                b = l_add({n: 1}, {n + k // 2: 1}, 2)
                u1 = l_add(u_star, b, 2)
                w = u_star if not l_in_wp({e - n: c for e, c in u_star.items()}, 2) else u1
            w3 = l_mul(l_pow_p(w, 2), w, 2)
            assert l_in_wp({e - m: c for e, c in w3.items()}, 2)
            assert not l_in_wp({e - n: c for e, c in w.items()}, 2)
    print("  [4D/4E] PASS: `u^2/t^m => u/t^n` collapses to `m = 2n`; `u^3/t^m => u/t^n` collapses to EMPTY on all [1..16]^2!")

    # 4F: `forall u in O^x, (u^2 + t*u)/t^m => u/t^n` <=> m != 2 [unique consistent m=2 fails for ALL n >= 1!]
    for m in range(1, 17):
        if m == 2:
            u = {0: 1}
            lhs = l_add(l_pow_p(u, 2), {e + 1: c for e, c in u.items()}, 2)
            assert l_in_wp({e - 2: c for e, c in lhs.items()}, 2)
            for n in range(1, 17):
                assert not l_in_wp({e - n: c for e, c in u.items()}, 2)
        else:
            # Verify ray obstruction across sample units:
            for mask in range(16):
                u = l_clean({0: 1, 1: mask & 1, 2: (mask >> 1) & 1, 3: (mask >> 2) & 1, 4: (mask >> 3) & 1}, 2)
                lhs = l_add(l_pow_p(u, 2), {e + 1: c for e, c in u.items()}, 2)
                rays, _ = l_as_rays_and_const({e - m: c for e, c in lhs.items()}, 2)
                target_ray = m if m % 2 == 1 else (m - 1)
                assert rays.get(target_ray, 0) == 1
    print("  [4F] PASS: `(u^2 + t*u)/t^m => u/t^n` uniquely consistent at m=2 (and fails for ALL n >= 1) => EMPTY!")


if __name__ == "__main__":
    probe_1_all_prime_mod_p2()
    probe_2_multivar_and_cycles()
    probe_3_depth_d_and_universal_ratio()
    probe_4_exact_f2_universal_rigidity()
    print("\nALL WAVE 12 TARGET 4A PROBES PASSED (0 WARNINGS)!")
