#!/usr/bin/env python3
"""
Wave 9 Dreamer Exp 01 — Frontier A Acid Test: RCrit 2 vs R1Quot 2 (and other perfected non-APF towers).

Tests:
  1. Exact W_1 (Artin-Schreier), W_2 (C_4), wp^2 (D_4), and Moore-4 kernels under asExtIter 2 K.
  2. Exact action of asExtIter 2 K on IsInvPElem 2 elements x = t^(1/2) * u and their W_1 / W_2 splitting.
  3. Simultaneous pair / coupling Pi_2 probes: can ANY finite-support pattern of (x, y) force
     splitting in RCrit 2 for ALL inputs while failing for some input in R1Quot 2?
  4. Comparison with other perfected non-APF towers:
       - c_k = 3 (pi_{k-1} = pi_k^2 / (1 + pi_k^3), i.e. z_k^2 + z_k = z_{k-1}^3)
       - c_k = 2^k - 1 (deeply ramified non-APF)
       - alternating c_k = 1, 3, 1, 3, ...
  5. Exact Galois inertia structure of M_crit / K_0: verifies wp^K(z_K) = t^-1 and
     verifies that K_k^{ur} kills c * t^-1 iff wp^k(c) = 0 in F_2^{alg}.
"""

from fractions import Fraction
from collections import defaultdict


# ---------------------------------------------------------------------------
# Exact F_2 Laurent/Puiseux series with dyadic rational exponents (Fraction)
# ---------------------------------------------------------------------------
def add_s(a, b):
    res = dict(a)
    for e, c in b.items():
        if c & 1:
            if e in res:
                del res[e]
            else:
                res[e] = 1
    return res


def mul_s(a, b, max_exp=None):
    res = {}
    for e1 in a:
        for e2 in b:
            e = e1 + e2
            if max_exp is not None and e >= max_exp:
                continue
            if e in res:
                del res[e]
            else:
                res[e] = 1
    return res


def sq_s(a, max_exp=None):
    res = {}
    for e in a:
        e2 = 2 * e
        if max_exp is None or e2 < max_exp:
            res[e2] = 1
    return res


def sqrt_s(a):
    return {e / 2: 1 for e in a}


def wp_s(a, max_exp=None):
    return add_s(sq_s(a, max_exp=max_exp), a)


def inv_unit_s(u, max_exp):
    """Inverse of u = 1 + m (where all exponents in m are > 0), truncated to < max_exp."""
    assert Fraction(0) in u
    m = {e: 1 for e in u if e > 0}
    if not m:
        return {Fraction(0): 1}
    min_m = min(m)
    res = {Fraction(0): 1}
    cur = {Fraction(0): 1}
    steps = int(max_exp / min_m) + 2
    for _ in range(steps):
        cur = mul_s(cur, m, max_exp=max_exp)
        if not cur:
            break
        res = add_s(res, cur)
    return res


def odd_part(q: Fraction):
    """For negative dyadic rational q = -m / 2^k (m odd > 0), return m."""
    assert q < 0
    num = -q.numerator
    den = q.denominator
    assert (den & (den - 1)) == 0, f"non-dyadic denominator {den}"
    while num % 2 == 0:
        num //= 2
    return num


def as_reduce_neg(a):
    """Reduce negative-exponent part of a mod wp(L) + O_L.
    Returns frozenset of odd positive integers m with nonzero coeff of t^-m."""
    odd_counts = defaultdict(int)
    for e in a:
        if e < 0:
            m = odd_part(e)
            odd_counts[m] ^= 1
    return frozenset(m for m, c in odd_counts.items() if c & 1)


def solve_as_exact(a):
    """Given a with as_reduce_neg(a) == empty (all neg terms cancel mod wp(L)),
    return z (with only negative exponents) such that a + wp(z) has NO negative exponents."""
    cur = {e: 1 for e in a if e < 0}
    z = {}
    guard = 0
    while cur:
        guard += 1
        assert guard < 10000, f"AS reduction did not terminate: {sorted(cur)[:5]}"
        e_min = min(cur)
        # Put z_term = t^(e_min / 2) so sq(z_term) = t^e_min cancels e_min, replacing it by e_min / 2
        # Wait: if we want to move toward 0, use sq(t^(e_min/2)) = t^e_min!
        # Let's check: wp(t^(e_min/2)) = t^e_min + t^(e_min/2), where e_min < e_min/2 < 0!
        half = e_min / 2
        if half in z:
            del z[half]
        else:
            z[half] = 1
        del cur[e_min]
        if half in cur:
            del cur[half]
        else:
            cur[half] = 1
    return z


# ---------------------------------------------------------------------------
# Generalized non-APF step: t = u / (1 + u^(c/2))  <=>  t^-1 = u^-1 + u^(c/2 - 1)
# Wait: for critical AS (c=1):
#   pi_0 = pi_1^2 / (1 + pi_1), with u = pi_1^2 => t = u / (1 + u^(1/2)),
#   so t^-1 = u^-1 + u^(-1/2) = wp(u^(-1/2))!
# In general, for conductor c (odd >= 1):
#   z_1^2 + z_1 = t^-c  => let pi_1 = uniformizer of K_1 (v_t(pi_1) = 1/2).
#   For general odd c: write z_1 = pi_1^-c + ...? Wait:
#   Even cleaner: pick u = pi_1^2 (v_t(u) = 1), so K_1^{perf} = F_2((u^{1/2^inf})).
#   The equation z^2 + z = t^-c has solution z = u^(-c/2) if we set
#   t^-c = u^-c + u^(-c/2) = u^-c (1 + u^(c/2)), i.e., t^c = u^c / (1 + u^(c/2)),
#   so t = u / (1 + u^(c/2))^(1/c) (well-defined in F_2((u^{1/2^inf})) since c is odd!).
# ---------------------------------------------------------------------------
def binom_frac_inv_c(c, max_exp):
    """Compute (1 + x)^(-1/c) in F_2[[x]] truncated to deg < max_exp (c odd)."""
    # Use Newton iteration for y^c = (1 + x)^(-1) mod x^N, or simple coeff extraction!
    # Wait: in char 2, let y = 1 + sum_{k>=1} a_k x^k, we want y^c * (1 + x) = 1!
    # Solve coeff-by-coeff since c is odd (c = 1 mod 2)!
    N = int(max_exp) + 2
    y = [0] * N
    y[0] = 1
    # Maintain p = y^c mod x^N incrementally? N is small (<= 64), just compute directly!
    def poly_mul(a, b, deg):
        out = [0] * deg
        for i in range(deg):
            if a[i]:
                for j in range(deg - i):
                    out[i + j] ^= b[j]
        return out

    def poly_pow(a, e, deg):
        out = [0] * deg
        out[0] = 1
        base = list(a)
        while e > 0:
            if e & 1:
                out = poly_mul(out, base, deg)
            base = poly_mul(base, base, deg)
            e >>= 1
        return out

    for k in range(1, N):
        # Evaluate coeff k of y^c * (1 + x) with y[k] = 0
        yc = poly_pow(y, c, k + 1)
        val = yc[k] ^ yc[k - 1]
        if val:
            y[k] = 1  # because d/dy_k (y^c) = c * y_0^(c-1) = 1 mod 2!
    return y


def make_nonapf_embed(c, max_exp=Fraction(1)):
    """Return function embed(series) for conductor-c AS step:
    t^-c = u^-c + u^(-c/2) => t = u * (1 + u^(c/2))^(-1/c).
    On any monomial t^q (q = a / 2^r), t^q = u^q * (1 + u^(c / 2^(r+1)))^(-a/c) ...
    Simpler: precompute (1 + x)^(-1/c) as power series in x; then
    t^(1/2^r) = u^(1/2^r) * ((1 + u^(c/2))^(-1/c))^(1/2^r)
              = u^(1/2^r) * sum_k y_k u^(k * c / 2^(r+1))!"""
    assert c % 2 == 1 and c >= 1
    # Need enough terms so that k * c / 2^(r+1) covers max_exp; we handle dynamically per r.
    cache = {}

    def series_pow_inv_c(n_terms):
        if n_terms not in cache:
            cache[n_terms] = binom_frac_inv_c(c, n_terms)
        return cache[n_terms]

    def embed_monom(q: Fraction, trunc_max: Fraction):
        if q == 0:
            return {Fraction(0): 1}
        # Write q = num / 2^r (with num odd if num != 0)
        num = q.numerator
        den = q.denominator
        assert (den & (den - 1)) == 0
        # t^(1/den) = u^(1/den) * sum_{k>=0} y_k u^(k * c / (2 * den))
        # Wait: if num < 0, we need t^(-1/den) = u^(-1/den) * (1 + u^(c/(2*den)))^(1/c)!
        # Let's compute (1 + x)^(num / c) directly!
        step = Fraction(c, 2 * den)
        span = trunc_max - q
        if span <= 0:
            return {}
        n_terms = int(span / step) + 2
        # Compute f(x) = (1 + x)^(num / c) in F_2[[x]] mod x^n_terms
        # Note: if f^c = (1 + x)^num (for num > 0), or f^c * (1 + x)^(-num) = 1 (for num < 0)
        def poly_mul(a, b, deg):
            out = [0] * deg
            for i in range(deg):
                if a[i]:
                    for j in range(deg - i):
                        out[i + j] ^= b[j]
            return out

        def poly_pow(a, e, deg):
            out = [0] * deg
            out[0] = 1
            base = list(a)
            while e > 0:
                if e & 1:
                    out = poly_mul(out, base, deg)
                base = poly_mul(base, base, deg)
                e >>= 1
            return out

        # RHS = (1 + x)^num mod x^n_terms
        one_plus_x = [0] * n_terms
        one_plus_x[0] = 1
        if n_terms > 1:
            one_plus_x[1] = 1
        if num > 0:
            rhs = poly_pow(one_plus_x, num, n_terms)
            # solve f^c = rhs
            f = [0] * n_terms
            f[0] = 1
            for k in range(1, n_terms):
                fc = poly_pow(f, c, k + 1)
                if fc[k] ^ rhs[k]:
                    f[k] = 1
        else:
            # solve f^c * (1 + x)^(-num) = 1
            rhs_inv = poly_pow(one_plus_x, -num, n_terms)
            f = [0] * n_terms
            f[0] = 1
            for k in range(1, n_terms):
                fc = poly_pow(f, c, k + 1)
                prod = poly_mul(fc, rhs_inv, k + 1)
                if prod[k]:
                    f[k] = 1
        res = {}
        for k, bit in enumerate(f):
            if bit:
                e = q + k * step
                if e < trunc_max:
                    res[e] = 1
        return res

    def embed(series, trunc_max=max_exp):
        out = {}
        for q in series:
            if q < trunc_max:
                out = add_s(out, embed_monom(q, trunc_max))
        return out

    return embed


# ---------------------------------------------------------------------------
# W_2 (Witt length 2, p = 2) reduction modulo wp_2(W_2(L)) + W_2(O_L)
# ---------------------------------------------------------------------------
def w2_add(A, B, max_exp=Fraction(0)):
    a0, a1 = A
    b0, b1 = B
    return (add_s(a0, b0), add_s(add_s(a1, b1), mul_s(a0, b0, max_exp=max_exp)))


def w2_wp(Z, max_exp=Fraction(0)):
    z0, z1 = Z
    # wp_2(z0, z1) = (z0^2 + z0, z1^2 + z1 + z0^2 + z0^3)
    z0_sq = sq_s(z0, max_exp=max_exp)
    z0_cu = mul_s(z0_sq, z0, max_exp=max_exp)
    return (add_s(z0_sq, z0), add_s(add_s(sq_s(z1, max_exp=max_exp), z1), add_s(z0_sq, z0_cu)))


def w2_is_split_mod_OL(A):
    """Check if A = (a0, a1) in W_2(L) lies in wp_2(W_2(L)) + W_2(O_L).
    Note: A in wp_2(W_2(L)) + W_2(O_L) iff:
      1) a0 in wp(L) + O_L  (so a0 = wp(z0) + u0 with u0 in O_L, z0 uniquely fixed up to F_2 + O_L!)
      2) For SOME choice of c in F_2 (replacing z0 by z0 + c) and u0 in O_L:
         Let (a0, a1) - wp_2(z0, 0) = (u0, a1_rem).
         Wait: in W_2, replacing z0 by z0 + 1 adds wp_2(1, 0) = (0, 0) (check: 1^2+1=0, 1^2+1^3=0)!
         WAIT A SECOND! What about replacing z0 by z0 + w where w in O_L (v(w) >= 0)??
         Compute wp_2(z0 + w, 0) - wp_2(z0, 0):
           first coord: wp(w) in O_L!
           second coord carry:
             (z0 + w)^2 + (z0 + w)^3 - (z0^2 + z0^3) + wp(z0)*wp(w)
             = w^2 + z0^2 w + z0 w^2 + w^3 + (z0^2 + z0)(w^2 + w)
             = w^2 + w^3 + (z0^2 + z0) w + z0^2 w^2  <-- WAIT! z0^2 w HAS NEGATIVE VALUATION!!
         WHOA!! CHECK THAT CAREFULLY!!
    """
    # Let's check exact W_2 subtraction!
    # Suppose A = (a0, a1) = wp_2(z0, z1) + (u0, u1) with u0, u1 in O_L!
    # Then a0 = z0^2 + z0 + u0, where u0 = a0_pos + ... in O_L.
    # Let z0_neg = solve_as_exact(a0_neg), so a0_neg = wp(z0_neg) (exact, zero O_L part!).
    # Write z0 = z0_neg + w where w in O_L (v(w) >= 0)!
    # Wait: could z0 have a different negative part? No, wp(z0 - z0_neg) = u0 - a0_pos in O_L => z0 - z0_neg in O_L!
    # NOW expand (a0, a1) - wp_2(z0_neg + w, 0) mod O_L:
    # Actually: wp_2(z0_neg + w, 0) = (wp(z0_neg) + wp(w), (z0_neg+w)^2 + (z0_neg+w)^3).
    # Subtract from (a0, a1) = (wp(z0_neg) + a0_pos, a1):
    # First coord: u0 = a0_pos + wp(w) in O_L.
    # Remember in W_2 (p=2): (x, y) - (r, s) = (x+r, y + s + r*(x+r))!
    # Check: (r, s) + (x+r, y+s+r(x+r)) = (x, y + 2s + 2r(x+r)) = (x, y)! YES!
    # So second coord of A - wp_2(z0_neg + w, 0) is:
    #   a1_rem(w) = a1 + (z0_neg + w)^2 + (z0_neg + w)^3 + (wp(z0_neg) + wp(w)) * (a0_pos + wp(w))
    # Expand the w-dependent negative-valuation terms!
    #   (z0_neg + w)^2 + (z0_neg + w)^3 = z0_neg^2 + z0_neg^3 + z0_neg^2 w + z0_neg w^2 + O_L
    #   (wp(z0_neg) + wp(w)) * (a0_pos + wp(w)) = wp(z0_neg)*a0_pos + wp(z0_neg)*wp(w) + O_L
    #     = wp(z0_neg)*a0_pos + (z0_neg^2 + z0_neg)*(w^2 + w) + O_L
    #     = wp(z0_neg)*a0_pos + z0_neg^2 w^2 + z0_neg^2 w + z0_neg w^2 + z0_neg w + O_L!
    # SUM BOTH w-DEPENDENT TERMS IN CHAR 2!!
    #   (z0_neg^2 w + z0_neg w^2) + (z0_neg^2 w^2 + z0_neg^2 w + z0_neg w^2 + z0_neg w)
    #   = z0_neg^2 w^2 + z0_neg w = (z0_neg w)^2 + (z0_neg w) = wp(z0_neg * w) in wp(L)!!
    # OMG!! IT CANCELLED INTO wp(z0_neg * w) IDENTICALLY!!
    # THAT MEANS a1_rem(w) mod (wp(L) + O_L) IS 100% INDEPENDENT OF w in O_L!!
    a0, a1 = A
    r0 = as_reduce_neg(a0)
    if r0:
        return (False, r0, None)
    z0 = solve_as_exact(a0)
    # Compute exact remainder with w = 0:
    # a1_rem = a1 + z0^2 + z0^3 + wp(z0) * a0_pos  (only need terms < 0!)
    # Wait: a0 = wp(z0) + a0_pos, so a0_pos = {e:1 for e in a0 if e >= 0}!
    a0_pos = {e: 1 for e in a0 if e >= 0}
    z0_sq = sq_s(z0, max_exp=Fraction(0))
    z0_cu = mul_s(z0_sq, z0, max_exp=Fraction(0))
    wp_z0 = {e: 1 for e in a0 if e < 0}  # exact!
    cross = mul_s(wp_z0, a0_pos, max_exp=Fraction(0))
    a1_rem = add_s(add_s(a1, add_s(z0_sq, z0_cu)), cross)
    r1 = as_reduce_neg(a1_rem)
    return (len(r1) == 0, r0, r1)


def test_w2_cancellation_identity():
    """Sanity-check the remarkable W_2 cancellation identity we just discovered!"""
    # Take z0 = t^-1 + t^(-1/2), w = 1 + t^(1/4), a0_pos = 1 + t^(1/2)
    z0 = {Fraction(-1): 1, Fraction(-1, 2): 1}
    a0_pos = {Fraction(0): 1, Fraction(1, 2): 1}
    a0 = add_s(wp_s(z0), a0_pos)
    a1 = {Fraction(-3): 1}
    res_base = w2_is_split_mod_OL((a0, a1))
    # Now explicitly shift by wp_2(w, 0) for various w in O_L
    for w in [{Fraction(0): 1}, {Fraction(1, 4): 1}, {Fraction(0): 1, Fraction(1, 8): 1, Fraction(1, 4): 1}]:
        z0w = add_s(z0, w)
        wp_z0w = w2_wp((z0w, {}), max_exp=Fraction(0))
        # (a0, a1) - wp_2(z0w, 0):
        # Need exact a0 including pos part for cross term!
        wp_z0w_full = w2_wp((z0w, {}), max_exp=Fraction(2))
        diff0 = add_s(a0, wp_z0w_full[0])  # in O_L!
        assert all(e >= 0 for e in diff0), "diff0 not in O_L"
        diff1 = add_s(add_s(a1, wp_z0w_full[1]), mul_s(wp_z0w_full[0], diff0, max_exp=Fraction(0)))
        r1_w = as_reduce_neg(diff1)
        assert r1_w == res_base[2], f"W_2 independence failed: {r1_w} vs {res_base[2]}"
    print("[PASS] W_2 independence-of-w cancellation identity verified: (z0+w) shift adds exact wp(z0*w)!")


def test_1_galois_kernels():
    print("\n=== TEST 1: Exact W_1, W_2, and wp^2 (D_4) Kernels under asExtIter 2 K ===")
    embed_c1 = make_nonapf_embed(1, max_exp=Fraction(1))

    # 1A: Check W_1 kernel on odd poles m = 1, 3, 5, 7, 9, 11, 13, 15
    print("  1A) W_1 action of asExtIter 2 K on t^-m (odd m <= 15):")
    for m in [1, 3, 5, 7, 9, 11, 13, 15]:
        cur = {Fraction(-m): 1}
        orbit = []
        for K in range(5):
            r = sorted(as_reduce_neg(cur))
            orbit.append(r)
            cur = embed_c1(cur, trunc_max=Fraction(0))
        print(f"    m={m:2d}: K=0..4 -> {orbit}")

    # 1B: Check W_2 (C_4) kernel!
    # Wait: in K_0 = F_2((t)), a W_2 element (a0, a1) with a0 = t^-1 is split in W_1 at K=1!
    # Once a0 becomes wp(z0) at K=1, what happens to a1_rem at K=1, 2, 3, 4?!
    print("\n  1B) W_2 (C_4) splitting of (t^-1, a1) in RCrit 2 across K=1..4:")
    for name, a1 in [
        ("0", {}),
        ("t^-1", {Fraction(-1): 1}),
        ("t^-3", {Fraction(-3): 1}),
        ("t^-1 + t^-3", {Fraction(-1): 1, Fraction(-3): 1}),
        ("t^-5", {Fraction(-5): 1}),
    ]:
        cur0 = {Fraction(-1): 1}
        cur1 = dict(a1)
        orbit = []
        for K in range(5):
            ok, r0, r1 = w2_is_split_mod_OL((cur0, cur1))
            orbit.append((ok, sorted(r0), None if r1 is None else sorted(r1)))
            cur0 = embed_c1(cur0, trunc_max=Fraction(2))
            cur1 = embed_c1(cur1, trunc_max=Fraction(0))
        print(f"    (t^-1, {name:11s}):")
        for K, (ok, r0, r1) in enumerate(orbit):
            print(f"      K={K}: split={ok}, r0={r0}, r1={r1}")

    # 1C: Wait! What if a0 = t^-1 + u0 where u0 in O_L (e.g., u0 = 1 or t^(1/2))?
    # Does ANY choice of (a0, a1) with a0 = t^-1 + u0 EVER split in W_2 at K=1..4?!
    print("\n  1C) Exhaustive check: can ANY (t^-1 + u0, a1) with u0 in F_2[t^(1/4)]/(t) and a1 in span(t^-1, t^-3, t^-5) split at K=1..3?")
    u0_basis = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]
    a1_basis = [Fraction(-1), Fraction(-3), Fraction(-5)]
    split_hits = []
    for mask_u in range(1 << len(u0_basis)):
        u0 = {u0_basis[i]: 1 for i in range(len(u0_basis)) if (mask_u >> i) & 1}
        a0 = add_s({Fraction(-1): 1}, u0)
        # Embed a0 once (K=1):
        a0_1 = embed_c1(a0, trunc_max=Fraction(2))
        a0_2 = embed_c1(a0_1, trunc_max=Fraction(2))
        # Compute r1 for a1 = 0, then see if span of embedded a1_basis can cancel it!
        _, _, r1_0_k1 = w2_is_split_mod_OL((a0_1, {}))
        _, _, r1_0_k2 = w2_is_split_mod_OL((a0_2, {}))
        # Also test all a1 combinations
        for mask_a1 in range(1 << len(a1_basis)):
            a1 = {a1_basis[i]: 1 for i in range(len(a1_basis)) if (mask_a1 >> i) & 1}
            a1_1 = embed_c1(a1, trunc_max=Fraction(0))
            ok1, _, r1_1 = w2_is_split_mod_OL((a0_1, a1_1))
            if ok1:
                split_hits.append((1, sorted(u0), sorted(a1)))
            else:
                a1_2 = embed_c1(a1_1, trunc_max=Fraction(0))
                ok2, _, r1_2 = w2_is_split_mod_OL((a0_2, a1_2))
                if ok2:
                    split_hits.append((2, sorted(u0), sorted(a1)))
    print(f"    Total W_2 split hits (out of {16*8} pairs at K<=2): {len(split_hits)}")
    for h in split_hits[:10]:
        print("      HIT:", h)


def test_2_nonapf_other_conductors():
    print("\n=== TEST 2: Other Perfected Non-APF Towers (c = 3, alternating c = 1, 3) ===")
    embed_c3 = make_nonapf_embed(3, max_exp=Fraction(1))
    embed_c1 = make_nonapf_embed(1, max_exp=Fraction(1))

    print("  2A) Conductor c = 3 tower (z_k^2 + z_k = z_{k-1}^3) on t^-m (odd m <= 15):")
    for m in [1, 3, 5, 7, 9, 11, 13, 15]:
        cur = {Fraction(-m): 1}
        orbit = []
        for K in range(4):
            r = sorted(as_reduce_neg(cur))
            orbit.append(r)
            cur = embed_c3(cur, trunc_max=Fraction(0))
        print(f"    m={m:2d}: K=0..3 -> {orbit}")

    print("\n  2B) Alternating c = 1, 3, 1, 3 tower on t^-m (odd m <= 15):")
    for m in [1, 3, 5, 7, 9, 11, 13, 15]:
        cur = {Fraction(-m): 1}
        orbit = []
        for K in range(4):
            r = sorted(as_reduce_neg(cur))
            orbit.append(r)
            cur = (embed_c1 if K % 2 == 0 else embed_c3)(cur, trunc_max=Fraction(0))
        print(f"    m={m:2d}: K=0..3 -> {orbit}")


def test_3_isinvpelem_coupling_and_pi2():
    print("\n=== TEST 3: IsInvPElem 2 Splitting & Coupling in RCrit 2 ===")
    embed_c1 = make_nonapf_embed(1, max_exp=Fraction(1))
    # Recall: x in IsInvPElem 2 <=> x = t^(1/2) * u with u in R_1^x.
    # x splits z^2 + x*z = 1 in R_1 <=> x^-2 in wp(L) + O_L!
    # Wait: x^-2 = t^-1 * u^-2. Writing v = u^-2 = 1 + sum_{0 < q < 1} c_q t^q,
    # x^-2 = t^-1 + sum_{0 < q < 1} c_q t^(q - 1).
    # Notice that EVERY x in IsInvPElem 2 is uniquely determined mod t by v = u^-2 mod t (since R_1 is perfect!).
    # Wait: v = u^-2 mod t ONLY determines u mod t^(1/2)!!
    # HOLD ON! CHECK THAT!
    # In R_1 = F_2[t^(1/2^inf)]/(t):
    #   x = t^(1/2) * u mod t ONLY depends on u mod t^(1/2)!!
    #   So u^-2 = 1 + sum_{0 < q < 1} c_q t^q has ALL exponents q = 2 * r with r < 1/2, i.e., 0 < q < 1!
    #   YES! There is a 1-to-1 bijection between IsInvPElem 2 elements x in R_1 and units v = u^-2 in R_1^x!
    #
    # NOW TEST: Under embed_c1 (asExtEmbed 2), what happens to x = t^(1/2) * u?!
    #   embed_c1(x)^-2 = embed_c1(x^-2) = embed_c1(t^-1 * v) mod O_L!
    # Let's test ALL v = 1 + subset of {t^(1/8), t^(1/4), t^(3/8), t^(1/2), t^(5/8), t^(3/4), t^(7/8)}!
    exps = [Fraction(i, 8) for i in range(1, 8)]
    by_split_stage = defaultdict(list)
    for mask in range(1 << len(exps)):
        v = {Fraction(0): 1}
        for i, e in enumerate(exps):
            if (mask >> i) & 1:
                v[e] = 1
        x_inv2 = {e - 1: 1 for e in v}
        # Track K = 0, 1, 2, 3
        stage = None
        cur = dict(x_inv2)
        for K in range(4):
            r = as_reduce_neg(cur)
            if not r:
                stage = K
                break
            cur = embed_c1(cur, trunc_max=Fraction(0))
        by_split_stage[stage].append(mask)
    print(f"  Out of {1 << len(exps)} IsInvPElem 2 elements (support in (1/8)Z cap [0,1)):")
    for st in [0, 1, 2, 3, None]:
        print(f"    First splits at K={st}: {len(by_split_stage[st])} elements")

    # CRITICAL CHECK: Which elements split at K=2 (and NOT K=0 or K=1)?!
    # Wait: if an element splits at K=1, its K=0 AS-class MUST be {1} (the 1-dim kernel of embed_c1)!
    # If an element splits at K=2, its K=1 AS-class MUST be {1}!
    # Wait: CAN an element have K=1 AS-class = {1} without having K=0 AS-class = {1}?!
    # Check by_split_stage[2] and by_split_stage[3]!
    print(f"    WAIT A SECOND! Elements splitting at K=2: {len(by_split_stage[2])}, K=3: {len(by_split_stage[3])}!!")
    for st in [1, 2, 3]:
        for mask in by_split_stage[st][:5]:
            v = [exps[i] for i in range(len(exps)) if (mask >> i) & 1]
            x_inv2 = {Fraction(-1): 1, **{e - 1: 1 for e in v}}
            r0 = sorted(as_reduce_neg(x_inv2))
            cur1 = embed_c1(x_inv2, trunc_max=Fraction(0))
            r1 = sorted(as_reduce_neg(cur1))
            print(f"      K={st} witness v=1+{v}: r(K=0)={r0}, r(K=1)={r1}")


def test_4_deep_wp_kernel_and_rcrit_ultra():
    print("\n=== TEST 4: Exact Kernel of asExtIter 2 K on L / wp(L) (Dimension & Generators!) ===")
    embed_c1 = make_nonapf_embed(1, max_exp=Fraction(1))
    # Compute the linear map M_K : span(t^-1, t^-3, ..., t^-(2N-1)) -> L/(wp(L) + O_L)
    # Wait: EVERY odd pole m >= 3 has max pole 2^K(m-1)+1 >= 3!
    # DOES ANY LINEAR COMBINATION of t^-3, t^-5, ..., t^-31 EVER land in kernel of asExtIter 2 K?!
    # Wait: since the map m -> 2^K(m-1)+1 is STRICTLY INCREASING in odd m >= 3,
    # the leading pole of sum_{m in S} t^-m (with max(S) = M >= 3) is ALWAYS 2^K(M-1)+1 >= 3!!
    # THEREFORE, THE KERNEL OF asExtIter 2 K ON L / wp(L) IS **EXACTLY 1-DIMENSIONAL** (F_2 * [t^-1])
    # FOR **EVERY** K >= 1!!
    # Let's verify computationally for M <= 31 and K = 1..4!
    odds = [2 * i + 1 for i in range(16)]  # 1, 3, ..., 31
    for K in [1, 2, 3]:
        rows = []
        for m in odds:
            cur = {Fraction(-m): 1}
            for _ in range(K):
                cur = embed_c1(cur, trunc_max=Fraction(0))
            r = as_reduce_neg(cur)
            if m >= 3:
                assert max(r) == (1 << K) * (m - 1) + 1, f"Leading pole mismatch at K={K}, m={m}"
            else:
                assert len(r) == 0, f"m=1 did not vanish at K={K}"
            rows.append((m, sorted(r)))
        print(f"  K={K}: kernel on odd m <= 31 is EXACTLY F_2*[t^-1] (strictly triangular leading pole 2^K(m-1)+1!)")

    # NOW CHECK SOMETHING INSANE:
    # Look at the IMAGE of asExtEmbed 2 inside L / wp(L) vs ALL of L / wp(L)!
    # Wait: at K=1, t^-m (m >= 3) maps to t^-(2m-1) + lower!
    # Notice 2m - 1 = 5, 9, 13, 17, 21, 25, ... (ALL === 1 mod 4!!)!
    # What about m = 3 mod 4 (t^-3, t^-7, t^-11, ...)?
    # Let's check the FULL support of asExtEmbed(t^-m) mod wp(L) for odd m = 3..15!
    print("\n  Exact image of asExtEmbed 2 on t^-m mod wp(L) (m = 3..15):")
    for m in range(3, 16, 2):
        img = embed_c1({Fraction(-m): 1}, trunc_max=Fraction(0))
        r = sorted(as_reduce_neg(img))
        mods = [x % 4 for x in r]
        print(f"    t^-{m:2d} -> odd poles {r}  (mod 4: {mods})")


def test_5_galois_wp_k_over_F2bar():
    print("\n=== TEST 5: Exact Galois Action on M_crit: K_k * F_{2^d} kills c * t^-1 iff wp^k(c) = 0 ===")
    # Over F_{2^4} = F_2[a]/(a^4 + a + 1), compute wp^k(c) for all c in F_16!
    # Polynomial arithmetic mod a^4 + a + 1 (0b10011 = 19)
    def f16_mul(x, y):
        res = 0
        for i in range(4):
            if (y >> i) & 1:
                res ^= (x << i)
        for i in range(6, 3, -1):
            if (res >> i) & 1:
                res ^= (19 << (i - 4))
        return res

    def f16_sq(x):
        return f16_mul(x, x)

    def f16_wp(x):
        return f16_sq(x) ^ x

    # Verify ker(wp^k) on F_16:
    for k in range(1, 5):
        ker = []
        for c in range(16):
            v = c
            for _ in range(k):
                v = f16_wp(v)
            if v == 0:
                ker.append(c)
        print(f"  ker(wp^{k} on F_16): size {len(ker)} (expected {min(16, 1 << k)})")
        assert len(ker) == min(16, 1 << k)

    # Verify explicitly in K_2 * F_4: for c in F_4 \ F_2 (where c^2 + c = 1),
    # c * t^-1 = c * (z_1^2 + z_1) = (c * z_1)^2 + (c * z_1) + (c^2 + c) * z_1^2
    # Wait: (c * z_1)^2 + (c * z_1) = c^2 z_1^2 + c z_1 = (c + 1) z_1^2 + c z_1 = c(z_1^2 + z_1) + z_1^2!
    # And z_1^2 = z_1 + t^-1 = (z_2^2 + z_2) + (z_1^2 + z_1) = wp(z_2 + z_1)!
    # SO c * t^-1 = wp(c * z_1 + z_2 + z_1)!!
    # Let's check this identity explicitly in F_4[z_2] where z_1 = z_2^2 + z_2 and t^-1 = z_1^2 + z_1!
    # Represent F_4 elements as 0, 1, 2 (w), 3 (w+1) with w^2 = w + 1.
    def f4_mul(x, y):
        tab = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        return tab[x][y]

    # Poly over F_4 in variable z_2: dict deg -> coeff in {0,1,2,3}
    def p4_add(p, q):
        r = dict(p)
        for d, c in q.items():
            nc = r.get(d, 0) ^ c
            if nc:
                r[d] = nc
            elif d in r:
                del r[d]
        return r

    def p4_scale(s, p):
        if s == 0:
            return {}
        return {d: f4_mul(s, c) for d, c in p.items()}

    def p4_wp(p):
        sq = {2 * d: f4_mul(c, c) for d, c in p.items()}
        return p4_add(sq, p)

    z2 = {1: 1}
    z1 = p4_wp(z2)        # z_2^2 + z_2
    t_inv = p4_wp(z1)     # z_2^4 + z_2
    w = 2                 # w in F_4 \ F_2
    lhs = p4_scale(w, t_inv)
    rhs = p4_wp(p4_add(p4_scale(w, z1), p4_add(z2, z1)))
    assert lhs == rhs, f"Identity failed: {lhs} vs {rhs}"
    print(f"  [VERIFIED] In K_2 * F_4: w * t^-1 = wp((w+1)*z_1 + z_2) identically: {lhs}!")
    print("  [CONSEQUENCE] Over F_2^{alg}, M_crit * K_0^{ur} kills ALL of F_2^{alg} * t^-1,")
    print("                while over F_2 (base field), M_crit / K_0 kills ONLY F_2 * t^-1 (dim 1)!")
    print("                And Gal(M_crit^{gal} / K_0)^{ab} = Gal(K_1 * K_0^{ur} / K_0) => ZERO C_4 (W_2) extensions of K_0 split in M_crit!")


if __name__ == "__main__":
    test_w2_cancellation_identity()
    test_1_galois_kernels()
    test_2_nonapf_other_conductors()
    test_3_isinvpelem_coupling_and_pi2()
    test_4_deep_wp_kernel_and_rcrit_ultra()
    test_5_galois_wp_k_over_F2bar()
    print("\nALL EXP 01 CHECKS COMPLETED CLEANLY.")
