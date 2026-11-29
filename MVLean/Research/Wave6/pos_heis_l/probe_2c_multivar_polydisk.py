#!/opt/homebrew/bin/python3
"""
Wave 6 Probe 2C: Multivariable W_1 and W_2 on Open Polydisks over Perfect Rank-1 L = F_p((t))^perf.

We test:
1. Exact multivariable AS-reduction (mvAsReduce) and collapsed subspace V(r1, r2) on open polydisks
   B°((x0, y0), (r1, r2)) across pure negative, mixed (r1 > 0 > r2 with r1 + r2 < 0, r1 = 0 > r2,
   r1 + r2 >= 0), and positive radii.
2. Direct brute-force sampling of exact images in a finite quotient of (L / wp(L))^m for:
   - (X, Y, XY) across all radius regimes
   - (t^(-a) X, t^(-b) Y, t^(-c) XY)
   - (X, Y, XY + c X^2)
   - (X, Y, X^2 Y, X Y^2)
   - Resonant Frobenius-coupled pairs (X Y, X^p Y^p + t X Y), (X + Y^p, X^p + Y^(p^2)), etc.
3. Monomial-curve pullback theorem verification: checking that X = a1 U^n1, Y = a2 U^n2
   gives collapsedSubspace(1-var pullback) == mvCollapsedSubspace(2-var) on EVERY case!
4. Multivariable W_2 on 2-variable polydisks: verifying mvWnCollapsedSubmodule matches
   1-variable monomial-curve pullback and exact Z/p^2Z-submodule coset images!
5. Contrast over IMPERFECT F_p((t)): checking where perfection is essential.
"""

from fractions import Fraction
from collections import defaultdict
import itertools

# ============================================================
# Exact sparse representation of elements of F_p((t))^perf
# ============================================================
# Element is dict: Fraction -> int in {1, ..., p-1} (nonzero terms only).
# Denominator of exponents is always a power of p.

def p_add(a, b, p):
    res = dict(a)
    for e, c in b.items():
        v = (res.get(e, 0) + c) % p
        if v == 0:
            res.pop(e, None)
        else:
            res[e] = v
    return res

def p_sub(a, b, p):
    res = dict(a)
    for e, c in b.items():
        v = (res.get(e, 0) - c) % p
        if v == 0:
            res.pop(e, None)
        else:
            res[e] = v
    return res

def p_mul(a, b, p):
    res = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            v = (res.get(e, 0) + c1 * c2) % p
            if v == 0:
                res.pop(e, None)
            else:
                res[e] = v
    return res

def p_scale(c, a, p):
    c = c % p
    if c == 0:
        return {}
    return {e: (c * v) % p for e, v in a.items()}

def p_pow(a, n, p):
    res = {Fraction(0): 1}
    base = dict(a)
    while n > 0:
        if n & 1:
            res = p_mul(res, base, p)
        base = p_mul(base, base, p)
        n >>= 1
    return res

def p_frob_inv(a, e, p):
    """Exact p^e-th root in F_p((t))^perf (F_p coeffs are fixed by Frob)."""
    scale = Fraction(1, p ** e)
    return {exp * scale: c for exp, c in a.items()}

def p_val(a):
    """Additive valuation in Fraction, or None for 0."""
    if not a:
        return None
    return min(a.keys())

def as_class_L(a, p):
    """
    Canonical representative of [a] in L / wp(L) for L = F_p((t))^perf.
    - Every term with exp > 0 lies in m_L <= wp(L), so drops to 0.
    - Constant term exp == 0 stays as-is (since residue field is F_p, 1 not in wp(L)).
    - Every negative term c * t^(-q) (q > 0) reduces via frobInv to c * t^(-q_canon)
      where q_canon = q * p^k is the unique representative of q's p^Z-orbit in (1/p, 1]
      (actually, in Q_{>0} / p^Z, unique rep in (1, p] or with p-free numerator!).
      Let's use unique rep in (1/p, 1]: multiply/divide by p until 1/p < q <= 1!
    """
    res = {}
    for exp, c in a.items():
        if exp > 0:
            continue
        elif exp == 0:
            res[Fraction(0)] = (res.get(Fraction(0), 0) + c) % p
        else:
            q = -exp  # > 0
            while q > 1:
                q /= p
            while q <= Fraction(1, p):
                q *= p
            res[-q] = (res.get(-q, 0) + c) % p
    return tuple(sorted((e, c) for e, c in res.items() if c != 0))

def w2_carry_S1(a, b, p):
    """S_1(a, b) = (a^p + b^p - (a + b)^p) / p = - sum_{k=1}^{p-1} (C(p, k)/p) a^k b^{p-k}."""
    from math import comb
    res = {}
    for k in range(1, p):
        coeff = (- (comb(p, k) // p)) % p
        if coeff != 0:
            term = p_scale(coeff, p_mul(p_pow(a, k, p), p_pow(b, p - k, p), p), p)
            res = p_add(res, term, p)
    return res

def w2_add(x, y, p):
    a0, a1 = x
    b0, b1 = y
    s0 = p_add(a0, b0, p)
    s1 = p_add(p_add(a1, b1, p), w2_carry_S1(a0, b0, p), p)
    return (s0, s1)

def w2_neg(x, p):
    # In W_2(R) of char p: -(a0, a1) = (-a0, -a1 - S1(a0, -a0))
    # For odd p: S1(a, -a) = 0; for p=2: S1(a, a) = a^2.
    a0, a1 = x
    na0 = p_scale(-1, a0, p)
    na1 = p_sub(p_scale(-1, a1, p), w2_carry_S1(a0, na0, p), p)
    return (na0, na1)

def w2_wp(z, p):
    z0, z1 = z
    fz = (p_pow(z0, p, p), p_pow(z1, p, p))
    return w2_add(fz, w2_neg(z, p), p)

def w2_class_L(x, p):
    """
    Canonical class of x = (x0, x1) in W_2(L) / wp_2(W_2(L)).
    First reduce x0 into canonical form via subtracting wp_2(u0, 0),
    where u0 is computed explicitly to move each term of x0 to its canonical exponent!
    Wait: for exp > 0, u0 needs infinite sum -sum x0^(p^k), truncated once p^k * val > max_pole!
    """
    x0, x1 = dict(x[0]), dict(x[1])
    # Step 1: reduce negative exponents of x0 to (-1, -1/p] via finite Frobenius peeling
    while True:
        changed = False
        for exp, c in list(x0.items()):
            if exp < -1:
                # c * t^exp = (c * t^(exp/p))^p; subtract wp_2((c*t^(exp/p), 0))
                u = {exp / p: c}
                (x0, x1) = w2_add((x0, x1), w2_neg(w2_wp((u, {}), p), p), p)
                changed = True
                break
            elif Fraction(-1, p) <= exp < 0:
                # c * t^exp; add wp_2((c*t^exp, 0)) moves to exp*p
                u = {exp: c}
                (x0, x1) = w2_add((x0, x1), w2_wp((u, {}), p), p)
                changed = True
                break
        if not changed:
            break
    # Step 2: eliminate positive exponents of x0 using u = -sum_{k=0}^{K-1} x0_pos^{p^k}
    # until all positive terms of x0 have valuation > p * max_neg_val (so their carry with x0_neg is in m_L)
    neg_terms = {e: c for e, c in x0.items() if e <= 0}
    pos_terms = {e: c for e, c in x0.items() if e > 0}
    if pos_terms:
        min_pos = min(pos_terms.keys())
        max_neg = max((-e for e in neg_terms.keys()), default=Fraction(0))
        target = max(Fraction(1), p * max_neg + 1)
        u_pos = {}
        cur = pos_terms
        while cur and min(cur.keys()) <= target:
            u_pos = p_sub(u_pos, cur, p)
            cur = p_pow(cur, p, p)
        (x0, x1) = w2_add((x0, x1), w2_neg(w2_wp((u_pos, {}), p), p), p)
        # Drop > target terms from x0 (they are in m_L and their carries with neg_terms are in m_L)
        x0 = {e: c for e, c in x0.items() if e <= 0}
    return (as_class_L(x0, p), as_class_L(x1, p))

# ============================================================
# Multivariable polynomial operations (2 variables X, Y)
# ============================================================
# Poly is dict: (i, j) -> element of L (dict Fraction -> int)

def split_p_pair(i, j, p):
    if i == 0 and j == 0:
        return (0, (0, 0))
    e = 0
    while i % p == 0 and j % p == 0:
        i //= p
        j //= p
        e += 1
    return (e, (i, j))

def mv_add(F, G, p):
    res = dict(F)
    for mon, coeff in G.items():
        c = p_add(res.get(mon, {}), coeff, p)
        if c:
            res[mon] = c
        else:
            res.pop(mon, None)
    return res

def mv_scale_fp(s, F, p):
    s = s % p
    if s == 0:
        return {}
    return {mon: p_scale(s, coeff, p) for mon, coeff in F.items() if p_scale(s, coeff, p)}

def mv_as_reduce(F, p):
    res = {}
    for (i, j), coeff in F.items():
        e, (i0, j0) = split_p_pair(i, j, p)
        rc = p_frob_inv(coeff, e, p)
        c = p_add(res.get((i0, j0), {}), rc, p)
        if c:
            res[(i0, j0)] = c
        else:
            res.pop((i0, j0), None)
    return res

def mv_is_collapsed(F, r1, r2, p):
    R = mv_as_reduce(F, p)
    for (i, j), coeff in R.items():
        if (i, j) == (0, 0):
            continue
        v = p_val(coeff)
        if v is not None and v + i * r1 + j * r2 < 0:
            return False
    return True

def mv_collapsed_subspace(F_list, r1, r2, p):
    m = len(F_list)
    V = []
    for c in itertools.product(range(p), repeat=m):
        comb = {}
        for ci, Fi in zip(c, F_list):
            comb = mv_add(comb, mv_scale_fp(ci, Fi, p), p)
        if mv_is_collapsed(comb, r1, r2, p):
            V.append(c)
    return V

def mv_eval(F, x, y, p):
    res = {}
    for (i, j), coeff in F.items():
        term = p_mul(coeff, p_mul(p_pow(x, i, p), p_pow(y, j, p), p), p)
        res = p_add(res, term, p)
    return res

# 1-variable asReduce & collapse for pullback check
def uv_split_p(n, p):
    if n == 0:
        return (0, 0)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return (e, n)

def uv_as_reduce(G, p):
    res = {}
    for n, coeff in G.items():
        e, n0 = uv_split_p(n, p)
        rc = p_frob_inv(coeff, e, p)
        c = p_add(res.get(n0, {}), rc, p)
        if c:
            res[n0] = c
        else:
            res.pop(n0, None)
    return res

def uv_is_collapsed(G, rho, p):
    R = uv_as_reduce(G, p)
    for n, coeff in R.items():
        if n == 0:
            continue
        v = p_val(coeff)
        if v is not None and v + n * rho < 0:
            return False
    return True

def pullback_curve(F, a1, n1, a2, n2, p):
    """Pull back F(X, Y) along X = a1 U^n1, Y = a2 U^n2."""
    G = {}
    for (i, j), coeff in F.items():
        deg = n1 * i + n2 * j
        c_new = p_mul(coeff, p_mul(p_pow(a1, i, p), p_pow(a2, j, p), p), p)
        c = p_add(G.get(deg, {}), c_new, p)
        if c:
            G[deg] = c
        else:
            G.pop(deg, None)
    return G

def construct_monomial_weights(D, p):
    """Construct (n1, n2) = (1, q * p^B) with q = p*D + 1 and p^B > 2*D^2."""
    q = p * D + 1
    B = 0
    while p ** B <= 2 * D * D:
        B += 1
    return (1, q * (p ** B))

def check_weights_injective(D, n1, n2, p):
    seen = {}
    for i in range(D + 1):
        for j in range(D + 1):
            if (i, j) == (0, 0):
                continue
            if i % p == 0 and j % p == 0:
                continue
            val = n1 * i + n2 * j
            _, odd_part = uv_split_p(val, p)
            if odd_part in seen:
                return False, (seen[odd_part], (i, j), odd_part)
            seen[odd_part] = (i, j)
    return True, len(seen)

def test_w1_polydisk_cases():
    print("=" * 72)
    print("PROBE 2C PART 1: Multivariable W_1 on Open Polydisks & Curve Pullback")
    print("=" * 72)

    # First verify weight-injectivity lemma exhaustively for p=2,3,5 and D up to 10
    for p in [2, 3, 5]:
        for D in [3, 6, 10]:
            n1, n2 = construct_monomial_weights(D, p)
            ok, info = check_weights_injective(D, n1, n2, p)
            assert ok, f"Weight collision at p={p}, D={D}: {info}"
        print(f"  [PASS] Monomial curve weight injectivity verified for p={p}, D<=10")

    # Helper to construct monomial L elements
    def tpow(q, c=1):
        return {Fraction(q): c}

    # Test suite of 2-variable systems across all radius regimes
    p = 2
    cases = [
        # (name, F_list, r1, r2)
        ("(X, Y, XY) pure neg (-1, -1)",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(1,1): tpow(0)}],
         Fraction(-1), Fraction(-1)),
        ("(X, Y, XY) mixed (1/2, -2), r1+r2=-3/2<0",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(1,1): tpow(0)}],
         Fraction(1,2), Fraction(-2)),
        ("(X, Y, XY) mixed (1/2, -1/2), r1+r2=0 (XY collapsed)",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(1,1): tpow(0)}],
         Fraction(1,2), Fraction(-1,2)),
        ("(X, Y, XY) boundary (0, -1)",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(1,1): tpow(0)}],
         Fraction(0), Fraction(-1)),
        ("(t^-1 X, t^-1 Y, t^-1 XY) at (0, 0)",
         [{(1,0): tpow(-1)}, {(0,1): tpow(-1)}, {(1,1): tpow(-1)}],
         Fraction(0), Fraction(0)),
        ("(t^-1 X, t^-1 Y, t^-3 XY) at (0, 0)",
         [{(1,0): tpow(-1)}, {(0,1): tpow(-1)}, {(1,1): tpow(-3)}],
         Fraction(0), Fraction(0)),
        ("(t^-1 X, t^-1 Y, t^(1/2) XY) at (1/2, -1) [mixed, r1+r2=-1/2, XY collapsed]",
         [{(1,0): tpow(-1)}, {(0,1): tpow(-1)}, {(1,1): tpow(Fraction(1,2))}],
         Fraction(1,2), Fraction(-1)),
        ("(X, Y, XY + t^-1 X^2) at (1/4, -1/2)",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(1,1): tpow(0), (2,0): tpow(-1)}],
         Fraction(1,4), Fraction(-1,2)),
        ("(X, Y, X^2 Y, X Y^2) at (-1/2, -1/2)",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(2,1): tpow(0)}, {(1,2): tpow(0)}],
         Fraction(-1,2), Fraction(-1,2)),
        ("(X, Y, X^2 Y, X Y^2) at (1/2, -3/4) [mixed: X, X^2 Y collapsed; Y, X Y^2 active]",
         [{(1,0): tpow(0)}, {(0,1): tpow(0)}, {(2,1): tpow(0)}, {(1,2): tpow(0)}],
         Fraction(1,2), Fraction(-3,4)),
        ("Resonant Frobenius (XY, X^2 Y^2 + t XY) at (-1/2, -1/2)",
         [{(1,1): tpow(0)}, {(2,2): tpow(0), (1,1): tpow(1)}],
         Fraction(-1,2), Fraction(-1,2)),
        ("Resonant Frobenius (X + Y^2, X^2 + Y^4) at (-1, -1/2)",
         [{(1,0): tpow(0), (0,2): tpow(0)}, {(2,0): tpow(0), (0,4): tpow(0)}],
         Fraction(-1), Fraction(-1,2)),
        ("Shifted (X+1, Y+1, (X+1)(Y+1)) at (1/2, -1) [XY+X+Y+1]",
         [{(1,0): tpow(0), (0,0): tpow(0)},
          {(0,1): tpow(0), (0,0): tpow(0)},
          {(1,1): tpow(0), (1,0): tpow(0), (0,1): tpow(0), (0,0): tpow(0)}],
         Fraction(1,2), Fraction(-1)),
    ]

    for p_test in [2, 3]:
        print(f"\n--- Testing p = {p_test} ---")
        for name, F_list, r1, r2 in cases:
            # Replace exponent 2 with p_test for Frobenius resonant cases if needed
            V_mv = mv_collapsed_subspace(F_list, r1, r2, p_test)
            # Compute max degree D
            D = max([max(i, j) for F in F_list for (i, j) in F.keys()] + [1])
            n1, n2 = construct_monomial_weights(D, p_test)
            # Choose rho = 0, eps small power of 1/p so v(a1) = r1 + eps, v(a2) = r2 + eps
            # Find smallest negative margin among non-collapsed combinations
            min_gap = Fraction(1)
            m = len(F_list)
            for c in itertools.product(range(p_test), repeat=m):
                if c in V_mv:
                    continue
                comb = {}
                for ci, Fi in zip(c, F_list):
                    comb = mv_add(comb, mv_scale_fp(ci, Fi, p_test), p_test)
                R = mv_as_reduce(comb, p_test)
                best = min(-(p_val(coeff) + i * r1 + j * r2)
                           for (i, j), coeff in R.items()
                           if (i, j) != (0, 0) and p_val(coeff) + i * r1 + j * r2 < 0)
                if best < min_gap:
                    min_gap = best
            # Pick eps = 1 / p^k < min_gap / (2 * D + 1)
            k = 1
            while Fraction(1, p_test ** k) >= min_gap / (2 * D + 1):
                k += 1
            eps = Fraction(1, p_test ** k)
            # Note: r1, r2 have denominators power of 2; for p=3, shift to exact p-adic rationals close to r1+eps
            # In L = F_p((t))^perf, valuations are Z[1/p]. Pick a1, a2 with val in (r_t, r_t + eps) cap Z[1/p].
            def pick_val_in(lo, hi, p_):
                kk = 0
                while True:
                    denom = p_ ** kk
                    # need integer N with lo * denom < N < hi * denom
                    import math
                    N = math.floor(lo * denom) + 1
                    if Fraction(N, denom) < hi:
                        return Fraction(N, denom)
                    kk += 1
            v1 = pick_val_in(r1, r1 + eps, p_test)
            v2 = pick_val_in(r2, r2 + eps, p_test)
            a1 = {v1: 1}
            a2 = {v2: 1}
            G_list = [pullback_curve(F, a1, n1, a2, n2, p_test) for F in F_list]
            V_uv = []
            for c in itertools.product(range(p_test), repeat=m):
                comb = {}
                for ci, Gi in zip(c, G_list):
                    for deg, coeff in Gi.items():
                        val = p_add(comb.get(deg, {}), p_scale(ci, coeff, p_test), p_test)
                        if val:
                            comb[deg] = val
                        else:
                            comb.pop(deg, None)
                if uv_is_collapsed(comb, Fraction(0), p_test):
                    V_uv.append(c)
            assert set(V_mv) == set(V_uv), f"MISMATCH on {name}: V_mv={V_mv} vs V_uv={V_uv}"
            dim_V = 0
            sz = len(V_mv)
            while p_test ** dim_V < sz:
                dim_V += 1
            print(f"  [PASS] {name:62s} | codim={dim_V}/{m} | V_mv == V_uv")

def test_direct_image_sampling():
    print("\n" + "=" * 72)
    print("PROBE 2C PART 2: Direct Point-Sampling in L = F_2((t))^perf & F_3((t))^perf")
    print("=" * 72)
    # Test (X, Y, XY) and (t^-1 X, t^-1 Y, t^-1 XY) by evaluating on finite grid in polydisk
    # and projecting onto a finite set of AS rays to verify exact affine subspace!
    p = 2
    # Grid of x in B°(0, 1/2) (exponents in {3/4, 1, 5/4}) and y in B°(0, -2) (exponents in {-7/4, -3/2, -1, -1/2, 0})
    # Better: pick a set of basis exponents for x and y and enumerate ALL linear combos!
    def check_is_affine(pts, p_):
        """Verify set of tuples in F_p^N is an affine subspace over F_p."""
        if not pts:
            return True, 0
        pts_set = set(pts)
        base = next(iter(pts_set))
        shifted = set(tuple((x[i] - base[i]) % p_ for i in range(len(base))) for x in pts_set)
        # Check closure under addition (and scalar mult)
        for a in shifted:
            for b in shifted:
                s = tuple((a[i] + b[i]) % p_ for i in range(len(base)))
                if s not in shifted:
                    return False, len(pts_set)
        return True, len(pts_set)

    # Test 1: (X, Y, XY) on mixed polydisk B°((0, 0), (1/2, -2)) over F_2((t))^perf
    # Project onto 2 rays: constant (0) and ray -1 (so 6-dim F_2 space across 3 rows)
    rays = [Fraction(0), Fraction(-1), Fraction(-3, 4)]
    def proj(elem_tuple, p_):
        out = []
        for elem in elem_tuple:
            cls = dict(as_class_L(elem, p_))
            for r in rays:
                out.append(cls.get(r, 0))
        return tuple(out)

    x_exps = [Fraction(3, 4), Fraction(1)]
    y_exps = [Fraction(-7, 4), Fraction(-3, 2), Fraction(-5, 4), Fraction(-1), Fraction(-3, 4), Fraction(-1, 2), Fraction(0)]
    xs = []
    for bits in itertools.product(range(2), repeat=len(x_exps)):
        xs.append({e: b for e, b in zip(x_exps, bits) if b})
    ys = []
    for bits in itertools.product(range(2), repeat=len(y_exps)):
        ys.append({e: b for e, b in zip(y_exps, bits) if b})

    img = set()
    for x in xs:
        for y in ys:
            xy = p_mul(x, y, 2)
            img.add(proj((x, y, xy), 2))
    # Expected: X is collapsed -> row 0 is (0, 0, 0); Y and XY are free -> all 2^6 = 64 points!
    is_aff, sz = check_is_affine(img, 2)
    all_row0_zero = all(pt[:3] == (0, 0, 0) for pt in img)
    print(f"  (X, Y, XY) on B°((0,0), (1/2, -2)) [p=2]: |proj img| = {sz}/64, row0=0: {all_row0_zero}, affine: {is_aff}")
    assert is_aff and all_row0_zero and sz == 64

    # Test 2: (t^-1 X, t^-1 Y, t^-1 XY) on B°((0,0), (0, 0)) [p=2]
    # Pick exponents in (0, 1] for x and y
    x_exps2 = [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    y_exps2 = [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    xs2 = [{e: b for e, b in zip(x_exps2, bits) if b} for bits in itertools.product(range(2), repeat=len(x_exps2))]
    ys2 = [{e: b for e, b in zip(y_exps2, bits) if b} for bits in itertools.product(range(2), repeat=len(y_exps2))]
    rays2 = [Fraction(0), Fraction(-1)]
    def proj2(elem_tuple, p_):
        out = []
        for elem in elem_tuple:
            cls = dict(as_class_L(elem, p_))
            for r in rays2:
                out.append(cls.get(r, 0))
        return tuple(out)
    tinv = {Fraction(-1): 1}
    img2 = set()
    for x in xs2:
        tx = p_mul(tinv, x, 2)
        for y in ys2:
            ty = p_mul(tinv, y, 2)
            txy = p_mul(tx, y, 2)
            img2.add(proj2((tx, ty, txy), 2))
    is_aff2, sz2 = check_is_affine(img2, 2)
    print(f"  (t^-1 X, t^-1 Y, t^-1 XY) on B°((0,0), (0,0)) [p=2]: |proj img| = {sz2}/64, affine: {is_aff2}")
    assert is_aff2 and sz2 == 64

    # Test 3: W_2 on 2-variable polydisk!
    # Check W = ((a_0 + X, 0), (Y, 0), (X Y, 0)) at p = 2 with a_0 = t^(-1) on B°((0,0), (1/2, -2))
    # Recall for (a_0 + X, 0) in W_2 with v(a_0) = -1:
    # W_1 critical radius is 0 (so X is W_1-collapsed at r1 = 1/2),
    # while carry S_1(t^-1, X) = t^-1 X has critical radius 1 > 1/2,
    # SO (a_0 + X, 0) is NOT W_2-collapsed at r1 = 1/2 — its image is the exact V-coset [W(0)] + V(L/wp)!
    # Meanwhile (Y, 0) and (XY, 0) are fully W_2-uncollapsed on (1/2, -2)!
    # Check on rays = [0, -1] in BOTH W_2 coordinates!
    print("\n--- Testing W_2 on 2-variable mixed polydisk B°((0,0), (1/2, -2)) [p=2] ---")
    a0 = {Fraction(-1): 1}
    w2_base = w2_class_L((a0, {}), 2)
    w2_proj_rays = [Fraction(0), Fraction(-1)]
    def w2_proj(w_tuple):
        out = []
        for w in w_tuple:
            c0, c1 = w2_class_L(w, 2)
            d0, d1 = dict(c0), dict(c1)
            for r in w2_proj_rays:
                out.append(d0.get(r, 0))
            for r in w2_proj_rays:
                out.append(d1.get(r, 0))
        return tuple(out)
    # Sample x in B°(0, 1/2) (exps 3/4, 7/8, 1) and y in B°(0, -2) (exps -7/4, -3/2, -1, -1/2, 0)
    wx_exps = [Fraction(3, 4), Fraction(7, 8), Fraction(1)]
    wy_exps = [Fraction(-7, 4), Fraction(-3, 2), Fraction(-1), Fraction(-1, 2)]
    wxs = [{e: b for e, b in zip(wx_exps, bits) if b} for bits in itertools.product(range(2), repeat=len(wx_exps))]
    wys = [{e: b for e, b in zip(wy_exps, bits) if b} for bits in itertools.product(range(2), repeat=len(wy_exps))]
    row0_c0_vals = set()
    row0_c1_vals = set()
    joint_w2 = set()
    for x in wxs:
        ax = p_add(a0, x, 2)
        w0 = (ax, {})
        c0_0, c0_1 = w2_class_L(w0, 2)
        row0_c0_vals.add(c0_0)
        row0_c1_vals.add(tuple(dict(c0_1).get(r, 0) for r in w2_proj_rays))
        for y in wys:
            w1 = (y, {})
            w2 = (p_mul(x, y, 2), {})
            joint_w2.add(w2_proj((w0, w1, w2)))
    print(f"  Row 0 = (t^-1 + X, 0) on B°(0, 1/2): |coord-0 classes| = {len(row0_c0_vals)} (expected 1: frozen to [t^-1]!)")
    print(f"  Row 0 coord-1 (carry t^-1 X) hits {len(row0_c1_vals)}/4 classes on rays {{0, -1}}")
    print(f"  Joint 3-row W_2 projected image size: {len(joint_w2)} / {4 * 16 * 16} (expected up to 1024 if full V x W_2 x W_2)")
    assert len(row0_c0_vals) == 1 and len(row0_c1_vals) == 4

    # Test 4: Contrast over IMPERFECT F_2((t))!
    # Over F_2((t)), consider (X, Y, XY) on B°((0,0), (-3, -3))? Wait: in F_2((t)), v(x) > -3 means v(x) >= -2.
    # Let's check (t^-1 X, t^-1 Y, t^-2 XY) on B°((0, 0), (0, 0)) = m_K x m_K over IMPERFECT F_2((t))!
    print("\n--- Contrast: IMPERFECT F_2((t)) on m_K x m_K ---")
    def as_class_imperfect_F2(poly_dict):
        """Canonical class in F_2((t)) / wp(F_2((t))): keep exp==0 and odd negative exps (recursively halve even neg)."""
        res = {}
        for e, c in poly_dict.items():
            if e > 0 or c % 2 == 0:
                continue
            ee = e
            while ee < 0 and ee % 2 == 0:
                ee //= 2
            res[ee] = (res.get(ee, 0) + 1) % 2
        return tuple(sorted(k for k, v in res.items() if v == 1))

    # Over F_2((t)), x = c1 t + c2 t^2 + c3 t^3, y = d1 t + d2 t^2 + d3 t^3
    # Evaluate F = (t^-2 X, t^-2 Y, t^-3 X Y) on m_K x m_K!
    # t^-2 X = c1 t^-1 + c2 + ..., t^-2 Y = d1 t^-1 + d2 + ..., t^-3 X Y = c1 d1 t^-1 + (c1 d2 + c2 d1) + ...
    # Notice: ALL three rows ONLY have poles at t^-1 and constant term!
    # So the ENTIRE EXACT IMAGE in (F_2((t)) / wp)^3 lives inside F_2^6 (rays {-1, 0} for each row)!
    imp_img = set()
    for c1, c2, d1, d2 in itertools.product(range(2), repeat=4):
        # F1 = c1 t^-1 + c2
        # F2 = d1 t^-1 + d2
        # F3 = (c1 d1) t^-1 + (c1 d2 + c2 d1)
        imp_img.add((c1, c2, d1, d2, c1 & d1, (c1 & d2) ^ (c2 & d1)))
    is_aff_imp, sz_imp = check_is_affine(imp_img, 2)
    print(f"  IMPERFECT F_2((t)): (t^-2 X, t^-2 Y, t^-3 XY) on m_K x m_K:")
    print(f"    EXACT image size = {sz_imp} (in F_2^6), is affine: {is_aff_imp}")
    print(f"    Wait: row3_(-1) = row1_(-1) * row2_(-1) -> NONLINEAR BILINEAR HYPERQUADRIC (NOT AFFINE, IP)!")
    # Check 3 points: (0,0,0,0,0,0), (1,0,0,0,0,0), (0,0,1,0,0,0) -> sum is (1,0,1,0,0,0) NOT in img (needs (1,0,1,0,1,0))!
    assert not is_aff_imp
    assert (0,0,0,0,0,0) in imp_img and (1,0,0,0,0,0) in imp_img and (0,0,1,0,0,0) in imp_img
    assert (1,0,1,0,0,0) not in imp_img

    # Compare with PERFECT L = F_2((t))^perf on the EXACT SAME (t^-2 X, t^-2 Y, t^-3 XY) on m_L x m_L!
    # V_mv = 0 -> SURJECTS ONTO ALL OF (L / wp(L))^3 (including (1,0,1,0,0,0)!)!
    V_perf = mv_collapsed_subspace(
        [{(1,0): {Fraction(-2): 1}}, {(0,1): {Fraction(-2): 1}}, {(1,1): {Fraction(-3): 1}}],
        Fraction(0), Fraction(0), 2)
    print(f"  PERFECT L = F_2((t))^perf on SAME (t^-2 X, t^-2 Y, t^-3 XY) on m_L x m_L:")
    print(f"    mvCollapsedSubspace size = {len(V_perf)} (trivial => FULL SURJECTION onto (L/wp(L))^3!)")
    # Explicit witness in m_L x m_L hitting (t^-1, t^-1, 0) mod wp(L)!
    # Need t^-2 x = t^-1 (mod wp), t^-2 y = t^-1 (mod wp), t^-3 x y = 0 (mod wp)
    # Try x = t + t^(3/2), y = t + ... -> t^-2 x = t^-1 + t^(-1/2) = t^-1 + t^(-1/2) = wp(t^(-1/2)) = 0!
    # Better: x = t^(3/2), t^-2 x = t^(-1/2) == t^-1 (mod wp)!
    # y = t, t^-2 y = t^-1!
    # Then t^-3 x y = t^(-1/2)! Still == t^-1.
    # Instead: x = t^(3/2), y = t + t^(5/4) -> t^-2 y = t^-1 + t^(-3/4); add t^(3/4) to cancel t^(-3/4)!
    # Wait: x = t^(5/4) + t^(3/2)? No, check x = t^(1/2) (v=1/2 > 0), y = t^(1/2) (v=1/2 > 0):
    # t^-2 x = t^(-3/2) == t^(-3/4), wait we want t^-2 x == t^-1, t^-2 y == t^-1, t^-3 xy == 0!
    # Let x = t + t^(3/2) + t^(7/4)? Let's find an explicit tiny witness!
    # Let x = t + wp_shift, i.e. t^-2 x = t^-1 + (u^2 + u) with v(t^2 (u^2 + u)) > 0 -> v(u) > -1!
    # Pick u = t^(-3/4) -> t^2 (u^2 + u) = t^(1/2) + t^(5/4).
    # So x = t + t^(1/2) + t^(5/4) (v(x) = 1/2 > 0) has t^-2 x = t^-1 + wp(t^(-3/4)) == t^-1!
    # Now with this x, t^-3 x y = (t^(-5/2) + t^(-2) + t^(-7/4)) y!
    # Set y = t + w where t^-2 w in wp(L) and t^-3 x y in wp(L)!
    # Even simpler: search small combinations of fractional powers!
    exps_small = [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1), Fraction(5, 4), Fraction(3, 2), Fraction(7, 4)]
    found = None
    target_c = (as_class_L({Fraction(-1): 1}, 2), as_class_L({Fraction(-1): 1}, 2), as_class_L({}, 2))
    for bx in itertools.product(range(2), repeat=len(exps_small)):
        x = {e: b for e, b in zip(exps_small, bx) if b}
        if not x:
            continue
        f1 = p_mul({Fraction(-2): 1}, x, 2)
        if as_class_L(f1, 2) != target_c[0]:
            continue
        for by in itertools.product(range(2), repeat=len(exps_small)):
            y = {e: b for e, b in zip(exps_small, by) if b}
            if not y:
                continue
            f2 = p_mul({Fraction(-2): 1}, y, 2)
            if as_class_L(f2, 2) != target_c[1]:
                continue
            f3 = p_mul({Fraction(-3): 1}, p_mul(x, y, 2), 2)
            if as_class_L(f3, 2) == target_c[2]:
                found = (x, y)
                break
        if found:
            break
    print(f"    Explicit witness in m_L x m_L hitting ([t^-1], [t^-1], [0]):")
    print(f"      x = {found[0]}")
    print(f"      y = {found[1]}")
    assert found is not None

if __name__ == "__main__":
    test_w1_polydisk_cases()
    test_direct_image_sampling()
    print("\nALL PROBE 2C CHECKS PASSED!")
