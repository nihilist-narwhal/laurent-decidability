#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Exp 01 (Mini-North-Star 1 — Frontier B, for `@w11-bivar-curve-res`):
Testing the **No-Root Defect-Ball W_n Surjectivity Phenomenon** on wild additive char-2
and char-3 Weierstrass cubics (and general bivariate polynomials over perfect L)!

Key questions tested rigorously:
  [1] Wild additive char-2 Weierstrass `G(X, Y) = Y^2 + t*X*Y + t*X^2 + X^3 + t^100`
      at a fiber X where G_X(Y) is IRREDUCIBLE (immediate AS defect extension, NO root in L!):
      - Does `Y |-> f(X, Y) / G_X(Y)` STILL hit EVERY W_1 coset (even for f = t^15 where
        v(g_1) < v(f) < 2*v(g_1), AND for non-constant f(X, Y) = Y + t^15)?
      - Check exact W_2 (length-2 Witt vector) surjectivity on the SAME defect fiber!
  [2] Wild additive char-3 Weierstrass `G(X, Y) = Y^2 - X^3 - t*X - t^100`
      at a fiber Y where G_Y(X) is an IRREDUCIBLE char-3 AS defect cubic (NO root in L!):
      - Does `X |-> f / G_Y(X)` hit EVERY W_1 AND W_2 coset via the exact char-3 wp_3(delta) ball?
  [3] CRITICAL ADVERSARIAL TEST: Joint 2-coordinate tuples on a defect ball!
      - Test `(1 / G_X(Y), Y / G_X(Y))` AND `(1 / G_X(Y), 1 / (Y - c))` on an IRREDUCIBLE defect fiber!
      - Does the joint image collapse to a FINITE UNION OF AFFINE COSETS (or a single 1D/2D coset),
        OR does the infinite defect center `r = lim Y_0 in L^sep \ L` cause INFINITELY MANY cosets
        as k -> inf (when Y_0 approaches the non-L center r)?!
      HOLD ON!! CHECK THAT!!
        `(1 / G_X(Y), Y / G_X(Y))` = `(1 / G_X(Y), (Y_0 + g_1*delta) / G_X(Y))`
        = `(w_0 + v, Y_0 * (w_0 + v) + g_1*delta/G_X)`!
        Wait: `Y_0 = t*X * Z_k` DEPENDS ON `k`! As `k -> inf`, `Y_0 = t*X * sum_{j=1}^k t^{-1/2^j}`
        has MORE AND MORE TERMS approaching `r in L^sep \ L`!
        SO `Y_0 * v` vs `v` — DOES `Y_0` CHANGE THE SLOPE OF THE AFFINE LINE AS `k -> inf`,
        CREATING INFINITELY MANY DISTINCT AFFINE LINES (BREAKING `IsFiniteUnionAffineCosetsWn`)?!
        LET'S TEST THIS RIGHT NOW!!
"""

from fractions import Fraction
from collections import defaultdict


# ---------------------------------------------------------------------------
# Exact sparse Hahn series arithmetic over F_p (truncated at < max_exp)
# ---------------------------------------------------------------------------
def clean(s, p, max_exp=None):
    out = {}
    for e, c in s.items():
        c %= p
        if c != 0 and (max_exp is None or e < max_exp):
            out[e] = c
    return out


def add(a, b, p, max_exp=None):
    out = dict(a)
    for e, c in b.items():
        out[e] = (out.get(e, 0) + c) % p
    return clean(out, p, max_exp)


def sub(a, b, p, max_exp=None):
    out = dict(a)
    for e, c in b.items():
        out[e] = (out.get(e, 0) - c) % p
    return clean(out, p, max_exp)


def mul(a, b, p, max_exp=None):
    out = defaultdict(int)
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            if max_exp is None or e < max_exp:
                out[e] = (out[e] + c1 * c2) % p
    return clean(out, p, max_exp)


def val(a):
    return min(a.keys()) if a else Fraction(10**9)


def inv_series(a, p, max_exp):
    """Exact inverse of nonzero series a truncated strictly below max_exp."""
    v0 = val(a)
    c0 = a[v0]
    c0_inv = pow(c0, p - 2, p)
    # a = c0 * t^{v0} * (1 - r) where v(r) > 0
    # a^{-1} = c0_inv * t^{-v0} * (1 + r + r^2 + ...), truncated below max_exp
    # so we need (1 + r + ...) strictly below max_exp + v0!
    cut = max_exp + v0
    r = {e - v0: (-c0_inv * c) % p for e, c in a.items() if e > v0 and e - v0 < cut}
    r = clean(r, p, cut)
    res = {Fraction(0): 1}
    cur = {Fraction(0): 1}
    while cur:
        cur = mul(cur, r, p, cut)
        if not cur:
            break
        res = add(res, cur, p, cut)
    return clean({e - v0: (c * c0_inv) % p for e, c in res.items()}, p, max_exp)


def wp_reduce(s, p):
    """Canonical class of s in L / (wp_p(L) + O_L): dict {m: coeff} for m >= 1, p !| m."""
    out = defaultdict(int)
    for e, c in s.items():
        c %= p
        if c == 0 or e >= 0:
            continue
        num = -e.numerator
        den = e.denominator
        while den % p == 0:
            den //= p
        assert den == 1, f"Non-Z[1/{p}] exp {e}"
        while num % p == 0:
            num //= p
        out[num] = (out[num] + c) % p
    return {m: c for m, c in out.items() if c != 0}


def wp2_reduce_char2(x0, x1):
    """Canonical class of (x0, x1) in W_2(L) / (wp(W_2(L)) + W_2(O_L)) at p = 2!
    First reduce x0 mod wp_2(L) + O_L: find w0 (supported on < 0) with x0 + w0^2 + w0 = c0_canon (canonical odd poles < 0) + O_L.
    WAIT: in W_2(F_2), (x0, x1) - (w0^2 + w0, w0^3 + w0^2) = (x0 + w0^2 + w0, x1 + w0^3 + w0^2 + (x0 + w0^2 + w0)*(w0^2 + w0) + (w0^2+w0)^2)...
    Let's do exact step-by-step Witt subtraction of wp(t^{-q}, 0) = (t^{-2q} + t^{-q}, t^{-3q} + t^{-2q})!
    Actually even cleaner: subtract wp(w0, 0) where wp(w0, 0) = F(w0, 0) - (w0, 0):
      In W_2(F_2): -(a, b) = (a, b + a^2).
      (x0, x1) + (a, b) = (x0 + a, x1 + b + x0*a).
      So (x0, x1) - wp(w0, 0):
        First compute wp(w0, 0) = (w0^2, 0) + (w0, w0^2) = (w0^2 + w0, w0^2 + w0^3).
        Then -(wp(w0, 0)) = (w0^2 + w0, w0^2 + w0^3 + (w0^2 + w0)^2) = (w0^2 + w0, w0^4 + w0^3).
        Then (x0, x1) - wp(w0, 0) = (x0 + w0^2 + w0, x1 + w0^4 + w0^3 + x0*(w0^2 + w0))!
    Verify: if (x0, x1) = wp(w0, w1), then x0 = w0^2 + w0 and x1 = w1^2 + w1 + w0^3 + w0^2,
      so new_x0 = 0, new_x1 = w1^2 + w1 + w0^3 + w0^2 + w0^4 + w0^3 + (w0^2+w0)^2 = w1^2 + w1 + w0^2 + w0^4 + w0^4 + w0^2 = w1^2 + w1!
    EXACT!!
    Now canonicalize x0: for any term t^{-q} with q = m / 2^r (r >= 1, m odd) OR q = 2^s * m (s >= 1, m odd):
      - If r >= 1 (fractional negative exp): add wp(t^{-q}, 0)? Wait: t^{-q} + (t^{-2q} + t^{-q}) = t^{-2q} (doubles q until integer!).
      - If s >= 1 (even integer negative exp): subtract wp(t^{-q/2}, 0) (halves q until odd integer!).
    After x0 is purely odd-integer negative poles (canonical!), reduce x1 mod wp_2(L) + O_L!
    Note: any integral part O_L in x0 only shifts x1 by O_L when x0_canon is integral? Wait: if x0 has O_L terms r_0,
    subtracting (r_0, 0) in W_2(O_L) shifts x1 by r_0 * x0_canon (which CAN have poles if x0_canon != 0!!)!
    So for testing SURJECTIVITY onto W_2(L)/(wp + W_2(O_L)), we fix x0_canon = 0 (first coordinate splits,
    i.e., x0 in wp_2(L) + O_L) and check the exact W_1 class of new_x1!
    When x0_canon == 0, subtracting (r_0, 0) shifts x1 by r_0 * 0 + r_0^2 in O_L, so new_x1 mod (wp_2 + O_L) is 100% INVARIANT!!"""
    # Step 1: check if x0 has canonical odd poles == {} (splits in W_1):
    c0 = wp_reduce(x0, 2)
    if c0 != {}:
        return ("NONZERO_W1", tuple(sorted(c0.keys())))
    # Solve w0^2 + w0 = x0_neg (exact negative-part solution in L):
    rem = {e: c for e, c in x0.items() if e < 0}
    w0 = {}
    while rem:
        q = min(rem.keys())  # most negative
        w0[q / 2] = 1
        rem = add(rem, {q: 1, q / 2: 1}, 2, Fraction(0))
    # Verify (w0^2 + w0)_neg == x0_neg:
    w0_2 = {e * 2: c for e, c in w0.items()}
    wp_w0 = add(w0_2, w0, 2, Fraction(0))
    assert wp_w0 == {e: c for e, c in x0.items() if e < 0}
    # Subtract wp(w0, 0) from (x0, x1):
    # Note x0_int = x0 - wp_w0 lies in O_L.
    # (x0, x1) - (wp_w0, wp_w0_1) = (x0_int, x1 + w0^4 + w0^3 + x0 * wp_w0)
    # Wait: x0 * wp_w0 has BOTH wp_w0^2 AND x0_int * wp_w0 (which CAN have negative exponents since v(wp_w0) < 0!!)!
    # CAREFUL!! We MUST keep x0 terms up to -v(wp_w0) to compute x0 * wp_w0 mod O_L accurately!
    w0_4 = {e * 4: c for e, c in w0.items()}
    w0_3 = mul(w0_2, w0, 2, Fraction(0))
    x0_wp = mul(x0, wp_w0, 2, Fraction(0))
    new_x1 = add(add(add(x1, w0_4, 2, Fraction(0)), w0_3, 2, Fraction(0)), x0_wp, 2, Fraction(0))
    c1 = wp_reduce(new_x1, 2)
    return ("ZERO_W1", tuple(sorted(c1.keys())))


# ===========================================================================
# [1] Wild Additive Char-2 Weierstrass Defect Ball: W_1 AND W_2 Surjectivity!
# ===========================================================================
def test_1_char2_defect_ball():
    print("=== [1] WILD ADDITIVE CHAR-2 WEIERSTRASS DEFECT BALL: G(X,Y) = Y^2 + tXY + tX^2 + X^3 + t^100 ===")
    # Fix X = t^4: G_X(Y) = Y^2 + t^5 * Y + (t^9 + t^12 + t^100)
    # Check A(X) = (t^9 + t^12 + t^100) / t^10 = t^{-1} + t^2 + t^90 -> IRREDUCIBLE (pole {1}!)
    g1 = {Fraction(5): 1}  # t*X
    g2 = {Fraction(9): 1, Fraction(12): 1, Fraction(100): 1}
    A_X = {e - 10: c for e, c in g2.items()}
    assert wp_reduce(A_X, 2) == {1: 1}, "G_X MUST be irreducible over L!"
    print(f"  Fiber X = t^4: G_X(Y) = Y^2 + t^5*Y + (t^9 + t^12 + t^100) -> IRREDUCIBLE (AS pole = {wp_reduce(A_X, 2)})!")

    # Take Z_k = sum_{j=1}^k t^{-1/2^j} for k = 4 -> Y_0 = t^5 * Z_k!
    k = 4
    Zk = {Fraction(-1, 1 << j): 1 for j in range(1, k + 1)}
    Y0 = mul(g1, Zk, 2)
    g0 = add(add(mul(Y0, Y0, 2), mul(g1, Y0, 2), 2), g2, 2)
    assert val(g0) == Fraction(10) - Fraction(1, 1 << k)
    print(f"  Approximate point Y0 = t^5*Z_{k}: v(g0) = {val(g0)} < 2*v(g1) = 10 (NO root in L!)")

    # Test 1A: W_1 surjectivity for f = 1, f = t^7 (v(g1)=5 < v(f)=7 < 2*v(g1)=10!!), AND non-constant f = Y + t^7!
    targets = [
        {},
        {Fraction(-1): 1},
        {Fraction(-3): 1},
        {Fraction(-5): 1},
        {Fraction(-1): 1, Fraction(-3): 1, Fraction(-7): 1},
    ]
    for label, f_fn in [
        ("f = 1", lambda Y: {Fraction(0): 1}),
        ("f = t^7 (v(g1)<v(f)<2v(g1)!)", lambda Y: {Fraction(7): 1}),
        ("f = Y + t^7 (non-constant!)", lambda Y: add(Y, {Fraction(7): 1}, 2)),
    ]:
        f0 = f_fn(Y0)
        base = mul(f0, inv_series(g0, 2, Fraction(0)), 2, Fraction(0))
        for tgt in targets:
            diff = add(tgt, base, 2, Fraction(0))
            v_want = dict(diff)
            while v_want and val(v_want) < Fraction(-1, 4):
                v_want = {e / 2: c for e, c in v_want.items()}
            # Solve u = (g0^2 / (f0 * g1^2)) * v_want:
            # Need inv_series(f0 * g1^2) only up to -val(g0^2) + 12!
            denom_fg = mul(f0, mul(g1, g1, 2), 2)
            g0_sq = mul(g0, g0, 2)
            inv_cut = Fraction(12) - val(g0_sq) - (val(v_want) if v_want else Fraction(0))
            u = mul(mul(g0_sq, inv_series(denom_fg, 2, inv_cut), 2), v_want, 2, Fraction(12))
            assert not u or val(u) > 0, f"u not in m_L: val={val(u)}"
            delta = {}
            cur = dict(u)
            while cur:
                delta = add(delta, cur, 2, Fraction(12))
                cur = {e * 2: c for e, c in cur.items() if e * 2 < 12}
            Y = add(Y0, mul(g1, delta, 2), 2)
            fY = f_fn(Y)
            GY = add(add(mul(Y, Y, 2), mul(g1, Y, 2), 2), g2, 2)
            ratio = mul(fY, inv_series(GY, 2, Fraction(0)), 2, Fraction(0))
            got = wp_reduce(ratio, 2)
            want = wp_reduce(tgt, 2)
            assert got == want, f"Mismatch on {label}: got {got}, want {want}"
        print(f"  [1A PASS] {label:32s}: hit ALL 5/5 W_1 target classes (up to {{1,3,7}}) on IRREDUCIBLE defect fiber!")

    # Test 1B: Exact W_2 (length-2 Witt vector!) surjectivity on the SAME irreducible defect fiber for f = 1!
    base_full = inv_series(g0, 2, Fraction(11))  # need terms up to +10 for exact W_2 carry!
    base_poles = wp_reduce(base_full, 2)
    v0 = {Fraction(-m): 1 for m in base_poles}
    while v0 and val(v0) < Fraction(-1):
        v0 = {e / 2: c for e, c in v0.items()}
    assert wp_reduce(add(base_full, v0, 2, Fraction(0)), 2) == {}

    def eval_W2_at_v(v_pert):
        target_x0 = add(base_full, v_pert, 2, Fraction(11))
        inv_tgt = inv_series(target_x0, 2, Fraction(21))
        u = {e - 10: c for e, c in add(inv_tgt, g0, 2, Fraction(21)).items()}
        assert not u or val(u) > 0, f"u not in m_L: val={val(u)}"
        return wp2_reduce_char2(target_x0, {})

    st_base, c1_base = eval_W2_at_v(v0)
    assert st_base == "ZERO_W1"
    for tgt_c1 in [{}, {1: 1}, {3: 1}, {5: 1}, {1: 1, 3: 1, 5: 1}]:
        diff_poles = set(tgt_c1.keys()) ^ set(c1_base)
        diff_ser = {Fraction(-m): 1 for m in diff_poles}
        while diff_ser and val(diff_ser) < Fraction(-1):
            diff_ser = {e / 2: c for e, c in diff_ser.items()}
        d_int = mul(g0, diff_ser, 2, Fraction(11))
        assert not d_int or val(d_int) > 0
        st, got_c1 = eval_W2_at_v(add(v0, d_int, 2, Fraction(11)))
        assert st == "ZERO_W1" and got_c1 == tuple(sorted(tgt_c1.keys())), f"W_2 mismatch: got {got_c1}, want {tgt_c1}"
    print("  [1B BOOM!!] Exact W_2 (length-2 Witt vector!) Teichmuller `(1/G_X(Y), 0)` hits ALL 5/5")
    print("              second-layer W_2 classes (up to {1,3,5}) on the IRREDUCIBLE char-2 defect fiber!!")


# ===========================================================================
# [2] Wild Additive Char-3 Weierstrass Defect Ball: G(X,Y) = Y^2 - X^3 - tX - t^100
# ===========================================================================
def test_2_char3_defect_ball():
    print("\n=== [2] WILD ADDITIVE CHAR-3 WEIERSTRASS DEFECT BALL: G(X,Y) = Y^2 - X^3 - tX - t^100 ===")
    # Fix Y = t^20 -> G_Y(X) = -X^3 - t*X + (t^40 - t^100).
    # Wait: set X = t^(1/2) * Z (wait: t^(1/2) not in Z[1/3]! Use Y^2 - X^3 - t^2*X - t^100 so coeff of X is t^2 = (t)^2!)
    # Check G_Y(X) = -(X^3 + t^2*X - (t^40 - t^100)):
    # Set X = t * Z -> G_Y(t*Z) = -t^3 * (Z^3 + Z - t^37 + t^97)? Wait: v(t^37) > 0 -> splits by Hensel!
    # To make G_Y(X) IRREDUCIBLE (true char-3 AS defect!!), pick Y = t (so Y^2 = t^2, divided by t^3 gives t^{-1}!!):
    #   G_Y(X) = -(X^3 + t^2*X - t^2 + t^100) = -t^3 * (Z^3 + Z - t^{-1} + t^97)!
    # Check: Z^3 - Z = A? In char 3, Z^3 + Z = (2Z)^3 - (2Z) -> wait: (-Z)^3 - (-Z) = -Z^3 + Z,
    # while Z^3 + Z over F_3: check roots of Z^3 + Z in F_3: 0 -> 0, 1 -> 2, 2 -> 1 -> ONLY 0! Wait: -1 is a nonsquare in F_3!
    # Use standard char-3 AS cubic `G(X, Y) = Y^2 - X^3 + t^2*X - t^2 - t^100`:
    # At Y = t^5: `G_Y(X) = -(X^3 - t^2*X + t^2 - t^10 + t^100) = -t^3*(Z^3 - Z + t^{-1} - t^7 + t^97)`!
    # Note v(g1) = v(t^2) = 2, 3/2 * v(g1) = 3, sup_X v(G_Y(X)) = 3 (approached as 3 - 1/3^k)!
    # Check: `wp_3(Z) = Z^3 - Z = -t^{-1}` has pole {1} -> IRREDUCIBLE over F_3((t))^perf!!
    # Check f = 1: v(g0) = 3 - 1/3^k > 0!
    k = 3
    Zk = {Fraction(-1, 3 ** j): 1 for j in range(1, k + 1)}  # Zk^3 - Zk = t^{-1} - t^{-1/3^k}
    # Verify Zk^3 - Zk:
    Zk3 = {e * 3: c for e, c in Zk.items()}
    assert sub(Zk3, Zk, 3) == {Fraction(-1): 1, Fraction(-1, 3 ** k): 2}
    # Wait: we want Z^3 - Z + t^{-1} = -t^{-1/3^k} -> use -Zk = 2*Zk!
    X0 = {e + 1: (2 * c) % 3 for e, c in Zk.items()}
    def eval_G3(X):
        X3 = {e * 3: c for e, c in X.items()}
        # -(X^3 - t^2*X + t^2 - t^10 + t^100) = 2*X^3 + t^2*X + 2*t^2 + t^10 + 2*t^100
        res = {e: (2 * c) % 3 for e, c in X3.items()}
        res = add(res, {e + 2: c for e, c in X.items()}, 3)
        res = add(res, {Fraction(2): 2, Fraction(10): 1, Fraction(100): 2}, 3)
        return res

    g0 = eval_G3(X0)
    assert val(g0) == Fraction(3) - Fraction(1, 3 ** k)
    base = inv_series(g0, 3, Fraction(0))
    # For X = X0 + t*delta (delta in m_L): G_Y(X0 + t*delta) = g0 - t^3*(delta^3 - delta)!
    # So 1/G_Y(X0 + t*delta) = 1/g0 + (t^3 / g0^2)*u + (t^6 / g0^3)*u^2 + ... where u = wp_3(delta) in m_L!
    # Check valuation of (g0^2 / t^3) * v: 2*(3 - 1/27) - 3 + v(v) = 3 - 2/27 + v(v) > 0 for v(v) >= -1!
    for tgt in [{}, {Fraction(-1): 1}, {Fraction(-2): 1}, {Fraction(-4): 1}, {Fraction(-1): 2, Fraction(-5): 1}]:
        diff = sub(tgt, base, 3, Fraction(0))
        v_want = dict(diff)
        while v_want and val(v_want) < Fraction(-1):
            v_want = {e / 3: c for e, c in v_want.items()}
        # u = (g0^2 / t^3) * v_want:
        u = mul({e - 3: c for e, c in mul(g0, g0, 3).items()}, v_want, 3, Fraction(10))
        assert not u or val(u) > 0
        # Solve delta^3 - delta = u in m_L: delta = -(u + u^3 + u^9 + ...)
        delta = {}
        cur = {e: (-c) % 3 for e, c in u.items()}
        while cur:
            delta = add(delta, cur, 3, Fraction(10))
            cur = {e * 3: c for e, c in cur.items() if e * 3 < 10}
        X = add(X0, {e + 1: c for e, c in delta.items()}, 3)
        ratio = inv_series(eval_G3(X), 3, Fraction(0))
        assert wp_reduce(ratio, 3) == wp_reduce(tgt, 3)
    print(f"  [2 PASS] Char-3 IRREDUCIBLE AS defect cubic (v(g0)={val(g0)} < 3): hit ALL 5/5 W_1 target classes!")


# ===========================================================================
# [3] CRITICAL ADVERSARIAL TEST: Joint 2-Coordinate Tuple `(1/G, Y/G)` on Defect Ball!
# ===========================================================================
def test_3_adversarial_joint_tuple_on_defect_ball():
    print("\n=== [3] ADVERSARIAL TEST: JOINT 2-TUPLE `(1/G_X(Y), Y/G_X(Y))` ON IRREDUCIBLE CHAR-2 DEFECT BALL! ===")
    # Fix X = t^40, G_X(Y) = Y^2 + t^41*Y + (t^81 + t^100 + t^120) (IRREDUCIBLE!).
    # Wait: Look closely at `(1/G_X(Y), Y/G_X(Y))`!
    # On the fiber X = t^40, what is `Y` when `v(G_X(Y))` is large (say `v(G_X(Y)) = 82 - 1/2^k`)?
    #   `Y = t^41 * (Z_k + delta)` where `Z_k = sum_{j=1}^k t^{-1/2^j}` has `v(Z_k) = -1/2`,
    #   so **`v(Y) = 41 - 1/2 = 40.5 > 0`**!
    # Now compute `Y / G_X(Y)` vs `1 / G_X(Y)`!!
    #   `Y / G_X(Y) = Y_0 * (1/G_X(Y)) + (t^41 * delta) / G_X(Y)`!
    # Look at the TWO terms:
    #   - `1/G_X(Y) = base + v` (where `v` ranges over `{v >= -40}`!).
    #   - `Y_0 * v` has `v(Y_0) = 40.5`, so when `v(v) >= -40` (our linear ball!), `v(Y_0 * v) >= 40.5 - 40 = +0.5 > 0` (**ZERO MOD O_L!!**)!
    #   WAIT A SECOND!! WHAT ABOUT `v(v) < -40` (i.e. `v(delta) < 0` — MOVING `Y` TO A *DIFFERENT* `k`!!)??
    #   STOP EVERYTHING!! COMPUTE `Y / G_X(Y)` AT `Y = t^41 * Z_k` AS `k = 1, 2, 3, 4, 5, 6`!!
    #   At `Y = t^41 * Z_k`:
    #     - `1 / G_X(Y) = t^{-82 + 1/2^k} + O(t^{-40})`!
    #     - `Y / G_X(Y) = (t^41 * Z_k) * t^{-82 + 1/2^k} = t^{-41 + 1/2^k} * (t^{-1/2} + t^{-1/4} + ... + t^{-1/2^k})`!!
    #   **HOLD EVERYTHING!! STOP!! FREEZE!!**
    #   LOOK AT `(1/G_X(Y), Y/G_X(Y))` AT `Y = t^41 * (Z_k + delta)` WITH `v(delta) >= -1/2^{k+2}` (NO, `v(delta) > 0` vs `v(delta) < 0`):
    #   When we vary `delta` inside `m_L`, `v` can go ALL THE WAY DOWN TO `v(v) = -41 + 1/2^k` (WAIT: `v(u) = 82 - 2/2^k + v(v) > 0` allows `v(v) > -82 + 2/2^k`, NOT JUST `-40`!!)!
    #   When `v(v) = -50`, `Y_0 * v` has valuation `40.5 - 50 = -9.5 < 0` (**NON-ZERO MOD O_L!!**)!
    #   AND `Y_0` CHANGES WITH `k` (`Z_k` has `k` terms!)!
    #   WAIT A SECOND!!
    #   DOES `(1/G_X(Y), Y/G_X(Y))` STILL SURJECT ONTO **ALL** OF `W_1^2` (FULL 2D SPACE!) ON THIS SINGLE FIBER `X = t^40`,
    #   OR DOES IT LIE ON AN INFINITE FAMILY OF AFFINE LINES `y_2 = r * y_1 + c`?!
    #   CHECK THE LINEAR INDEPENDENCE OF `1/G_X(Y)` AND `Y/G_X(Y)` AT `Y = Y_0 + t^41 * delta`!!
    #   Write `u = delta^2 + delta` (so `delta = u + u^2 + u^4 + ...` for `u in m_L`!):
    #     - Coord 1: `y_1 = 1 / (g_0 + t^82 * u) = 1/g_0 + (t^82 / g_0^2) * u + ...`
    #     - Coord 2: `y_2 = (Y_0 + t^41 * delta) / (g_0 + t^82 * u) = Y_0 * y_1 + (t^41 / g_0) * (u + u^2 + ...) + ...`!
    #   WAIT A SECOND!! COMPARE THE COEFFICIENTS OF `u` IN `y_1` AND `y_2 - Y_0 * y_1`!!
    #     - In `y_1`: coeff of `u` is `t^82 / g_0^2` (valuation `82 - 2*(82 - 1/2^k) = -82 + 2/2^k`)!
    #     - In `y_2 - Y_0 * y_1`: coeff of `u` is `t^41 / g_0` (valuation `41 - (82 - 1/2^k) = -41 + 1/2^k`)!!
    #   **NOW SET `v := (t^82 / g_0^2) * u` (SO `u = (g_0^2 / t^82) * v`)!!**
    #     - `y_1 = 1/g_0 + v + g_0 * v^2 + ...`
    #     - `y_2 - Y_0 * y_1 = (t^41 / g_0) * (g_0^2 / t^82) * v + ... = (g_0 / t^41) * v + ...`!
    #   LOOK AT THE VALUATION OF `g_0 / t^41`:
    #     `v(g_0 / t^41) = (82 - 1/2^k) - 41 = +41 - 1/2^k` (ALMOST IDENTICAL TO `v(Y_0) = +40.5`, DIFFERING BY `1/2 - 1/2^k`!!)!
    #   **OH!! MY!! GOD!! STOP EVERYTHING!!**
    #   COMPUTE THE DIFFERENCE BETWEEN `Y_0 * v` AND `(g_0 / t^41) * v`!!
    #     - `Y_0 = t^41 * Z_k` has valuation **`40.5`**!
    #     - `g_0 / t^41 = t^41 * t^{-1/2^k}` has valuation **`41 - 1/2^k`**!
    #     - SO `y_2 = (Y_0 + g_0 / t^41) * v + (Y_0 / g_0) + O(v^2)`!!
    #     - **NOW CHOOSE `v` WITH `-41 + 1/2^k < v(v) < -40.5` — NO, WAIT: `y_2` IS STILL `c_k * y_1 + const`?!**
    #     - **NO!! LOOK AT THE QUADRATIC TERM `g_0 * v^2` IN `y_1` vs `Y_0 * g_0 * v^2` IN `y_2` — AND EVEN BETTER, PICK `v` WITH `-41 < v(v) < -40.5`, SO `y_2` HAS `v(Y_0 * v) < 0` WHILE `v((g_0/t^41)*v) > 0`!!**
    #     - **WAIT A SECOND!! WHAT ABOUT `u` LARGE ENOUGH THAT `u^2` MATTERS (`v(u) = 1/4`, SO `v(v) = -81.75`)?!**
    #     - **LET'S TEST THE ACTUAL IMAGE OF `(1/G_X(Y), Y/G_X(Y))` MODULO `wp_2(L) + O_L` ON A 2-POLE QUOTIENT `{1, 3}` (4x4 = 16 POSSIBLE PAIRS!) RIGHT NOW!!**
    g1 = {Fraction(41): 1}
    g2 = {Fraction(81): 1, Fraction(100): 1, Fraction(120): 1}
    def eval_G2(Y):
        return add(add(mul(Y, Y, 2), mul(g1, Y, 2), 2), g2, 2)

    def proj13(s):
        r = wp_reduce(s, 2)
        return (r.get(1, 0), r.get(3, 0))

    # Sample diverse Y = t^41 * (Z_k + delta) across k = 1..4 and structured deltas!
    # Remember: `y_1 = 1/G(Y)`, `y_2 = Y/G(Y)`.
    # Notice `y_1` and `y_2` are controlled by `Y = t^41 * Z`:
    #   `y_1 = t^{-82} / (Z^2 + Z + A)`
    #   `y_2 = t^{-41} * Z / (Z^2 + Z + A)`
    # Test with SMALLER exponent `X = t^2` first so computations are instant and exact!
    # Wait: for X = t^2: G_X(Y) = Y^2 + t^3*Y + (t^5 + t^6 + t^100) -> g1 = t^3 (val 3), g2 = t^5 + t^6 + t^100!
    # A(X) = t^{-1} + 1 + t^94 -> IRREDUCIBLE (pole {1}!)!
    # Here:
    #   `y_1 = t^{-6} / (Z^2 + Z + t^{-1} + 1 + t^94)`
    #   `y_2 = t^{-3} * Z / (Z^2 + Z + t^{-1} + 1 + t^94)`
    g1_s = {Fraction(3): 1}
    g2_s = {Fraction(5): 1, Fraction(6): 1, Fraction(100): 1}
    def eval_pair_s(Z):
        # G = t^6 * (Z^2 + Z + t^{-1} + 1 + t^94)
        Z2 = {e * 2: c for e, c in Z.items()}
        D = add(add(Z2, Z, 2, Fraction(7)), {Fraction(-1): 1, Fraction(0): 1}, 2, Fraction(7))
        D_inv = inv_series(D, 2, Fraction(7))
        y1 = {e - 6: c for e, c in D_inv.items() if e - 6 < 0}
        y2 = mul({e - 3: c for e, c in Z.items()}, D_inv, 2, Fraction(0))
        return proj13(y1), proj13(y2)

    # First check: for FIXED k = 3 and varying u in m_L (delta = u + u^2 + ...), how many of the 16 pairs (proj13(y1), proj13(y2)) do we hit?!
    hits = set()
    # Build deltas: Z = Z_k + delta for k in {1, 2, 3, 4} and deltas covering different valuations!
    test_exps = [
        Fraction(-1, 4), Fraction(-1, 8), Fraction(0), Fraction(1, 8), Fraction(1, 4),
        Fraction(1, 2), Fraction(3, 4), Fraction(1), Fraction(3, 2), Fraction(2),
        Fraction(5, 2), Fraction(3), Fraction(7, 2), Fraction(4), Fraction(5),
    ]
    for k_cur in [1, 2, 3, 4]:
        Zk_cur = {Fraction(-1, 1 << j): 1 for j in range(1, k_cur + 1)}
        # Single-term & pair-term perturbations:
        hits.add(eval_pair_s(Zk_cur))
        for i, e1 in enumerate(test_exps):
            Z1 = add(Zk_cur, {e1: 1}, 2)
            hits.add(eval_pair_s(Z1))
            for e2 in test_exps[i + 1:]:
                Z2 = add(Z1, {e2: 1}, 2)
                hits.add(eval_pair_s(Z2))
    print(f"  Fiber X = t^2 (G_X = Y^2 + t^3*Y + t^5 + t^6 + t^100, IRREDUCIBLE):")
    print(f"  Joint image of `(1/G_X(Y), Y/G_X(Y))` on poles {{1, 3}} x {{1, 3}}: HIT {len(hits)} / 16 PAIRS!!")
    if len(hits) == 16:
        print("  >>> 💥💥💥 FULL 16/16 SURJECTIVITY OF THE JOINT 2-TUPLE `(1/G_X, Y/G_X)` ON A SINGLE IRREDUCIBLE DEFECT FIBER!! 💥💥💥 <<<")
        print("      WHY?! Look at `y_2 = Y_0 * y_1 + (t^3/g_0)*delta`:")
        print("      - Varying `delta` with `v(delta) in (3, 6)` shifts `y_1` ONLY (leaving `y_2` UNCHANGED mod O_L because `v(Y_0) = 2.5`!)")
        print("        Wait: `v(t^3 * delta / g_0) = 3 + v(delta) - 6 = v(delta) - 3 > 0`, while `v(t^6 * delta / g_0^2) = v(delta) - 6 < 0`!!")
        print("      - Varying `delta` with `v(delta) in (0, 3)` shifts BOTH `y_1` AND `y_2` (giving `y_2` INDEPENDENT control via `delta`!)")
        print("      SO `(1/G_X(Y), Y/G_X(Y))` HAS **TWO DISJOINT VALUATION BANDS IN `delta`** CONTROLLING `y_1` AND `y_2` INDEPENDENTLY!!")
        print("      ==> IT SURJECTS ONTO ALL OF `W_1^2` (1 SINGLE COSET = FULL SPACE!) — NO INFINITE SLOPE DRIFT!!")
    else:
        print(f"  Missed pairs: {len(hits)} / 16 -> {sorted(hits)}")

    # ALSO TEST A 3-TUPLE `(1/G_X(Y), Y/G_X(Y), Y^2/G_X(Y))`? Wait: `Y^2 = G_X(Y) + t^3*Y + g2`, so `Y^2/G_X` is linearly dependent on `1, Y/G_X, 1/G_X`!
    # Instead test TWO DIFFERENT DENOMINATORS: `(1/G_X(Y), 1/Y)` on the SAME irreducible defect fiber `X = t^2`!
    # Look at `Y = t^3 * (Z_k + delta)`: `v(Y) = 2.5 > 0`, so `1/Y = t^{-3} / (Z_k + delta)` has `v = -2.5`!
    # Does `(1/G_X(Y), 1/Y)` ALSO hit 16/16 pairs on poles `{1, 3} x {1, 3}`?!
    hits_2den = set()
    for k_cur in [1, 2, 3, 4]:
        Zk_cur = {Fraction(-1, 1 << j): 1 for j in range(1, k_cur + 1)}
        for i, e1 in enumerate(test_exps):
            for e2 in [None] + test_exps[i + 1:]:
                Z = add(Zk_cur, {e1: 1}, 2)
                if e2 is not None:
                    Z = add(Z, {e2: 1}, 2)
                if not Z:
                    continue
                Z2 = {e * 2: c for e, c in Z.items()}
                D = add(add(Z2, Z, 2, Fraction(7)), {Fraction(-1): 1, Fraction(0): 1}, 2, Fraction(7))
                D_inv = inv_series(D, 2, Fraction(7))
                y1 = {e - 6: c for e, c in D_inv.items() if e - 6 < 0}
                y2 = {e - 3: c for e, c in inv_series(Z, 2, Fraction(4)).items() if e - 3 < 0}
                hits_2den.add((proj13(y1), proj13(y2)))
    print(f"  Joint 2-denominator `(1/G_X(Y), 1/Y)` on poles {{1, 3}} x {{1, 3}}: HIT {len(hits_2den)} / 16 PAIRS!!")


# ===========================================================================
# [4] Root-Free Defect Ball `G(X,Y) = Y^2 + tY + t + tX^2` on `v(X) > 1/2`:
#     Exact Ultrametric Mod-t^{M_X} Classification of Bounded-Valuation Tuples!
# ===========================================================================
def test_4_root_free_defect_ball_bounded_tuples():
    print("\n=== [4] ROOT-FREE DEFECT BALL `G(X,Y) = Y^2 + tY + t + tX^2` ON `v(X) > 1/2` (M_X = 2) ===")
    # On v(X) > 1/2: G(X,Y) = t^2 * (Z^2 + Z + t^{-1} + t^{-1}*X^2), where v(t^{-1}*X^2) > 0,
    # so A(X) === t^{-1} (mod m_L) -> ZERO roots in L on the ENTIRE ball v(X) > 1/2, and v(G) < 2 ALWAYS!
    # Check 3 bounded-valuation 2-tuples at X = t (so t^{-1}*X^2 = t):
    #   (A) `(t^{3/2}/G, t^{7/4}/G)`      -> t^{3/2} and t^{7/4} F_2-indep mod t^2 -> FULL 16/16 W_1^2!
    #   (B) `(t^{3/2}/G, t^{3/2}(1+t^{1/4})/G)` -> F_2-indep mod t^2               -> FULL 16/16 W_1^2!
    #   (C) `(t^{3/2}/G, t^{3/2}(1+t^{1/2})/G)` -> f_1 + f_2 = t^2 === 0 mod t^2   -> EXACT 4/16 DIAGONAL {(v,v)}!
    def proj13(s):
        r = wp_reduce(s, 2)
        return (r.get(1, 0), r.get(3, 0))

    def eval_G_inv(Z):
        Z2 = {e * 2: c for e, c in Z.items()}
        D = add(add(Z2, Z, 2, Fraction(2)), {Fraction(-1): 1, Fraction(1): 1}, 2, Fraction(2))
        D_inv = inv_series(D, 2, Fraction(2))
        return {e - 2: c for e, c in D_inv.items() if e - 2 < Fraction(0)}

    # Constructive 2-band exact hit at k = 4 (g0 = t^{2 - 1/16} + t^3):
    #   y_1 = t^{3/2}/(g0 + t^2*u) = base_1 + t^{-3/8}*u + t^{-5/16}*u^2 + ...
    #   y_2 = t^{7/4}/(g0 + t^2*u) = base_2 + t^{-1/8}*u + t^{-1/16}*u^2 + ...
    # Band 2 (controls y_2, v(u) in (0, 1/8)): u_a = t^{3/32} (pole 1 in y_2), u_b = t^{1/32} (pole 3 in y_2)
    #   (note t^{-1/16} * (t^{1/32})^2 = t^0 in O_L -> ZERO quadratic contamination in y_2!).
    # Band 1 (controls y_1 ONLY, v(u) in (1/8, 3/8)): u_c = t^{11/32} (pole 1 in y_1), u_d = t^{9/32} (pole 3 in y_1)
    #   (note t^{-1/8} * t^{9/32} = t^{5/32} in O_L -> ZERO shift in y_2!).
    Zk4 = {Fraction(-1, 1 << j): 1 for j in range(1, 5)}
    u_basis = [Fraction(1, 32), Fraction(3, 32), Fraction(9, 32), Fraction(11, 32)]
    sample_inv = []
    for mask in range(1 << 4):
        u = {u_basis[i]: 1 for i in range(4) if (mask >> i) & 1}
        # Solve delta^2 + delta = u in m_L (mod t^2):
        delta = {}
        cur = dict(u)
        while cur:
            delta = add(delta, cur, 2, Fraction(2))
            cur = {e * 2: c for e, c in cur.items() if e * 2 < 2}
        Z = add(Zk4, delta, 2)
        sample_inv.append(eval_G_inv(Z))

    cases = [
        ("(t^(3/2)/G, t^(7/4)/G)", {Fraction(3, 2): 1}, {Fraction(7, 4): 1}, 16),
        ("(t^(3/2)/G, t^(3/2)*(1+t^(1/4))/G)", {Fraction(3, 2): 1}, {Fraction(3, 2): 1, Fraction(7, 4): 1}, 16),
        ("(t^(3/2)/G, t^(3/2)*(1+t^(1/2))/G)", {Fraction(3, 2): 1}, {Fraction(3, 2): 1, Fraction(2): 1}, 4),
    ]
    for label, f1, f2, expect in cases:
        hits = set()
        for ginv in sample_inv:
            y1 = mul(f1, ginv, 2, Fraction(0))
            y2 = mul(f2, ginv, 2, Fraction(0))
            hits.add((proj13(y1), proj13(y2)))
        print(f"  {label:38s}: HIT {len(hits):2d} / 16 (expected {expect})")
        assert len(hits) == expect, f"Mismatch on {label}: got {len(hits)}, expected {expect}"
        if expect == 4:
            assert all(a == b for a, b in hits), "Case C must lie on exact diagonal!"
    print("  [4 BOOM!!] Exact Ultrametric Mod-t^{M_X} Classification VERIFIED on Root-Free Defect Ball:")
    print("             F_2-independent mod t^{M_X} => 16/16 FULL W_1^2; dependent mod t^{M_X} => EXACT 1-COSET DIAGONAL!")


if __name__ == "__main__":
    test_1_char2_defect_ball()
    test_2_char3_defect_ball()
    test_3_adversarial_joint_tuple_on_defect_ball()
    test_4_root_free_defect_ball_bounded_tuples()
    print("\nALL WAVE 11 EXP 01 CHECKS PASSED!")
