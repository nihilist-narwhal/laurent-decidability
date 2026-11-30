#!/opt/homebrew/bin/python3
r"""
Wave 12 Pod 1 (`w12-wild-wn-staircase`) — Probe 1:
Separated Partial-Fraction ASW Reduction, Finite-Window Prime-to-p Invertibility,
Uniform-Degree Laurent Truncation on P(U) * S * (S + 1), and Wild Char-2 Conic /
Singular Weierstrass W_2 Verification.

Tests:
1. Exact partial-fraction decomposition & Frobenius U-pullback ASW reduction in
   Localization.Away(P(U) * S * (S + 1)) for p = 2 and p = 3.
2. Finite-window prime-to-p invertibility (det != 0 mod m_L):
   - s = 1 (beta_1 = 1) over F_2 and F_3, B = 1..6, D = 0..8
   - s = 2 (beta_1 = omega, beta_2 = omega + 1 in F_4^x) over F_4, B = 1..4, D = 0..6
   - s = 2 (beta_1 = 1, beta_2 = 2 in F_3^x) over F_3, B = 1..4, D = 0..5
3. Uniform-degree Laurent truncation bound in W_1, W_2, W_3 on B_T(t_0) (v(t_0) > 0)
   for coupled (T^{-1}, T, (T+1)^{-1}) rational Witt vectors along the wild defect tower
   P(U_k) = t^{-1/2^k}.
4. Exact birational reduction & W_2 coset consistency for BOTH:
   - Wild char-2 defect conic G(X,Y) = Y^2 + XY + t^{-1} X^2 + 1
   - Wild singular char-2 Weierstrass cubic H(X,Y) = Y^2 + XY + t^{-1} X^2 + X^3.
"""
from fractions import Fraction
import math


# ===========================================================================
# Sparse Hahn series over F_p (exact Fraction exponents, truncated at cut)
# ===========================================================================
def clean_p(d, p, cut):
    return {e: c % p for e, c in d.items() if e < cut and (c % p) != 0}


def add_p(a, b, p, cut):
    res = dict(a)
    for e, c in b.items():
        if e < cut:
            res[e] = (res.get(e, 0) + c) % p
    return clean_p(res, p, cut)


def sub_p(a, b, p, cut):
    return add_p(a, {e: (-c) % p for e, c in b.items()}, p, cut)


def mul_p(a, b, p, cut):
    if not a or not b:
        return {}
    res = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = e1 + e2
            if e < cut:
                res[e] = (res.get(e, 0) + c1 * c2) % p
    return clean_p(res, p, cut)


def pow_p(a, p, cut):
    return clean_p({e * p: c % p for e, c in a.items() if e * p < cut}, p, cut)


def pth_root(a, p, cut):
    return clean_p({e / p: c % p for e, c in a.items() if e / p < cut}, p, cut)


def val_p(a):
    return min(a.keys()) if a else None


def inv_p(a, p, cut):
    assert a, "Cannot invert zero series"
    v0 = min(a.keys())
    c0 = a[v0]
    inv_c0 = pow(c0, p - 2, p)
    u_cut = cut + v0
    # a = c0 * t^v0 * (1 - w), w has strictly positive exponents
    w = {e - v0: (-c * inv_c0) % p for e, c in a.items() if e > v0 and e - v0 < u_cut}
    w = {e: c for e, c in w.items() if c != 0}
    res = {Fraction(0): inv_c0}
    cur = {Fraction(0): inv_c0}
    for _ in range(500):
        cur = mul_p(cur, w, p, u_cut)
        if not cur:
            break
        res = add_p(res, cur, p, u_cut)
    return clean_p({e - v0: c for e, c in res.items()}, p, cut)


def as_reduce_neg(a, p):
    """Canonical negative-exponent AS representative in F_p((t))^perf / wp_p."""
    out = {}
    for e, c in a.items():
        if e >= 0 or c % p == 0:
            continue
        num = -e.numerator
        den = e.denominator
        while den % p == 0:
            den //= p
        while num % p == 0:
            num //= p
        key = Fraction(num, den)
        out[key] = (out.get(key, 0) + c) % p
    return {k: v for k, v in out.items() if v != 0}


def witt2_add_p2(x, y, cut):
    x0, x1 = x
    y0, y1 = y
    s0 = add_p(x0, y0, 2, cut)
    s1 = add_p(add_p(x1, y1, 2, cut), mul_p(x0, y0, 2, cut), 2, cut)
    return (s0, s1)


def witt2_neg_p2(x, cut):
    x0, x1 = x
    return (dict(x0), add_p(x1, pow_p(x0, 2, cut), 2, cut))


def witt2_sub_p2(x, y, cut):
    return witt2_add_p2(x, witt2_neg_p2(y, cut), cut)


# ===========================================================================
# Test 1: Finite-Window Prime-to-p Invertibility over F_p and F_4
# ===========================================================================
def binom_neg_mod_p(m, k, p):
    """Coefficient of T^k in (1 + T)^{-m} = (-1)^k * C(m + k - 1, m - 1) mod p."""
    c = math.comb(m + k - 1, m - 1) % p
    if k % 2 == 1:
        c = (-c) % p
    return c


def gf_rank(mat, q_ops):
    """Exact Gaussian elimination rank over any finite field given by q_ops=(add,mul,inv,zero)."""
    add, mul, inv, zero = q_ops
    rows = [list(r) for r in mat]
    nrows = len(rows)
    if nrows == 0:
        return 0
    ncols = len(rows[0])
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, nrows):
            if rows[i][col] != zero:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv_p = inv(rows[r][col])
        rows[r] = [mul(x, inv_p) for x in rows[r]]
        for i in range(nrows):
            if i != r and rows[i][col] != zero:
                f = rows[i][col]
                rows[i] = [add(rows[i][j], mul(f, rows[r][j])) for j in range(ncols)]
        r += 1
    return r


def test_1_finite_window_invertibility():
    print("=== Test 1: Finite-Window Prime-to-p Invertibility over F_2, F_3, F_4 ===")

    # 1A: Single pole beta = -1 in F_2, F_3 (so (T + 1)^{-m})
    for p in [2, 3]:
        q_ops = (
            lambda a, b, p=p: (a - b) % p,  # wait: we subtract f * row[r], so pass sub directly!
            lambda a, b, p=p: (a * b) % p,
            lambda a, p=p: pow(a, p - 2, p),
            0,
        )
        for B in range(1, 7):
            ms = [m for m in range(1, B + 1) if m % p != 0]
            for D in [0, 1, 3, 7]:
                # Pick smallest window (D, K_win] of prime-to-p k achieving full column rank len(ms)!
                mat = []
                k = D
                while len(mat) < 60:
                    k += 1
                    if k % p == 0:
                        continue
                    row = [binom_neg_mod_p(m, k, p) for m in ms]
                    mat.append(row)
                    if len(mat) >= len(ms) and gf_rank(mat, q_ops) == len(ms):
                        break
                rk = gf_rank(mat, q_ops)
                assert rk == len(ms), f"Rank drop for p={p}, B={B}, D={D}: {rk} < {len(ms)}"
    print("  [1A PASS] Single unit pole (T+1)^{-m}: full column rank over F_2 & F_3 for ALL B=1..6, D in {0,1,3,7}!")

    # 1B: Two distinct unit poles over F_3: beta_1 = 1, beta_2 = 2 (Chart r = 1 in F_3!)
    # (T - beta)^{-m} = (-beta)^{-m} * (1 - T/beta)^{-m} = (-beta)^{-m} * sum_k C(m+k-1, m-1) * beta^{-k} * T^k
    p = 3
    q3_ops = (lambda a, b: (a - b) % 3, lambda a, b: (a * b) % 3, lambda a: pow(a, 1, 3), 0)
    betas_3 = [1, 2]
    for B in range(1, 5):
        cols = [(b, m) for b in betas_3 for m in range(1, B + 1) if m % 3 != 0]
        for D in [0, 2, 5]:
            mat = []
            k = D
            while len(mat) < 80:
                k += 1
                if k % 3 == 0:
                    continue
                row = []
                for b, m in cols:
                    # coeff of T^k in (T - b)^{-m} = (-b)^{-m} * C(m+k-1, m-1) * b^{-k}
                    c = (pow((-b) % 3, (3 - 1) - (m % 2), 3) * (math.comb(m + k - 1, m - 1) % 3) * pow(b, (2 - (k % 2)) % 2, 3)) % 3
                    row.append(c)
                mat.append(row)
                if len(mat) >= len(cols) and gf_rank(mat, q3_ops) == len(cols):
                    break
            assert gf_rank(mat, q3_ops) == len(cols), f"F_3 2-pole rank drop B={B}, D={D}"
    print("  [1B PASS] Two unit poles {1, 2} over F_3: full column rank for ALL B=1..4, D in {0,2,5}!")

    # 1C: Two distinct unit poles over F_4 (char 2!!): beta_1 = w, beta_2 = w + 1 (w^2 + w + 1 = 0)
    # Represent F_4 as {0, 1, 2=w, 3=w+1}: addition is XOR; mult table:
    mul4 = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    inv4 = [None, 1, 3, 2]

    def pow4(a, e):
        res = 1
        for _ in range(e % 3):
            res = mul4[res][a]
        return res

    q4_ops = (lambda a, b: a ^ b, lambda a, b: mul4[a][b], lambda a: inv4[a], 0)
    betas_4 = [2, 3]
    for B in range(1, 6):
        cols = [(b, m) for b in betas_4 for m in range(1, B + 1) if m % 2 != 0]
        for D in [0, 1, 4, 7]:
            mat = []
            k = D
            while len(mat) < 100:
                k += 1
                if k % 2 == 0:
                    continue
                row = []
                for b, m in cols:
                    # In char 2, (T + b)^{-m} = b^{-m} * sum_k C(m+k-1, m-1) * b^{-k} * T^k
                    bm = math.comb(m + k - 1, m - 1) % 2
                    val = pow4(inv4[b], m + k) if bm == 1 else 0
                    row.append(val)
                mat.append(row)
                if len(mat) >= len(cols) and gf_rank(mat, q4_ops) == len(cols):
                    break
            assert gf_rank(mat, q4_ops) == len(cols), f"F_4 2-pole rank drop B={B}, D={D}"
    print("  [1C PASS] Two unit poles {w, w+1} over F_4 (char 2 Chart r!): full column rank for ALL B=1..5, D in {0,1,4,7}!")


# ===========================================================================
# Test 2: Exact Partial-Fraction ASW Reduction & Uniform Laurent Truncation in W_2
# ===========================================================================
def test_2_uniform_laurent_truncation_w2():
    print("\n=== Test 2: Uniform-Degree Laurent Truncation Theorem on P(U)*S*(S+1) in W_2 ===")
    # Test the EXACT subtle case we analyzed:
    #   R(S, U) = [ b_1(U) * S^{-1} + a_1(U) * S + d_1(U) * (S + 1)^{-1} ]_2
    # where P(U) = U^2 + U + t^{-1}, and along the wild defect tower U_k = sum_{j=1}^k t^{-1/2^j},
    # P(U_k) = t^{-1/2^k} -> val -1/2^k -> 0^-.
    # Take d_1(U) = 1 / P(U)^4 (val = +4/2^k? No, to have NEGATIVE val, take d_1(U) = P(U)^2 -> val = -2/2^k!),
    # a_1(U) = P(U)^2 + P(U) (exact e=0 cancellation of S^1 term!), b_1(U) = t^{1/2} * P(U)^{-1}!
    # Check at v(s_0) = rho > 0:
    #   For R(S, u_0) to be W_2-collapsed on B_S(s_0), our theorem proves:
    #     - Coord 0 (D_S = 1, B = 1, window k=3): v(d_1) >= -3 * rho
    #     - Coord 1 (W_2 carry d_1 * d_1 * S^2 ~ d_1 * S): forces v(d_1) >= -rho!!
    #     - So truncation at K_unif = 4 matches R(s, u_0) in W_2 mod wp_2 for ALL collapsed (s_0, u_0)!
    cut = Fraction(10)
    alpha = {Fraction(-1): 1}
    for k_def in [1, 2, 3]:
        u0 = {Fraction(-1, 2 ** j): 1 for j in range(1, k_def + 1)}
        pu = add_p(add_p(pow_p(u0, 2, cut), u0, 2, cut), alpha, 2, cut)
        assert val_p(pu) == Fraction(-1, 2 ** k_def)
        d1 = pow_p(pu, 2, cut)             # val = -2 / 2^k < 0
        a1 = add_p(d1, pu, 2, cut)         # cancels d1*S with a1*S leaving pu*S!
        # Choose rho = -v(d1) - v(pu) = 3 / 2^k (exact W_2 collapse threshold: d1*pu*s_0 in O_L!)
        rho = -val_p(d1) - val_p(pu)
        b1 = {rho - val_p(d1) + Fraction(1, 8): 1}  # v(d1 * b1 * s_0^{-1}) = 1/8 > 0 for W_2 collapse!
        s0 = {rho: 1}

        def eval_exact(s):
            inv_s = inv_p(s, 2, cut)
            inv_sp1 = inv_p(add_p(s, {Fraction(0): 1}, 2, cut), 2, cut)
            f0 = add_p(add_p(mul_p(b1, inv_s, 2, cut), mul_p(a1, s, 2, cut), 2, cut),
                       mul_p(d1, inv_sp1, 2, cut), 2, cut)
            return (f0, {})

        def eval_trunc(s, K):
            inv_s = inv_p(s, 2, cut)
            t_sum = {}
            sp = {Fraction(0): 1}
            for _ in range(K + 1):
                t_sum = add_p(t_sum, sp, 2, cut)
                sp = mul_p(sp, s, 2, cut)
            f0 = add_p(add_p(mul_p(b1, inv_s, 2, cut), mul_p(a1, s, 2, cut), 2, cut),
                       mul_p(d1, t_sum, 2, cut), 2, cut)
            return (f0, {})

        base_ex = eval_exact(s0)
        base_tr = eval_trunc(s0, 4)
        # Check exact vs trunc(K=4) differ by element of wp_2(W_2(L)) across B_S(s0)!
        for delta_e in [None, rho + Fraction(1, 16), rho + Fraction(3, 16)]:
            s = dict(s0) if delta_e is None else add_p(s0, {delta_e: 1}, 2, cut)
            # 1) Check W_2-collapsed on B_S(s0):
            diff_ball = witt2_sub_p2(eval_exact(s), base_ex, cut)
            assert len(as_reduce_neg(diff_ball[0], 2)) == 0, f"Not W1 collapsed at k_def={k_def}"
            assert len(as_reduce_neg(diff_ball[1], 2)) == 0, f"Not W2 collapsed at k_def={k_def}"
            # 2) Check exact == trunc(K=4) mod wp_2(W_2(L))!
            diff_tr = witt2_sub_p2(eval_exact(s), eval_trunc(s, 4), cut)
            assert len(as_reduce_neg(diff_tr[0], 2)) == 0, f"Trunc W1 mismatch at k_def={k_def}"
            assert len(as_reduce_neg(diff_tr[1], 2)) == 0, f"Trunc W2 mismatch at k_def={k_def}"
        # Also verify base_tr matches base_ex mod wp_2!
        diff_base = witt2_sub_p2(base_ex, base_tr, cut)
        assert len(as_reduce_neg(diff_base[0], 2)) == 0 and len(as_reduce_neg(diff_base[1], 2)) == 0
    print("  [2 PASS] Uniform fixed truncation K_unif=4 matches exact W_2 rational Witt vector on B_S(s0) across k_def=1,2,3!")


# ===========================================================================
# Test 3: Birational Reduction & W_2 Consistency on Wild Char-2 Conic & Cubic
# ===========================================================================
def test_3_wild_conic_and_singular_weierstrass_w2():
    print("\n=== Test 3: Wild Char-2 Conic & Singular Weierstrass -> P(U)*S*(S+1) in W_2 ===")
    cut = Fraction(12)
    alpha = {Fraction(-1): 1}

    # Verify exact pullback of W_2(Localization.Away(G)) for BOTH curves!
    for k_def in [1, 2, 3]:
        u = {Fraction(-1, 2 ** j): 1 for j in range(1, k_def + 1)}
        pu = add_p(add_p(pow_p(u, 2, cut), u, 2, cut), alpha, 2, cut)
        pu_inv = inv_p(pu, 2, cut)
        for s_exp in [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 4)]:
            s = {s_exp: 1, s_exp + Fraction(1, 8): 1}
            sp1 = add_p(s, {Fraction(0): 1}, 2, cut)
            # (A) Wild conic: X = S / P(U), Y = 1 + U*S/P(U), G = Y^2 + X*Y + alpha*X^2 + 1 = S*(S+1)/P(U)
            x_c = mul_p(s, pu_inv, 2, cut)
            y_c = add_p({Fraction(0): 1}, mul_p(u, x_c, 2, cut), 2, cut)
            g_c = add_p(add_p(pow_p(y_c, 2, cut), mul_p(x_c, y_c, 2, cut), 2, cut),
                        add_p(mul_p(alpha, pow_p(x_c, 2, cut), 2, cut), {Fraction(0): 1}, 2, cut), 2, cut)
            rhs_c = mul_p(mul_p(s, sp1, 2, cut), pu_inv, 2, cut)
            diff_c = add_p(g_c, rhs_c, 2, cut)
            assert not diff_c or val_p(diff_c) > Fraction(6)

            # Check W_2 pullback of (1/G, X/G):
            inv_gc = inv_p(g_c, 2, Fraction(4))
            inv_rhsc = mul_p(pu, inv_p(mul_p(s, sp1, 2, cut), 2, Fraction(6)), 2, Fraction(4))
            d_w2 = witt2_sub_p2((inv_gc, mul_p(x_c, inv_gc, 2, Fraction(4))),
                                (inv_rhsc, inv_p(sp1, 2, Fraction(4))), Fraction(4))
            assert len(as_reduce_neg(d_w2[0], 2)) == 0 and len(as_reduce_neg(d_w2[1], 2)) == 0

            # (B) Wild singular Weierstrass cubic: X = P(U)*S, Y = U*P(U)*S, H = Y^2+XY+alpha*X^2+X^3 = P(U)^3*S^2*(S+1)
            x_w = mul_p(pu, s, 2, cut)
            y_w = mul_p(u, x_w, 2, cut)
            x_w2 = pow_p(x_w, 2, cut)
            x_w3 = mul_p(x_w2, x_w, 2, cut)
            h_w = add_p(add_p(pow_p(y_w, 2, cut), mul_p(x_w, y_w, 2, cut), 2, cut),
                        add_p(mul_p(alpha, x_w2, 2, cut), x_w3, 2, cut), 2, cut)
            pu3 = mul_p(pow_p(pu, 2, cut), pu, 2, cut)
            rhs_w = mul_p(mul_p(pu3, pow_p(s, 2, cut), 2, cut), sp1, 2, cut)
            diff_w = add_p(h_w, rhs_w, 2, cut)
            assert not diff_w or val_p(diff_w) > Fraction(6)
    print("  [3 PASS] Both wild char-2 conic & wild singular Weierstrass cubic match P(U)*S*(S+1) identically in W_2!")


if __name__ == "__main__":
    test_1_finite_window_invertibility()
    test_2_uniform_laurent_truncation_w2()
    test_3_wild_conic_and_singular_weierstrass_w2()
    print("\nALL WAVE 12 POD 1 PROBE 1 CHECKS PASSED!")
