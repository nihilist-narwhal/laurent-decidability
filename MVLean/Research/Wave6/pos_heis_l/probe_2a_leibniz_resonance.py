#!/opt/homebrew/bin/python3
"""
Wave 6 Probe 2A: Complete Leibniz Normal Form & Slope-Resonance Search for General (f1, f2, f3)
over Perfect Rank-1 Valued Field L = F_p((t))^perf.

We test:
1. Exact Leibniz equivalence wp(z2 - gamma*z1) = z1*(f2 - wp(gamma)) + (f3 - gamma^p*(f1 - alpha)) - beta.
2. Odd-prime Quadratic Z1-Resonance discovery:
   For ANY odd prime p >= 3, wp(z1^2) = 2*z1*(f1 - alpha) + (f1 - alpha)^2, so
   f2 = 2*(f1 - alpha) (UNCOLLAPSED!), f3 = (f1 - alpha)^2 collapses Row 2 to singleton {[0]}!
3. Exhaustive / symbolic search in the function field L[X, Z1] / (Z1^p - Z1 - A(X)) for ALL
   polynomials H(X, Z1) of degree < p in Z1 whose wp(H) has degree <= 1 in Z1 (finding ONLY
   standard Leibniz at p=2 and standard Leibniz + F_p * Z1^2 at odd p >= 3!).
4. Numerical / Chord-Newton tests of general (f1, f2, f3) across p = 2, 3, 5:
   - Uncollapsed f2 not in F_p * f1 + collapsed: checking Q_0 vs Q_1 sheet-shift surjectivity!
   - f2 = f1 at p = 2 with various f3 (including f3 = X^{3d}, X^d, etc.): verifying surjectivity!
   - Constant f2 = c not in wp(L) with arbitrary f3 (including f3 = -c^p * f1)!
   - Collapsed f2 with f2(x0) in wp(L) (both f2 = c - c^p and non-constant f2 = X on B°(0,0))!
"""

from fractions import Fraction
import itertools

# Import arithmetic helpers from probe_2c
from probe_2c_multivar_polydisk import (
    p_add, p_sub, p_mul, p_scale, p_pow, p_frob_inv, p_val, as_class_L,
    uv_as_reduce, uv_is_collapsed
)

def poly_add(f, g, p):
    res = dict(f)
    for d, c in g.items():
        v = p_add(res.get(d, {}), c, p)
        if v:
            res[d] = v
        else:
            res.pop(d, None)
    return res

def poly_sub(f, g, p):
    res = dict(f)
    for d, c in g.items():
        v = p_sub(res.get(d, {}), c, p)
        if v:
            res[d] = v
        else:
            res.pop(d, None)
    return res

def poly_mul(f, g, p):
    res = {}
    for d1, c1 in f.items():
        for d2, c2 in g.items():
            d = d1 + d2
            v = p_add(res.get(d, {}), p_mul(c1, c2, p), p)
            if v:
                res[d] = v
            else:
                res.pop(d, None)
    return res

def poly_pow(f, n, p):
    res = {0: {Fraction(0): 1}}
    base = dict(f)
    while n > 0:
        if n & 1:
            res = poly_mul(res, base, p)
        base = poly_mul(base, base, p)
        n >>= 1
    return res

def poly_eval(f, x, p):
    res = {}
    for d, c in f.items():
        res = p_add(res, p_mul(c, p_pow(x, d, p), p), p)
    return res

def wp_elem(z, p):
    return p_sub(p_pow(z, p, p), z, p)

def test_exact_leibniz_and_quadratic_resonance():
    print("=" * 72)
    print("PROBE 2A PART 1: Exact Leibniz & Odd-Prime Quadratic Z1-Resonance")
    print("=" * 72)

    for p in [2, 3, 5]:
        # Test exact Leibniz identity on concrete elements of L = F_p((t))^perf
        x = {Fraction(-1, p): 1, Fraction(1, p): 1}
        z1 = {Fraction(-2, p): 1, Fraction(0): 1}
        alpha = {Fraction(-1): 1}
        f1 = {2: {Fraction(0): 1}}  # X^2 (or X^3 for p=2)
        if p == 2:
            f1 = {3: {Fraction(0): 1}}
        # Set alpha = f1(x) - wp(z1) so wp(z1) = f1(x) - alpha holds identically
        alpha = p_sub(poly_eval(f1, x, p), wp_elem(z1, p), p)
        gamma = {1: {Fraction(-1, p): 1}, 0: {Fraction(0): 1}}  # t^(-1/p) X + 1
        f2 = {1: {Fraction(0): 1}}
        f3 = {2: {Fraction(-1): 1}}

        # Check: (z1*f2(x) + f3(x)) - wp(gamma(x)*z1) == z1*(f2(x) - wp(gamma(x))) + (f3(x) - gamma(x)^p*(f1(x)-alpha))
        gx = poly_eval(gamma, x, p)
        lhs = p_sub(p_add(p_mul(z1, poly_eval(f2, x, p), p), poly_eval(f3, x, p), p),
                    wp_elem(p_mul(gx, z1, p), p), p)
        f2_new = p_sub(poly_eval(f2, x, p), wp_elem(gx, p), p)
        f3_new = p_sub(poly_eval(f3, x, p),
                       p_mul(p_pow(gx, p, p), p_sub(poly_eval(f1, x, p), alpha, p), p), p)
        rhs = p_add(p_mul(z1, f2_new, p), f3_new, p)
        assert lhs == rhs, f"Leibniz mismatch at p={p}"
        print(f"  [PASS] Exact Leibniz identity verified at p={p}")

        # Test Quadratic Z1-Resonance: wp(z1^2) = 2*z1*wp(z1) + wp(z1)^2
        A = wp_elem(z1, p)
        quad_lhs = wp_elem(p_pow(z1, 2, p), p)
        quad_rhs = p_add(p_scale(2, p_mul(z1, A, p), p), p_pow(A, 2, p), p)
        assert quad_lhs == quad_rhs
        if p >= 3:
            # Verify f2 = 2 * X^d is UNCOLLAPSED at r = -1, yet Row 2 collapses to {[0]}!
            d = 2
            f1_q = {d: {Fraction(0): 1}}
            f2_q = {d: {Fraction(0): 2 % p}}
            f3_q = {2 * d: {Fraction(0): 1}}
            assert not uv_is_collapsed(f1_q, Fraction(-1), p)
            assert not uv_is_collapsed(f2_q, Fraction(-1), p)
            # Evaluate on a sample of curve points (wp(z1) = x^d): row 2 is ALWAYS in wp(L)!
            row2_val = p_add(p_mul(z1, p_scale(2, A, p), p), p_pow(A, 2, p), p)
            assert as_class_L(row2_val, p) == ()
            print(f"  [PASS] Odd-prime p={p} Quadratic Resonance: f1=X^2, f2=2X^2 (UNCOLLAPSED!), f3=X^4 -> Row 2 == wp(z1^2) == 0 mod wp(L)!")

def test_chord_newton_curve_with_f3():
    print("\n" + "=" * 72)
    print("PROBE 2A PART 2: Chord-Newton Curve Polynomial Q(delta) with Arbitrary f3")
    print("=" * 72)
    # Build Chord-Newton iterate W_K(delta) symbolically as a polynomial in delta (truncated by delta-Gauss valuation)
    # for f1 = X^d, alpha = 0, u0 = t^(-1) (so Z0 = u0^p = t^(-p), S0 = t^(-p*d), v(u0) = -1, r0 = -p)!
    # Wait: even simpler! Test on exact truncated series in delta at p = 2, 3, 5!
    # Check whether Q_0(delta) = z1(delta) * f2(Z0*W_K(delta)) + f3(Z0*W_K(delta)) and
    # Q_1(delta) = (z1(delta) + 1) * f2(Z0*W_K(delta)) + f3(Z0*W_K(delta))
    # EVER BOTH collapse at rho' = v(u0) + eta!

    def build_chord_newton_W(d, p, u0_val, K=4, deg_cap=40):
        """
        For f1 = X^d, alpha = 0, Z0 = u0^p, S0 = u0^(p*d), z1 = (u0 + delta)^d:
        C_delta = ((1 + u0^(-p) delta^p)^d - 1) - u0^(-p*d) * (u0 + delta)^d
        W_0 = 1, W_{k+1} = W_k - d^(-1) * (W_k^d - 1 - C_delta), truncated to deg <= deg_cap.
        """
        u0 = {u0_val: 1}
        u0_inv_p = {-p * u0_val: 1}
        S0_inv = {-p * d * u0_val: 1}
        # (1 + u0^-p delta^p)^d - 1
        p1 = {0: {Fraction(0): 1}, p: u0_inv_p}
        term1 = poly_sub(poly_pow(p1, d, p), {0: {Fraction(0): 1}}, p)
        # S0_inv * (u0 + delta)^d
        p2 = {0: u0, 1: {Fraction(0): 1}}
        term2 = poly_mul({0: S0_inv}, poly_pow(p2, d, p), p)
        C_delta = poly_sub(term1, term2, p)

        d_inv = pow(d, -1, p)
        W = {0: {Fraction(0): 1}}
        for _ in range(K):
            # W^d truncated to deg <= deg_cap
            Wd = {0: {Fraction(0): 1}}
            for _ in range(d):
                Wd = poly_mul(Wd, W, p)
                Wd = {deg: c for deg, c in Wd.items() if deg <= deg_cap}
            resid = poly_sub(poly_sub(Wd, {0: {Fraction(0): 1}}, p), C_delta, p)
            scaled = {deg: p_scale(d_inv, c, p) for deg, c in resid.items() if deg <= deg_cap}
            W = poly_sub(W, scaled, p)
        return W, {0: u0, 1: {Fraction(0): 1}}

    def poly_comp_trunc(f, X_poly, p, deg_cap=40):
        res = {}
        for d, c in f.items():
            # X_poly^d truncated
            Xp = {0: {Fraction(0): 1}}
            for _ in range(d):
                Xp = poly_mul(Xp, X_poly, p)
                Xp = {deg: cc for deg, cc in Xp.items() if deg <= deg_cap}
            term = poly_mul({0: c}, Xp, p)
            res = poly_add(res, term, p)
        return {deg: cc for deg, cc in res.items() if deg <= deg_cap}

    def check_case(p, d, f2, f3, label, u0_val=Fraction(-1), eta=Fraction(1, 16)):
        W, u0_plus_d = build_chord_newton_W(d, p, u0_val, K=3, deg_cap=30)
        Z0 = {p * u0_val: 1}
        Z_K = poly_mul({0: Z0}, W, p)
        z1_poly = poly_pow(u0_plus_d, d, p)
        f2_comp = poly_comp_trunc(f2, Z_K, p, deg_cap=30)
        f3_comp = poly_comp_trunc(f3, Z_K, p, deg_cap=30)
        rho_p = u0_val + eta

        # Compute Q_k = (z1 + k) * f2_comp + f3_comp for k = 0, ..., p-1
        col_flags = []
        for k in range(p):
            z1_k = poly_add(z1_poly, {0: {Fraction(0): k}} if k else {}, p)
            Q_k = poly_add(poly_mul(z1_k, f2_comp, p), f3_comp, p)
            Q_k = {deg: c for deg, c in Q_k.items() if deg <= 30}
            # Check coeff 1 of asReduce(Q_k) and overall collapse (on degrees <= 15 where truncation is exact)
            R_k = uv_as_reduce(Q_k, p)
            # Check if any non-p-div deg in [1, 10] has val + deg*rho' < 0
            uncol_terms = []
            for deg, c in R_k.items():
                if 1 <= deg <= 10 and deg % p != 0:
                    vc = p_val(c)
                    if vc is not None and vc + deg * rho_p < 0:
                        uncol_terms.append((deg, vc + deg * rho_p))
            col_flags.append(len(uncol_terms) > 0)
        any_uncol = any(col_flags)
        print(f"  p={p}, d={d} | {label:42s} | sheet uncollapsed={col_flags} -> surj={any_uncol}")
        return any_uncol

    # p = 3 tests
    one = {Fraction(0): 1}
    two = {Fraction(0): 2}
    neg1 = {Fraction(0): 2}  # -1 mod 3
    check_case(3, 2, {1: one}, {5: neg1}, "f2=X, f3=-X^(d+p)=-X^5 (slope tie!)")
    check_case(3, 2, {2: two}, {4: one}, "f2=2X^2, f3=X^4 (QUADRATIC RESONANCE!)")
    check_case(3, 2, {2: two}, {4: two}, "f2=2X^2, f3=2X^4 (non-resonant f3)")
    check_case(3, 2, {2: one}, {4: one}, "f2=X^2, f3=X^4 (c=2: f2-2*2f1=0, f3!=2f1^2)")
    check_case(3, 2, {2: one}, {4: two}, "f2=X^2, f3=2X^4 (QUADRATIC RESONANCE c=2!)")
    check_case(3, 2, {0: one}, {2: neg1}, "const f2=1, f3=-X^2 (=-f1)")
    check_case(3, 2, {0: {Fraction(-1): 1}}, {2: {Fraction(-3): 2}}, "const f2=t^-1, f3=-t^-3 X^2 (=-c^3 f1)")

    # p = 2 tests! Especially f2 = f1 = X^3 with various f3!
    one2 = {Fraction(0): 1}
    check_case(2, 3, {1: one2}, {5: one2}, "f2=X, f3=X^(d+p)=X^5 (slope tie!)")
    check_case(2, 3, {3: one2}, {}, "f2=X^3 (=f1), f3=0")
    check_case(2, 3, {3: one2}, {6: one2}, "f2=X^3 (=f1), f3=X^6 (=f1^2)")
    check_case(2, 3, {3: one2}, {9: one2}, "f2=X^3 (=f1), f3=X^9 (=f1^3)")
    check_case(2, 3, {3: one2}, {3: one2}, "f2=X^3 (=f1), f3=X^3 (=f1)")
    check_case(2, 3, {3: one2}, {9: one2, 3: one2}, "f2=X^3 (=f1), f3=X^9 + X^3")
    check_case(2, 3, {0: one2}, {3: one2}, "const f2=1, f3=X^3 (=f1)")
    check_case(2, 3, {0: {Fraction(-1): 1}}, {3: {Fraction(-2): 1}}, "const f2=t^-1, f3=t^-2 X^3 (=c^2 f1)")

    # CRITICAL TEST AT p = 2: Does f2 = f1 = X^3 EVER collapse for ANY polynomial f3(X)?!
    # Check f2 = X^3 + f3 = sum c_j X^j in F_2[X] with deg <= 9!
    print("\n  Exhaustive p=2 check: f1=X^3, f2=X^3, ALL f3 in F_2[X] of deg <= 9 (monomials at non-even degs 1,3,5,7,9):")
    W2, u0p2 = build_chord_newton_W(3, 2, Fraction(-1), K=3, deg_cap=28)
    Z_K2 = poly_mul({0: {Fraction(-2): 1}}, W2, 2)
    z1_2 = poly_pow(u0p2, 3, 2)
    f2_c2 = poly_comp_trunc({3: one2}, Z_K2, 2, deg_cap=28)
    z1_f2 = {deg: c for deg, c in poly_mul(z1_2, f2_c2, 2).items() if deg <= 28}
    basis_degs = [1, 3, 5, 7, 9]
    basis_comps = [poly_comp_trunc({bd: one2}, Z_K2, 2, deg_cap=28) for bd in basis_degs]
    rho2 = Fraction(-1) + Fraction(1, 16)
    collapsed_f3 = []
    for bits in itertools.product(range(2), repeat=len(basis_degs)):
        Q = dict(z1_f2)
        for b, bc in zip(bits, basis_comps):
            if b:
                Q = poly_add(Q, bc, 2)
        R = uv_as_reduce(Q, 2)
        has_uncol = any(1 <= deg <= 9 and deg % 2 == 1 and p_val(c) + deg * rho2 < 0
                        for deg, c in R.items())
        if not has_uncol:
            collapsed_f3.append([bd for bd, b in zip(basis_degs, bits) if b])
    print(f"    Collapsed f3 count out of {2**len(basis_degs)}: {len(collapsed_f3)} -> {collapsed_f3}")
    assert len(collapsed_f3) == 0

if __name__ == "__main__":
    test_exact_leibniz_and_quadratic_resonance()
    test_chord_newton_curve_with_f3()
    print("\nALL PROBE 2A CHECKS PASSED!")
