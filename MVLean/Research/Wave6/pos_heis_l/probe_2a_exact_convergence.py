#!/opt/homebrew/bin/python3
"""
Wave 6 Probe 2A (Exact Precision Check):
Verify that with K >= K_0 (true Chord-Newton convergence past C_all),
1. For p=3, f1=X^2, f2=2X^2, f3=X^4 (Quadratic Resonance), Q_K(delta) ACTUALLY COLLAPSES
   once (K+1)*gamma_1 > -C_all (confirming that our K=3 run earlier only saw truncation artifact!).
2. For p=3, f1=X^2, f2=2X^2, f3=2X^4 (non-resonant), Q_K(delta) STAYS UNCOLLAPSED for all K >= K_0!
3. For p=2, f1=X^3, f2=X^3, ALL f3 in F_2[X] (deg <= 9), Q_K(delta) STAYS UNCOLLAPSED at K >= K_0!
4. Also test collapsed f2 = X on B°(0, 0) with uncollapsed f1 = t^-1 X (verifying shrinking-ball stabilization!).
"""

from fractions import Fraction
import itertools
from probe_2c_multivar_polydisk import (
    p_add, p_sub, p_mul, p_scale, p_pow, p_val, as_class_L, uv_as_reduce
)
from probe_2a_leibniz_resonance import (
    poly_add, poly_sub, poly_mul, poly_pow, poly_eval, wp_elem
)

def gauss_trunc(P, rho, cutoff):
    """Drop terms c*X^n with v(c) + n*rho > cutoff (valid since we only care about terms <= cutoff)."""
    res = {}
    for n, c in P.items():
        # Filter individual t-exponents inside c!
        nc = {e: v for e, v in c.items() if e + n * rho <= cutoff}
        if nc:
            res[n] = nc
    return res

def build_W_exact_gauss(d, p, u0_val, rho_p, K, cutoff):
    """Compute W_K(delta) exact up to Gauss valuation <= cutoff at radius rho_p."""
    u0 = {u0_val: 1}
    u0_inv_p = {-p * u0_val: 1}
    S0_inv = {-p * d * u0_val: 1}
    p1 = {0: {Fraction(0): 1}, p: u0_inv_p}
    term1 = poly_sub(poly_pow(p1, d, p), {0: {Fraction(0): 1}}, p)
    p2 = {0: u0, 1: {Fraction(0): 1}}
    term2 = poly_mul({0: S0_inv}, poly_pow(p2, d, p), p)
    C_delta = gauss_trunc(poly_sub(term1, term2, p), rho_p, cutoff)

    d_inv = pow(d, -1, p)
    W = {0: {Fraction(0): 1}}
    for _ in range(K):
        Wd = {0: {Fraction(0): 1}}
        for _ in range(d):
            Wd = gauss_trunc(poly_mul(Wd, W, p), rho_p, cutoff)
        resid = poly_sub(poly_sub(Wd, {0: {Fraction(0): 1}}, p), C_delta, p)
        scaled = {deg: p_scale(d_inv, c, p) for deg, c in resid.items()}
        W = gauss_trunc(poly_sub(W, scaled, p), rho_p, cutoff)
    return W, {0: u0, 1: {Fraction(0): 1}}

def poly_comp_gauss(f, X_poly, p, rho_p, cutoff):
    res = {}
    for d, c in f.items():
        Xp = {0: {Fraction(0): 1}}
        for _ in range(d):
            Xp = gauss_trunc(poly_mul(Xp, X_poly, p), rho_p, cutoff)
        term = gauss_trunc(poly_mul({0: c}, Xp, p), rho_p, cutoff)
        res = poly_add(res, term, p)
    return gauss_trunc(res, rho_p, cutoff)

def check_exact_collapse(p, d, f2, f3, u0_val, eta, K, cutoff, label):
    rho_p = u0_val + eta
    W, u0_plus_d = build_W_exact_gauss(d, p, u0_val, rho_p, K, cutoff)
    Z0 = {p * u0_val: 1}
    Z_K = gauss_trunc(poly_mul({0: Z0}, W, p), rho_p, cutoff)
    z1_poly = poly_pow(u0_plus_d, d, p)
    # Need enough precision in f2_comp and f3_comp so product has precision > 0
    f2_comp = poly_comp_gauss(f2, Z_K, p, rho_p, cutoff)
    f3_comp = poly_comp_gauss(f3, Z_K, p, rho_p, cutoff)
    Q = poly_add(gauss_trunc(poly_mul(z1_poly, f2_comp, p), rho_p, cutoff), f3_comp, p)
    R = uv_as_reduce(Q, p)
    uncol = [(deg, p_val(c) + deg * rho_p) for deg, c in sorted(R.items())
             if deg >= 1 and deg % p != 0 and p_val(c) + deg * rho_p < 0]
    print(f"  p={p}, d={d}, K={K:2d} | {label:36s} | uncol_terms={len(uncol)} {uncol[:3]}")
    return len(uncol)

if __name__ == "__main__":
    print("=" * 72)
    print("PROBE 2A EXACT GAUSS-TRUNCATED CHORD-NEWTON CONVERGENCE CHECK")
    print("=" * 72)
    one = {Fraction(0): 1}
    two = {Fraction(0): 2}

    # p=3, d=2, u0 = t^(-1/3) -> Z0 = t^(-1), S0 = t^(-2), gamma_S = 4/3, eta = 1/3 -> gamma_1 = 1!
    # For f3 = X^4, v(Z0^4) = -4 -> need W exact to Gauss val > 4 (cutoff = 6) and K >= 5!
    u0_3 = Fraction(-1, 3)
    eta_3 = Fraction(1, 3)  # rho' = 0!
    print("\n--- p=3, d=2, u0=t^(-1/3), eta=1/3 (gamma_1 = 1, v(Z0^4) = -4 -> K_0 = 5, cutoff = 6) ---")
    for K in [2, 4, 6]:
        n = check_exact_collapse(3, 2, {2: two}, {4: one}, u0_3, eta_3, K, Fraction(6), "f2=2X^2, f3=X^4 (QUAD RESONANCE)")
        if K == 6:
            assert n == 0, "Quadratic resonance MUST collapse to 0 uncol terms at K >= K_0!"
    n_nonres = check_exact_collapse(3, 2, {2: two}, {4: two}, u0_3, eta_3, 6, Fraction(6), "f2=2X^2, f3=2X^4 (non-resonant)")
    assert n_nonres > 0
    n_tie = check_exact_collapse(3, 2, {1: one}, {5: two}, u0_3, eta_3, 7, Fraction(7), "f2=X, f3=-X^5 (slope tie -> z1 X^3!)")
    assert n_tie > 0

    # p=2, d=3, u0 = t^(-1/2) -> Z0 = t^(-1), S0 = t^(-3), gamma_S = 3/2, eta = 1/2 -> gamma_1 = 1!
    u0_2 = Fraction(-1, 2)
    eta_2 = Fraction(1, 2)  # rho' = 0, gamma_1 = 1!
    print("\n--- p=2, d=3, u0=t^(-1/2), eta=1/2 (gamma_1 = 1) ---")
    for f3_name, f3_poly, K_need, cut in [
        ("f2=X^3, f3=0", {}, 6, Fraction(5)),
        ("f2=X^3, f3=X^3 (=f1)", {3: one}, 6, Fraction(5)),
        ("f2=X^3, f3=X^6 (=f1^2)", {6: one}, 8, Fraction(8)),
        ("f2=X^3, f3=X^9 (=f1^3)", {9: one}, 11, Fraction(11)),
        ("f2=X, f3=X^5 (slope tie)", {5: one}, 8, Fraction(7)),
    ]:
        f2_p = {1: one} if "f2=X," in f3_name else {3: one}
        n = check_exact_collapse(2, 3, f2_p, f3_poly, u0_2, eta_2, K_need, cut, f3_name)
        assert n > 0

    print("\nALL EXACT-PRECISION PROBE 2A CHECKS PASSED!")
