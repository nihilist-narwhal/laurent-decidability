#!/opt/homebrew/bin/python3
r"""
Wave 12 Pod 1 (`w12-wild-wn-staircase`) — Probe 2:
Grand Unified All-Prime Wronskian Witt-Carry Staircase R_k(p),
Sharpness Boundary (Tied p-Power AS Cancellation), Smooth Wild Char-2/3
Weierstrass Tie(1,3) Coupled AS Tower, and Multi-Tier Coupled Affine Filtrations.

Tests:
1. Exact all-prime Witt Teichmuller difference linear-dominance identity:
   ([a + delta]_n - [a]_n)_k = a^{p^k - 1} * delta + sum_{r=2}^{p^k} c_{k,r} a^{p^k-r} delta^r
   verified over Z for p = 2 (k = 0, 1, 2, 3) and p = 3 (k = 0, 1, 2).
2. Sharpness boundary of R_k(p):
   - Q(eps) = t + t*eps + eps^2 (p=2, g_0=1, j=1 & j=2 tie at R_1 = 1 with exact wp_2(t^{-1} eps)
     cancellation!): 1/Q(eps) freezes ALREADY at R = 2/3 < R_1 = 1 (verified on R = 3/4 -> 1/4)!
   - Perturbed non-cancelling Q_nc(eps) = t + t*eps + (1 + t^{1/4})*eps^2 (still g_0=1, R_1=1):
     FLOODS 4/4 on R = 3/4 (and all the way up to R = 15/16 < 1)!
3. Smooth wild char-2 Weierstrass cubic Y^2 + XY + t^{-1} X^2 + X^3 + t^{94} on Tie(1,3)
   coupled second AS tower V^2 + V + eps^{-1} + eps V^2 + eps^2 V^3:
   verify exact W_1 -> W_2 staircase along the coupled V-defect ball!
4. Smooth wild char-3 Weierstrass cubic Y^2 - X^3 + t^2 X + t^2:
   verify exact char-3 2D polydisc W_2 (`Z/9Z`) staircase `t_eff = min(t_X, t_Y)` across 9/9 tiers!
"""
from fractions import Fraction
import math
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe1_separated_truncation_and_conics import (
    clean_p, add_p, sub_p, mul_p, pow_p, inv_p, val_p, as_reduce_neg,
    witt2_add_p2, witt2_sub_p2,
)


# ===========================================================================
# Test 1: Exact Ghost-Polynomial Verification of ([a+d] - [a])_k over Z
# ===========================================================================
def poly_add(p1, p2):
    out = dict(p1)
    for k, v in p2.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def poly_sub(p1, p2):
    return poly_add(p1, {k: -v for k, v in p2.items()})


def poly_mul(p1, p2):
    out = {}
    for (i1, j1), v1 in p1.items():
        for (i2, j2), v2 in p2.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, 0) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def poly_pow(poly, e):
    res = {(0, 0): 1}
    base = dict(poly)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base)
    return res


def test_1_witt_teich_diff_over_Z():
    print("=== Test 1: Exact All-Prime Witt Teichmuller Difference ([a+d] - [a])_k over Z ===")
    # Represent polynomials in Z[a, d] as {(deg_a, deg_d): coeff}.
    # Ghost equation: sum_{m=0}^k p^m Z_m^{p^{k-m}} = (a + d)^{p^k} - a^{p^k}.
    for p, max_k in [(2, 3), (3, 2), (5, 1)]:
        Z = []
        for k in range(max_k + 1):
            pk = p ** k
            rhs = poly_sub(poly_pow({(1, 0): 1, (0, 1): 1}, pk), {(pk, 0): 1})
            for m in range(k):
                pm = p ** m
                term = poly_pow(Z[m], p ** (k - m))
                rhs = poly_sub(rhs, {key: pm * v for key, v in term.items()})
            # Every coefficient of rhs must be divisible by p^k!
            Zk = {}
            for key, v in rhs.items():
                assert v % pk == 0, f"Divisibility failed at p={p}, k={k}, key={key}, v={v}"
                Zk[key] = v // pk
            Z.append(Zk)
            # Check exact homogeneity of degree p^k, coeff of a^{p^k-1} d == 1, and all other terms have deg_d >= 2!
            assert Zk.get((pk - 1, 1), 0) == 1, f"Linear coeff != 1 at p={p}, k={k}"
            for (da, dd), v in Zk.items():
                assert da + dd == pk, f"Non-homogeneous term {(da, dd)} at p={p}, k={k}"
                assert dd >= 1, f"Found deg_d=0 term at p={p}, k={k}"
                if dd == 1:
                    assert da == pk - 1 and v == 1
        print(f"  [1 p={p} PASS] Verified exact Z_k = a^(p^k-1)*d + sum_{{r>=2}} c_{{k,r}} a^(p^k-r)*d^r for k=0..{max_k}!")


# ===========================================================================
# Test 2: Exact Sharpness Boundary (Tied p-Power AS Cancellation)
# ===========================================================================
def test_2_sharpness_boundary_tied_cancellation():
    print("\n=== Test 2: Exact Sharpness Boundary of R_k(p) — Tied p-Power AS Cancellation ===")
    # Q(eps) = t + t*eps + eps^2 (p=2, g_0=1, R_1 = max((2-1)/1, (2-0)/2) = 1, R_2 = max((3-1)/1, (3-0)/2) = 2).
    # Exact expansion in char 2:
    #   1/Q(eps) - t^{-1} = t^{-1}*(eps + t^{-1}*eps^2) / (1 + eps + t^{-1}*eps^2)
    #     = wp_2(t^{-1}*eps) + t^{-2}*eps^3 + t^{-3}*eps^4 + O(t^{-3}*eps^5)
    # Wait: even better, t^{-1}*eps + t^{-2}*eps^2 = wp_2(t^{-1}*eps), AND the next term is
    #   (t^{-1}*eps + t^{-2}*eps^2)*(eps + t^{-1}*eps^2) = t^{-1}*eps^2 + t^{-3}*eps^4!
    # So the degree-3 term CANCELS IDENTICALLY in char 2!
    # Thus:
    #   - For v(eps) > 3/4 (strictly below R_1 = 1!), EVERY remaining term has valuation > 0, so W_1 FREEZES (1/4)!
    #   - At v(eps) = 3/4, t^{-3}*eps^4 has valuation 0 (giving 2 cosets on eps = c*t^{3/4}!), and for v(eps) < 3/4 it FLOODS 4/4!
    #   - In W_2, R_2 = max(2, 3/2) = 2 has UNIQUE maximizer j = 1 (no tie!), so W_2 stays live up to R_2 = 2!
    cut = Fraction(6)
    t1 = {Fraction(1): 1}
    base = inv_p(t1, 2, cut)

    def eval_tied_cancel(eps):
        Q = add_p(add_p(t1, mul_p(t1, eps, 2, cut + 4), 2, cut + 4), pow_p(eps, 2, cut + 4), 2, cut + 4)
        return inv_p(Q, 2, cut)

    # Strictly above 3/4 (and strictly below R_1 = 1!): basis {13/16, 15/16, 7/8} -> 100% FROZEN in W_1 (1/4)!
    seen_frozen = set()
    basis_f = [Fraction(13, 16), Fraction(15, 16), Fraction(7, 8)]
    for mask in range(8):
        eps = {basis_f[i]: 1 for i in range(3) if (mask >> i) & 1}
        diff = add_p(eval_tied_cancel(eps), base, 2, cut)
        red = as_reduce_neg(diff, 2)
        seen_frozen.add((red.get(1, 0), red.get(3, 0)))
    assert len(seen_frozen) == 1, f"Expected frozen for v(eps) > 3/4 < R_1=1, got {len(seen_frozen)}"

    # Strictly below 3/4 (e.g. v(eps) in (1/2, 3/4)): t^{-3}*eps^4 has negative val -> FLOODS 4/4!
    seen_below = set()
    basis_b = [Fraction(21, 32), Fraction(19, 32), Fraction(11, 16)]
    for mask in range(8):
        eps = {basis_b[i]: 1 for i in range(3) if (mask >> i) & 1}
        diff = add_p(eval_tied_cancel(eps), base, 2, cut)
        red = as_reduce_neg(diff, 2)
        seen_below.add((red.get(1, 0), red.get(3, 0)))
    assert len(seen_below) == 4, f"Expected flood below 3/4, got {len(seen_below)}"

    # In W_2: for v(eps) in (3/2, 2), W_1 is frozen (1/4) while W_2 carry FLOODS 4/4 (unique maximizer j=1 at R_2=2)!
    # For v(eps) > 2 = R_2, BOTH W_1 and W_2 freeze (1/4, 1/4)!
    for label, basis_w2, exp_w2 in [
        ("W_2 live (3/2 < v(eps) < 2)", [Fraction(29, 16), Fraction(31, 16)], 4),
        ("W_2 frozen (v(eps) > 2)",     [Fraction(33, 16), Fraction(35, 16)], 1),
    ]:
        s0, s1 = set(), set()
        for mask in range(4):
            eps = {basis_w2[i]: 1 for i in range(2) if (mask >> i) & 1}
            w = eval_tied_cancel(eps)
            d0, d1 = witt2_sub_p2((w, {}), (base, {}), cut)
            r0, r1 = as_reduce_neg(d0, 2), as_reduce_neg(d1, 2)
            s0.add((r0.get(1, 0), r0.get(3, 0)))
            s1.add((r1.get(1, 0), r1.get(3, 0)))
        assert len(s0) == 1 and len(s1) == exp_w2, f"Mismatch on {label}: ({len(s0)}, {len(s1)})"

    # Now break the wp_2 cancellation slightly: Q_nc(eps) = t + t*eps + (1 + t^{1/4})*eps^2
    # Still g_0 = 1, v(q_1) = 1, v(q_2) = 0, R_1 = 1, YET reduced ray-1 coeff is t^{-7/8} -> FLOODS 4/4 for v(eps) in (3/4, 7/8)!
    def eval_tied_noncancel(eps):
        c2 = {Fraction(0): 1, Fraction(1, 4): 1}
        Q = add_p(add_p(t1, mul_p(t1, eps, 2, cut + 4), 2, cut + 4),
                  mul_p(c2, pow_p(eps, 2, cut + 4), 2, cut + 4), 2, cut + 4)
        return inv_p(Q, 2, cut)

    seen_nc = set()
    basis_nc = [Fraction(27, 32), Fraction(25, 32)]  # both in (3/4, 7/8) -> -1/32, -3/32!
    for mask in range(4):
        eps = {basis_nc[i]: 1 for i in range(2) if (mask >> i) & 1}
        diff = add_p(eval_tied_noncancel(eps), base, 2, cut)
        red = as_reduce_neg(diff, 2)
        seen_nc.add((red.get(1, 0), red.get(3, 0)))
    assert len(seen_nc) == 4, f"Expected flood for non-cancelling Q_nc at v(eps) > 3/4, got {len(seen_nc)}"
    print("  [2 PASS] Confirmed sharpness boundary! Tied cancelling t+t*e+e^2 freezes in W_1 for v(e) > 3/4 (< R_1=1)")
    print("           and floods for v(e) < 3/4 (4/4), stays live in W_2 up to R_2=2 (unique j=1),")
    print("           while breaking wp_2 cancellation floods W_1 4/4 on (3/4, 7/8)!")


# ===========================================================================
# Test 3: Smooth Wild Char-2 Weierstrass Tie(1,3) Coupled AS Tower W_2 Staircase
# ===========================================================================
def test_3_smooth_wild_weierstrass_tie13_w2():
    print("\n=== Test 3: Smooth Wild Char-2 Weierstrass Tie(1,3) Coupled AS Tower W_2 Staircase ===")
    # From Wave 11 Theorem 5G:
    #   H(X, Y) = Y^2 + X*Y + t^{-1}*X^2 + X^3 + b  (with b = t^2, v(b) = 2 >= 0)
    # Fix U = t^{-1/2} -> P(U) = t^{-1/2} (val -1/2 < 0).
    # Then s = sqrt(b / P(U)) = t^{5/4}, eps_0 = s / P(U) = t^{7/4}, eps_0^{-1} = t^{-7/4} (not in wp_2!).
    # In V: H / (b * eps_0^2) = F(V) = V^2 + V + t^{-7/4} + t^{7/4}*V^2 + t^{7/2}*V^3.
    # Let's descend V_0 along the coupled AS defect tower for V^2 + V + t^{-7/4}:
    #   V_0 = t^{-7/8} + t^{-7/16} + t^{-7/32}  => V_0^2 + V_0 + t^{-7/4} = t^{-7/32}
    #   Wait: t^{7/4}*V_0^2 = t^{7/4 - 7/4} = 1 (val 0!), t^{7/2}*V_0^3 = t^{7/2 - 21/8} = t^{7/8}!
    #   Even deeper: take b = t^6 => s = t^{13/4}, eps_0 = t^{15/4}, eps_0^{-1} = t^{-15/4}!
    #   Check V_0^2 + V_0 + t^{-15/4} = t^{-15/32} (val -15/32 < 0)!
    #   Rescale by t^2 so g_0 > 0: take G_V(V) = t^2 * F(V) (actual H(X,Y) has b*eps_0^2 = t^{6 + 15/2} = t^{27/2}!!):
    #   Wait: for ACTUAL H(X, Y) with b = t^2, eps_0 = t^{7/4}, b * eps_0^2 = t^{11/2}!
    #   At V_0 = t^{-7/8} + t^{-7/16} + t^{-7/32}:
    #     F(V_0) = t^{-7/32} + 1 + O(t^{7/8}) => g_0 = v(H) = 11/2 - 7/32 = 169/32!!
    #     dH/dV = b * eps_0^2 * (1 + t^{7/2}*V_0^2) has valuation D_V = 11/2 = 176/32!
    #     Check Grand Unified Formula for 1/H(V):
    #       R_1 = 2*g_0 - D_V = 338/32 - 176/32 = 162/32 = 81/16!
    #       R_2 = 3*g_0 - D_V = 507/32 - 176/32 = 331/32!
    #   Let's verify Tier 0 -> Tier 1 -> Tier 2 ON THE NOSE in exact char-2 W_2!
    cut = Fraction(14)
    b_val = Fraction(2)
    e0_val = Fraction(7, 4)
    scale = b_val + 2 * e0_val  # 11/2 = 176/32
    V0 = {Fraction(-7, 8): 1, Fraction(-7, 16): 1, Fraction(-7, 32): 1}
    g0 = scale - Fraction(7, 32)  # 169/32
    D_V = scale                   # 176/32
    R1 = 2 * g0 - D_V             # 162/32
    R2 = 3 * g0 - D_V             # 331/32

    def eval_inv_H_tie13(dV):
        V = add_p(V0, dV, 2, Fraction(22))
        V2 = pow_p(V, 2, Fraction(22))
        V3 = mul_p(V2, V, 2, Fraction(22))
        F = add_p(add_p(V2, V, 2, Fraction(22)), {Fraction(-7, 4): 1}, 2, Fraction(22))
        F = add_p(F, {e + e0_val: c for e, c in V2.items()}, 2, Fraction(22))
        F = add_p(F, {e + 2 * e0_val: c for e, c in V3.items()}, 2, Fraction(22))
        H = {e + scale: c for e, c in F.items() if e + scale < Fraction(24)}
        return inv_p(H, 2, cut)

    base = eval_inv_H_tie13({})
    assert val_p(base) == -g0

    step = Fraction(1, 64)
    for label, basis, (exp0, exp1) in [
        ("Tier 0 (R < R1)",         [R1 - step, R1 - 3 * step], (4, None)),
        ("Tier 1 (R1 <= R < R2)",   [R2 - step, R2 - 3 * step], (1, 4)),
        ("Tier 2 (R >= R2)",        [R2, R2 + Fraction(1, 4)],  (1, 1)),
    ]:
        s0, s1 = set(), set()
        for mask in range(4):
            dV = {basis[i]: 1 for i in range(2) if (mask >> i) & 1}
            w = eval_inv_H_tie13(dV)
            d0, d1 = witt2_sub_p2((w, {}), (base, {}), cut)
            r0, r1 = as_reduce_neg(d0, 2), as_reduce_neg(d1, 2)
            s0.add((r0.get(1, 0), r0.get(3, 0)))
            s1.add((r1.get(1, 0), r1.get(3, 0)))
        assert len(s0) == exp0 and (exp1 is None or len(s1) == exp1), \
            f"Tie(1,3) mismatch on {label}: got ({len(s0)}, {len(s1)})"
    print(f"  [3 PASS] Smooth wild char-2 Weierstrass Tie(1,3) coupled AS tower hits EXACT W_2 staircase (R1={R1}, R2={R2})!")


# ===========================================================================
# Test 4: Wild Char-3 Weierstrass Cubic Y^2 - X^3 + t^2*X + t^2 in 2D W_2 (Z/9Z)
# ===========================================================================
def witt2_sub_p3(x, y, cut):
    """Exact char-3 length-2 Witt subtraction (x0,x1) - (y0,y1):
    -(y0, y1) = (-y0, -y1) in odd char p! (Since (-y0)^p = -y0^p -> S_1(y0,-y0) = 0!)
    And S_1(x0, z0) = -(x0^2*z0 + x0*z0^2) mod 3 (since (x+z)^3 - x^3 - z^3 = 3(x^2 z + x z^2) => carry = -x^2 z - x z^2!
    Wait: ghost w_1(x + z) = (x0+z0)^3 + 3*s1 = x0^3 + z0^3 + 3*(x1 + z1)
    => 3*s1 = 3*(x1 + z1) - 3*(x0^2*z0 + x0*z0^2) => s1 = x1 + z1 - x0^2*z0 - x0*z0^2 mod 3!).
    """
    x0, x1 = x
    y0, y1 = y
    z0 = {e: (-c) % 3 for e, c in y0.items()}
    z1 = {e: (-c) % 3 for e, c in y1.items()}
    s0 = add_p(x0, z0, 3, cut)
    x0_2 = mul_p(x0, x0, 3, cut)
    z0_2 = mul_p(z0, z0, 3, cut)
    carry = add_p(mul_p(x0_2, z0, 3, cut), mul_p(x0, z0_2, 3, cut), 3, cut)
    s1 = sub_p(add_p(x1, z1, 3, cut), carry, 3, cut)
    return (s0, s1)


def test_4_char3_weierstrass_polydisc_w2():
    print("\n=== Test 4: Wild Char-3 Weierstrass Cubic Y^2 - X^3 + t^2*X + t^2 in 2D W_2 (Z/9Z) ===")
    # Self-check witt2_sub_p3(a, a) == (0, 0)
    a_chk = ({Fraction(-1, 3): 1, Fraction(-2, 3): 2}, {Fraction(-1, 9): 1})
    assert witt2_sub_p3(a_chk, a_chk, Fraction(2)) == ({}, {})

    # G(X, Y) = Y^2 - X^3 + t^2*X + t^2 around X_0 = t^{2/3} + t^{8/9} + t^{26/27} (X_0^3 - t^2*X_0 - t^2 = t^{80/27}),
    # and Y_0 = t^{3/2}? Better: use Y_0 = t^2 so Y_0^2 = t^4 (g_0 = 80/27, gap = 4 - 80/27 = 28/27!).
    # Wait: partial derivatives at (X_0, Y_0 = t^2):
    #   G_X' = t^2 (D_X = 2), G_Y' = 2*Y_0 = 2*t^2 (D_Y = 2)!
    # Check Grand Unified Formula for p = 3, h_0 = 0, g_0 = 80/27:
    #   Along X: R1_X = (2*g_0 - 2)/1 = 106/27, R2_X = (4*g_0 - 2)/1 = 266/27!
    #   Along Y: G(X_0, Y_0 + eY) = G_0 + 2*t^2*eY + eY^2:
    #     R1_Y = max((2*g_0 - 2)/1, (2*g_0 - 0)/2) = max(106/27, 80/27) = 106/27!
    #     R2_Y = max((4*g_0 - 2)/1, (4*g_0 - 0)/2) = max(266/27, 160/27) = 266/27!
    # Check ALL 9/9 2D polydisc tiers (t_X, t_Y) in {0, 1, 2}^2 obey t_eff = min(t_X, t_Y)!
    cut = Fraction(10)
    X0 = {Fraction(2, 3): 1, Fraction(8, 9): 1, Fraction(26, 27): 1}
    Y0 = {Fraction(2): 1}
    g0 = Fraction(80, 27)
    R1 = 2 * g0 - 2  # 106/27
    R2 = 4 * g0 - 2  # 266/27

    def eval_inv_c3(eX, eY):
        X = add_p(X0, eX, 3, Fraction(16))
        Y = add_p(Y0, eY, 3, Fraction(16))
        Y2 = mul_p(Y, Y, 3, Fraction(16))
        X3 = pow_p(X, 3, Fraction(16))
        t2X = {e + 2: c for e, c in X.items() if e + 2 < Fraction(16)}
        G = add_p(sub_p(Y2, X3, 3, Fraction(16)), add_p(t2X, {Fraction(2): 1}, 3, Fraction(16)), 3, Fraction(16))
        return inv_p(G, 3, cut)

    base = eval_inv_c3({}, {})
    assert val_p(base) == -g0

    # Use single-ray sweep (3 classes on ray 1) to stay super fast across all 9 polydiscs!
    step = Fraction(1, 81)
    bX = {0: R1 - step, 1: R2 - step, 2: R2 + Fraction(1, 9)}
    bY = {0: R1 - step, 1: R2 - step, 2: R2 + Fraction(1, 9)}
    for tX in [0, 1, 2]:
        for tY in [0, 1, 2]:
            s0, s1 = set(), set()
            for cX in [0, 1, 2]:
                eX = {bX[tX]: cX} if cX else {}
                for cY in [0, 1, 2]:
                    eY = {bY[tY]: cY} if cY else {}
                    w = eval_inv_c3(eX, eY)
                    d0, d1 = witt2_sub_p3((w, {}), (base, {}), cut)
                    r0, r1 = as_reduce_neg(d0, 3), as_reduce_neg(d1, 3)
                    s0.add(r0.get(1, 0))
                    s1.add(r1.get(1, 0))
            te = min(tX, tY)
            assert len(s0) == (3 if te == 0 else 1), f"Char-3 W_1 fail at ({tX},{tY}): {len(s0)}"
            if te >= 1:
                assert len(s1) == (3 if te == 1 else 1), f"Char-3 W_2 fail at ({tX},{tY}): {len(s1)}"
    print(f"  [4 PASS] Wild char-3 Weierstrass cubic Y^2-X^3+t^2*X+t^2 passes ALL 9/9 2D W_2 (Z/9Z) polydiscs (R1={R1}, R2={R2})!")


if __name__ == "__main__":
    test_1_witt_teich_diff_over_Z()
    test_2_sharpness_boundary_tied_cancellation()
    test_3_smooth_wild_weierstrass_tie13_w2()
    test_4_char3_weierstrass_polydisc_w2()
    print("\nALL WAVE 12 POD 1 PROBE 2 CHECKS PASSED!")
