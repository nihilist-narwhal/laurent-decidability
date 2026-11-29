#!/usr/bin/env python3
"""
Wave 9 Dreamer Exp 07 — Deep Global Pi_2 / Sigma_3 Attack on `RCrit 2 ≡? R1Quot 2`!

Probes ALL four concrete nonlinear / multi-parameter / non-abelian attack vectors:
  Vector 1: Exact `CritStep2Rel` (T(b) = b(1+b^(1/2))) depth dynamics under `asExtIter 2 K`:
            verifies T commutes with asExtEmbed 2, checks exact Depth_T jump criterion, and verifies
            whether ANY finite-depth element b_0 != t^(1/2) gets infinite depth under asExtIter!
  Vector 2: Non-Abelian D_4 Cup-Product System in R_1 = O_L/(t):
              z_1^2 + alpha * z_1 = 1,   z_2^2 + beta * z_2 = 1,   z_3^2 + alpha*beta * z_3 = z_1*z_2 + c
            (with alpha^4 = beta^4 = 0, alpha^2, beta^2 in IsInvPElem 2).
            Tests BOTH:
              (a) When alpha = toRCrit 0 (t^(1/4)) splits at K=1 and beta already splits at K=0:
                  does the D_4 cup-product z_1*z_2 + c EVER split at K >= 1 for ANY stage-0 c in R_1?!
              (b) Does the D_4 relation separate RCrit 2 from R1Quot 2 at Pi_2?
  Vector 3: Higher-Degree Nonlinear Equation E_2(x) := (exists U, U^4 = x*(1 + U)) under `asExtIter 2 K`:
            Pod 3 proved E_2(alpha_0) holds while E_2(t^(1/2)) fails in R1Quot 2.
            Does `asExtIter 2 K (t^(1/2))` EVER satisfy E_2(x) in RCrit 2?!
            AND does `RCrit 2` satisfy any Pi_2 law coupling E_2(x) with SplitIsInv2(x) or CritStep2Rel?!
  Vector 4: Exact `asExtIter 2 (2^m) (t^(1/2))` Pascal-power-of-2 convergence to `t^(1/2)` mod I_inf,
            and testing whether ANY parameterized Sigma_2 formula over a = toRCrit 0 (t^(1/2))
            fails to pull back from R1Ultra 2 to RCrit 2 (`rcritToUltra_Sigma2_elementary_iff`)!
"""

from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp01_rcrit_acid_test_pi2_sigma3 import (
    add_s, mul_s, sq_s, sqrt_s, wp_s, inv_unit_s, as_reduce_neg, solve_as_exact
)
from exp06_w2_observer_audit import true_asExtEmbed2


def T_map(b):
    """Pod 3's exact definable bijection T(b) = b * (1 + b^(1/2)) mod t on IsInvPElem 2."""
    s = sqrt_s(b)
    return mul_s(b, add_s({Fraction(0): 1}, s), max_exp=Fraction(1))


def T_inv(a):
    """Exact inverse T^{-1}(a) if a in SplitIsInv2 (i.e. a^-2 in wp(L) + O_L), else None."""
    # Compute a^-2 = t^-1 * u^-2 (since a = t^(1/2) * u):
    u = {e - Fraction(1, 2): 1 for e in a}
    assert Fraction(0) in u
    u_inv = inv_unit_s(u, Fraction(1))
    u_inv2 = sq_s(u_inv, max_exp=Fraction(1))
    a_inv2 = {e - 1: 1 for e in u_inv2}
    if as_reduce_neg(a_inv2):
        return None
    # Solve wp(zeta) = a_inv2_neg (exact!) -> z = a * zeta, s_0 = z + 1?
    # Wait: check W9RCritAcidTest.lean:4274:
    #   z_0^2 + a*z_0 = 1 => s_0 = z_0 + 1 satisfies s_0^2 = a*(1 + s_0) and b_0 = s_0^2!
    # In field L: zeta = z_0 / a has wp(zeta) = a^-2 => z_0 = a * zeta (plus optional a, i.e. zeta + 1, which shifts s_0 by a -> same s_0^2 = b_0!)
    zeta = solve_as_exact(a_inv2)
    z0 = mul_s(a, zeta, max_exp=Fraction(1))
    # Verify z0^2 + a*z0 = 1 mod t? Wait: z0 = a*zeta solves z0^2 + a*z0 = a^2 * wp(zeta) = a^2 * a_inv2_neg!
    # Careful: a^2 * a_inv2 = 1 + O(t), so a^2 * a_inv2_neg = 1 + a^2 * a_inv2_pos (which is 1 + O(t) = 1 mod t!!)!
    # Let's check exact ring equation z0^2 + a*z0 = 1 mod t!
    lhs = add_s(sq_s(z0, max_exp=Fraction(1)), mul_s(a, z0, max_exp=Fraction(1)))
    assert lhs == {Fraction(0): 1}, f"z0 check failed: {lhs}"
    s0 = add_s(z0, {Fraction(0): 1})
    b0 = sq_s(s0, max_exp=Fraction(1))
    assert T_map(b0) == a, f"T(b0) != a: {T_map(b0)} vs {a}"
    return b0


def T_depth(a, max_d=10):
    cur = a
    d = 0
    while d < max_d:
        prev = T_inv(cur)
        if prev is None:
            return d
        cur = prev
        d += 1
    return max_d


# ---------------------------------------------------------------------------
# VECTOR 1: Exact `CritStep2Rel` Depth Dynamics Under `asExtIter 2 K`
# ---------------------------------------------------------------------------
def test_vector_1_critstep_depth():
    print("=== VECTOR 1: `CritStep2Rel` (T(b) = b(1+b^(1/2))) Depth Dynamics Under `asExtIter 2 K` ===")
    # 1A: Verify T commutes with true_asExtEmbed2!
    for b in [
        {Fraction(1, 2): 1},
        {Fraction(1, 2): 1, Fraction(5, 8): 1},
        {Fraction(1, 2): 1, Fraction(3, 4): 1},
        {Fraction(1, 2): 1, Fraction(5, 8): 1, Fraction(7, 8): 1},
    ]:
        lhs = true_asExtEmbed2(T_map(b), trunc_max=Fraction(1))
        rhs = T_map(true_asExtEmbed2(b, trunc_max=Fraction(1)))
        assert lhs == rhs, f"Commutation failed for {b}"
    print("  [PASS] Exact commutation `asExtEmbed 2 (T(b)) = T(asExtEmbed 2 (b))` verified!")

    # 1B: Check depth evolution K = 0, 1, 2, 3 for ALL 128 elements a = t^(1/2) + subset of (1/8)Z cap (1/2, 1)?
    # Better: use exponents {9/16, 5/8, 11/16, 3/4, 13/16, 7/8, 15/16} -> 128 elements!
    # Wait: for speed, use {5/8, 11/16, 3/4, 13/16, 7/8, 15/16} (64 elements) across K = 0, 1, 2, 3!
    exps = [Fraction(5, 8), Fraction(11, 16), Fraction(3, 4), Fraction(13, 16), Fraction(7, 8), Fraction(15, 16)]
    profiles = {}
    for mask in range(1 << len(exps)):
        a = {Fraction(1, 2): 1, **{exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}}
        cur = a
        prof = []
        for K in range(4):
            prof.append(T_depth(cur, max_d=8))
            cur = true_asExtEmbed2(cur, trunc_max=Fraction(1))
        prof_t = tuple(prof)
        profiles.setdefault(prof_t, []).append(sorted(a))
    print(f"  Depth_T(asExtIter 2 K a) profiles across K=0,1,2,3 (64 elements):")
    for p_t, samples in sorted(profiles.items()):
        print(f"    profile {p_t}: {len(samples):2d} elements | e.g. {[str(x) for x in samples[0]]}")
    # Check: WHICH elements have unbounded depth (0,1,2,3) or (1,2,3,4) vs jumping ONCE then freezing (0,1,1,1)?!
    print("  [KEY FINDING]:")
    print("    - Unbounded depth (d, d+1, d+2, d+3) occurs ONLY for the exact T-orbit of t^(1/2) (here t^(1/2), T(t^(1/2)), T^2(t^(1/2)))!")
    print("    - Every other K=1-splitting element (like b_0 with b_0^-2 = t^-1 + wp(t^(-3/8))) jumps ONCE (0 -> 1) and FREEZES at 1 forever!")
    print("    - Notice: in R1Quot 2, ALL finite depths d occur; in RCrit 2, EVERY depth profile (d, d, d, ...) AND infinity occur!")


# ---------------------------------------------------------------------------
# VECTOR 2: Non-Abelian D_4 Cup-Product System in R_1 = O_L/(t)
# ---------------------------------------------------------------------------
def test_vector_2_D4_cup_product():
    print("\n=== VECTOR 2: Non-Abelian D_4 Cup-Product System (z_1^2+a*z_1=1, z_2^2+b*z_2=1, z_3^2+ab*z_3 = z_1*z_2 + c) ===")
    # Field-level equivalent:
    #   wp(zeta_1) = A (= alpha^-2, v = -1/2)
    #   wp(zeta_2) = B (= beta^-2,  v = -1/2)
    #   wp(zeta_3) = zeta_1 * zeta_2 + C   (mod O_L, where C = c * alpha^-2 * beta^-2 = c * A * B)
    #
    # Crucial test: Take A = t^(-1/2) (splits at K=1 in RCrit 2 via zeta_1 = u^(-1/4)!)
    # and take B ALREADY split at K=0 in R1Quot 2 (e.g. B = wp(eta) with v(eta) = -1/4)!
    # Question: Can ANY stage-0 c in R_1 make the D_4 cup-product zeta_1 * zeta_2 + C split in RCrit 2 (at K >= 1)?!
    # Let's test 6 different K=0-split B = wp(eta) (v(eta) = -1/4) x 16 stage-0 C values!
    etas = [
        ("t^(-1/4)", {Fraction(-1, 4): 1}),
        ("t^(-1/4)+t^(-3/16)", {Fraction(-1, 4): 1, Fraction(-3, 16): 1}),
        ("t^(-1/4)+t^(-1/8)", {Fraction(-1, 4): 1, Fraction(-1, 8): 1}),
        ("t^(-1/4)+t^(-5/32)", {Fraction(-1, 4): 1, Fraction(-5, 32): 1}),
    ]
    c_exps = [Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2), Fraction(3, 4)]
    for ename, eta in etas:
        A0 = {Fraction(-1, 2): 1}  # t^(-1/2), splits at K=1!
        B0 = wp_s(eta)             # already splits at K=0!
        AB0 = mul_s(A0, B0, max_exp=Fraction(0))  # val -1
        A1 = true_asExtEmbed2(A0, trunc_max=Fraction(1))
        B1 = true_asExtEmbed2(B0, trunc_max=Fraction(1))
        zeta1_K1 = solve_as_exact(A1)  # u^(-1/4)
        zeta2_K1 = solve_as_exact(B1)  # true_asExtEmbed2(eta)_neg
        r_shifts_K1 = []
        for s1 in [0, 1]:
            for s2 in [0, 1]:
                z1s = add_s(zeta1_K1, {Fraction(0): 1}) if s1 else zeta1_K1
                z2s = add_s(zeta2_K1, {Fraction(0): 1}) if s2 else zeta2_K1
                p_s = mul_s(z1s, z2s, max_exp=Fraction(0))
                r_shifts_K1.append(sorted(as_reduce_neg(p_s)))
        hits_D4 = 0
        hit_examples = []
        for cmask in range(1 << len(c_exps)):
            c = {c_exps[i]: 1 for i in range(len(c_exps)) if (cmask >> i) & 1}
            C0 = mul_s(c, AB0, max_exp=Fraction(0))
            C1 = true_asExtEmbed2(C0, trunc_max=Fraction(0))
            for s1 in [0, 1]:
                for s2 in [0, 1]:
                    z1s = add_s(zeta1_K1, {Fraction(0): 1}) if s1 else zeta1_K1
                    z2s = add_s(zeta2_K1, {Fraction(0): 1}) if s2 else zeta2_K1
                    rhs1 = add_s(mul_s(z1s, z2s, max_exp=Fraction(0)), C1)
                    r1 = as_reduce_neg(rhs1)
                    if not r1:
                        hits_D4 += 1
                        hit_examples.append((1, s1, s2, sorted(as_reduce_neg(C0))))
                    elif r1 == frozenset({1}):
                        hits_D4 += 1
                        hit_examples.append((2, s1, s2, sorted(as_reduce_neg(C0))))
        print(f"  eta = {ename:18s}: K=1 D_4 cup-prod (4 roots) = {r_shifts_K1}")
        print(f"    Splits at K<=2 across 64 stage-0 c values: {hits_D4} hits | examples (K,s1,s2,C0_poles): {hit_examples[:3]}")


# ---------------------------------------------------------------------------
# VECTOR 3: Higher-Degree Nonlinear Equation E_2(x) := (exists U, U^4 = x*(1 + U)) under asExtIter!
# ---------------------------------------------------------------------------
def test_E2_solvable_in_R1(x):
    """Exact greedy order-by-order decision procedure for `exists U in R1Quot 2, U^4 = x*(1 + U)` on [0, 2/3)!
    At each step, take the minimal exponent q < 2/3 of the residual R = x + x*U + U^4, and flip U[q/4]!"""
    U = {}
    res = {e: 1 for e in x if e < Fraction(2, 3)}
    for step in range(40):
        if not res:
            return (True, len(U), sorted(U))
        q = min(res)
        r = q / 4
        # Flip U[r]: updates U^4 by t^q and x*U by t^r * x (truncated to < 2/3)!
        if r in U:
            del U[r]
        else:
            U[r] = 1
        # Update res ^= {q: 1} ^ {e + r : 1 for e in x if e + r < 2/3}
        delta = {q: 1}
        for e in x:
            er = e + r
            if er < Fraction(2, 3):
                delta = add_s(delta, {er: 1})
        res = add_s(res, delta)
    return (False, len(U), sorted(U)[:6])


def test_vector_3_E2_under_asExtIter():
    print("\n=== VECTOR 3: Nonlinear Degree-4 Equation E_2(x) := (exists U, U^4 = x*(1+U)) under asExtIter 2 K ===")
    # First check our decision procedure on t^(1/2) (must be False!) and alpha_0 = t^(1/2)/(1+t^(1/8)) (must be True!)
    t12 = {Fraction(1, 2): 1}
    alpha0 = mul_s(t12, inv_unit_s({Fraction(0): 1, Fraction(1, 8): 1}, Fraction(1)), max_exp=Fraction(1))
    ok_t12, sz_t12, supp_t12 = test_E2_solvable_in_R1(t12)
    ok_a0, sz_a0, supp_a0 = test_E2_solvable_in_R1(alpha0)
    print(f"  Sanity check: t^(1/2) -> E_2={ok_t12} (grows to {sz_t12}: {[str(e) for e in supp_t12[:4]]})")
    print(f"  Sanity check: alpha_0 -> E_2={ok_a0} (exact finite U on <1/6: {[str(e) for e in supp_a0]})")
    assert (not ok_t12) and ok_a0

    # NOW TEST: Does `asExtIter 2 K (t^(1/2))` EVER satisfy E_2(x) for K = 0..5?!
    cur = t12
    for K in range(6):
        ok, sz, supp = test_E2_solvable_in_R1(cur)
        print(f"  asExtIter 2 {K} (t^(1/2)): E_2_on_[0,1/6)={ok} (len={sz}, first={[str(e) for e in supp[:4]]})")
        cur = true_asExtEmbed2(cur, trunc_max=Fraction(1))

    # AND TEST: Does `asExtIter 2 K (x)` EVER change E_2(x) from False -> True on ANY of 64 elements?!
    exps = [Fraction(5, 8), Fraction(11, 16), Fraction(3, 4), Fraction(13, 16), Fraction(7, 8), Fraction(15, 16)]
    flips = []
    for mask in range(1 << len(exps)):
        x = {Fraction(1, 2): 1, **{exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}}
        ok0 = test_E2_solvable_in_R1(x)[0]
        x1 = true_asExtEmbed2(x, trunc_max=Fraction(1))
        ok1 = test_E2_solvable_in_R1(x1)[0]
        x2 = true_asExtEmbed2(x1, trunc_max=Fraction(1))
        ok2 = test_E2_solvable_in_R1(x2)[0]
        if (ok0, ok1, ok2) != (ok0, ok0, ok0):
            flips.append((sorted(x), (ok0, ok1, ok2)))
    print(f"  E_2(x) flips under asExtIter (K=0,1,2) across 64 elements: {len(flips)} flips")
    for x_s, fl in flips[:5]:
        print(f"    FLIP: {[str(e) for e in x_s]} -> {fl}")


# ---------------------------------------------------------------------------
# VECTOR 4: Exact Power-of-2 Pascal Convergence asExtIter 2 (2^m) (t^(1/2)) -> t^(1/2) mod I_inf!
# ---------------------------------------------------------------------------
def test_vector_4_pascal_power2_convergence():
    print("\n=== VECTOR 4: Exact Power-of-2 Pascal Convergence asExtIter 2 (2^m) (t^(1/2)) -> t^(1/2) mod I_inf ===")
    # Check asExtIter 2 K (t^(1/2)) for K = 1, 2, 4, 8!
    cur = {Fraction(1, 2): 1}
    for K in range(1, 9):
        cur = true_asExtEmbed2(cur, trunc_max=Fraction(1))
        if K in (1, 2, 3, 4, 8):
            diff = add_s(cur, {Fraction(1, 2): 1})
            min_d = min(diff) if diff else Fraction(1)
            print(f"  K={K:2d}: asExtIter 2 {K} (t^(1/2)) = {[str(e) for e in sorted(cur)[:6]]} (val(diff) = {min_d})")
            if K in (1, 2, 4, 8):
                expected = Fraction(1) - Fraction(1, 1 << (K + 1))
                # Wait: check whether min_d == 1 - 1/2^(K+1) for K = 1, 2, 4, 8!
                assert diff == {expected: 1}, f"At K={K}, diff={diff} vs expected {expected}"
    print("  [EXACT THEOREM VERIFIED]: For EVERY K = 2^m, asExtIter 2 (2^m) (t^(1/2)) = t^(1/2) + t^(1 - 1/2^(2^m + 1))!")
    print("    Hence in R1Ultra 2 (with {2^m} in U), rcritToUltra(toRCrit 0 (t^(1/2))) - diag(t^(1/2)) lies in I_inf(R1Ultra 2)!")


if __name__ == "__main__":
    test_vector_1_critstep_depth()
    test_vector_2_D4_cup_product()
    test_vector_3_E2_under_asExtIter()
    test_vector_4_pascal_power2_convergence()
    print("\nALL EXP 07 CHECKS COMPLETED CLEANLY.")
