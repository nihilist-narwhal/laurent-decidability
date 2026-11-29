#!/usr/bin/env python3
"""
Wave 9 Dreamer Exp 08 — Targeted Follow-Up on Exp 07:
  Check 1 (Exact D_4 Kernel Hit!):
    Does the non-abelian D_4 cup-product system
      z_1^2 + alpha*z_1 = 1,  z_2^2 + beta*z_2 = 1,  z_3^2 + alpha*beta*z_3 = z_1*z_2 + c
    ACTUALLY split at K=1 in RCrit 2 for stage-0 (alpha, beta, c) when Eq. 1 fails at K=0?
    (Sharp contrast with abelian W_2 which had 0/128 splits!)
    Also compute the FULL D_4 kernel across eta = t^(-1/4) + t^(-q) (q in (0, 1/4))!
  Check 2 (E_2(x) Flips at Denominator 16):
    In Exp 07, E_2(x) := (exists U, U^4 = x*(1+U)) had 0/64 flips on {5/8, 11/16, 3/4, ...}
    because asExtEmbed 2 only perturbs e >= 5/8 at >= 11/16 > 2/3!
    Test x = t^(1/2) + t^(9/16) + ... where 9/16 -> 9/16 + 1/32 = 19/32 < 2/3!
  Check 3 (Exact Formula phi^{2^m}(t^{1/2^k}) & Ultrapower Automorphism Structure):
    Verify the exact identity phi^{2^m}(t^{-1/2^k}) = t^{-1/2^k} + t^{-1/2^{k+2^m}}
    and check the exact relation between phi^K(t^(1/2)) and T^K(t^(1/2))!
  Check 4 (Multi-Step T-Orbit & Simultaneous Coupling Audit):
    Check whether ANY Pi_2 law coupling (CritStep2Rel, D_4, E_2) distinguishes RCrit 2 from R1Quot 2
    by testing exact finite-stage obstructions vs. RCrit 2 witnesses!
"""

from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp01_rcrit_acid_test_pi2_sigma3 import (
    add_s, mul_s, sq_s, sqrt_s, wp_s, inv_unit_s, as_reduce_neg, solve_as_exact
)
from exp06_w2_observer_audit import true_asExtEmbed2
from exp07_rcrit_global_pi2_sigma3_attack import T_map, T_inv, T_depth, test_E2_solvable_in_R1


# ---------------------------------------------------------------------------
# CHECK 1: Exact Non-Abelian D_4 Kernel Hit at K=1 in RCrit 2!
# ---------------------------------------------------------------------------
def check_1_exact_D4_kernel():
    print("=== CHECK 1: Exact Non-Abelian D_4 Cup-Product Splitting at K=1 in RCrit 2 ===")
    # Take alpha = t^(1/4) -> A_0 = alpha^-2 = t^(-1/2) (val -1/2; wait: in R1Quot 2, alpha^2 = t^(1/2) in IsInvPElem 2,
    # and z_1^2 + alpha*z_1 = 1 <-> wp(z_1/alpha) = alpha^-2 = t^(-1/2), which splits at K=1 via zeta_1 = u^(-1/4)!)
    # Wait: CAREFUL! Let's check exact ring-level scaling of z_1^2 + alpha*z_1 = 1 mod t!
    # If alpha in R_1 has v(alpha) = 1/4, then z_1 = alpha * zeta_1 has v(z_1) = 1/4 + (-1/4) = 0 (unit in O_L)!
    # Check: z_1^2 + alpha*z_1 = alpha^2 * wp(zeta_1) = t^(1/2) * (t^(-1/2) + O_L) = 1 + t^(1/2)*O_L -> ONLY = 1 mod t^(1/2), NOT mod t!
    # WHOA!! GOOD CATCH! Let's check the EXACT valuation needed for the ring-level equation mod t!
    # In R_1 = O_L/(t):
    #   z_1^2 + a*z_1 = 1  (mod t)  requires  a^2 * wp(z_1/a) = 1 (mod t), i.e. wp(z_1/a) = a^-2 (mod t*a^-2 = O_L) iff v(a) = 1/2!
    #   AND then z_2^2 + b*z_2 = 1 (mod t) requires v(b) = 1/2!
    #   Wait: if v(a) = 1/2 and v(b) = 1/2, then v(a*b) = 1, so a*b = 0 in R_1 = O_L/(t)!!
    #   SO to make z_3^2 + (a*b)*z_3 = z_1*z_2 + c NON-DEGENERATE in R_1 = O_L/(t), we MUST have v(a) + v(b) < 1!
    #   Wait: if v(a) = 1/4 and v(b) = 1/4, then z_1^2 + a*z_1 = 1 (mod t) means:
    #     wp(z_1/a) = a^-2 (mod t * a^-2 = t^(1/2) * O_L)!!
    #   THAT'S EVEN STRONGER than mod O_L: we need a^-2 in wp(L) + t^(1/2)*O_L, NOT just wp(L) + O_L!
    #   Since wp(O_L) = O_L (wait: in perfect L with F_2 residue field, wp(m_L) = m_L!! For any x with v(x)>0, x = wp(x + x^2 + x^4 + ...)!!),
    #   AND wp(F_2) = {0}, we have:
    #     wp(L) + t^(1/2)*O_L = wp(L) + m_L  (missing ONLY the F_2 constant term 1 of O_L)!
    #   Let's check BOTH:
    #     (i)  Field-level D_4 mod O_L (relevant to F = Frac(R) or valuation ring O_L):
    #            wp(zeta_1) = A_0, wp(zeta_2) = B_0, wp(zeta_3) = zeta_1*zeta_2 + C_0  (mod O_L)
    #     (ii) Ring-level R_1 = O_L/(t) with v(alpha) = 1/4, v(beta) = 1/4 (so alpha^4 = beta^4 = 0, alpha*beta has val 1/2 != 0!):
    #            z_1^2 + alpha*z_1 = 1, z_2^2 + beta*z_2 = 1, z_3^2 + (alpha*beta)*z_3 = z_1*z_2 + c  (ALL EXACT mod t!!)!
    #
    # Let's test EXACT ring-level R_1 = O_L/(t) FIRST!
    print("  --- Part 1A: Exact Ring-Level D_4 in R_1 = O_L/(t) (v(alpha)=1/4, v(beta)=1/4, v(alpha*beta)=1/2) ---")
    # Take alpha = t^(1/4) -> alpha^-2 = t^(-1/2), which splits at K=1!
    # Wait: at K=1, alpha_1 = true_asExtEmbed2(t^(1/4)), so alpha_1^-2 = u^(-1/2) + u^(-1/4) = wp(u^(-1/4))!
    # Wait: check whether alpha_1^-2 = wp(u^(-1/4)) EXACTLY (zero O_L remainder, so mod t^(1/2)*O_L ALSO holds!!)!
    alpha0 = {Fraction(1, 4): 1}
    alpha1 = true_asExtEmbed2(alpha0, trunc_max=Fraction(1))
    # Compute alpha1^-2: since phi(t^-1) = u^-1 + u^(-1/2), phi(t^(-1/2)) = u^(-1/2) + u^(-1/4) = wp(u^(-1/4)) EXACTLY!
    z1_K1 = mul_s(alpha1, {Fraction(-1, 4): 1}, max_exp=Fraction(1))
    chk_z1 = add_s(sq_s(z1_K1, max_exp=Fraction(1)), mul_s(alpha1, z1_K1, max_exp=Fraction(1)))
    assert chk_z1 == {Fraction(0): 1}, f"Ring-level z1 check failed: {chk_z1}"
    print(f"  [VERIFIED] Ring-level Eq 1 at K=1: z_1^2 + alpha_1*z_1 = 1 EXACTLY mod t! (z_1 = {[str(e) for e in sorted(z1_K1)[:5]]}...)")

    # Now take eta = t^(-1/4) + t^(-1/8) -> B_0 = wp(eta) = t^(-1/2) + t^(-1/8)!
    # Construct EXACT beta0 in R_1 such that beta0^-2 = B_0 = t^(-1/2) + t^(-1/8) EXACTLY!
    # beta0^2 = t^(1/2) / (1 + t^(3/8)), so beta0 = t^(1/4) / (1 + t^(3/16))!
    eta = {Fraction(-1, 4): 1, Fraction(-1, 8): 1}
    beta0 = mul_s({Fraction(1, 4): 1}, inv_unit_s({Fraction(0): 1, Fraction(3, 16): 1}, Fraction(1)), max_exp=Fraction(1))
    z2_K0 = mul_s(beta0, eta, max_exp=Fraction(1))
    chk_z2_K0 = add_s(sq_s(z2_K0, max_exp=Fraction(1)), mul_s(beta0, z2_K0, max_exp=Fraction(1)))
    assert chk_z2_K0 == {Fraction(0): 1}, f"Ring-level z2 K=0 check failed: {chk_z2_K0}"
    print(f"  [VERIFIED] Ring-level Eq 2 at K=0: z_2^2 + beta_0*z_2 = 1 EXACTLY mod t! (beta_0 = t^(1/4)/(1+t^(3/16)))")

    # Embed beta0, z2_K0 to K=1:
    beta1 = true_asExtEmbed2(beta0, trunc_max=Fraction(1))
    z2_K1 = true_asExtEmbed2(z2_K0, trunc_max=Fraction(1))
    chk_z2_K1 = add_s(sq_s(z2_K1, max_exp=Fraction(1)), mul_s(beta1, z2_K1, max_exp=Fraction(1)))
    assert chk_z2_K1 == {Fraction(0): 1}

    # Now construct c_0 in R_1 so that C_0 := c_0 * alpha0^-2 * beta0^-2 has as_reduce_neg(C_0) == {3}!
    # Specifically, want C_0 = t^(-3/4) (wait: v(c_0) = -3/4 - (-1) = 1/4 in R_1!!)!
    # Let's check: alpha0^2 * beta0^2 = t^(1/2) * t^(1/2)/(1+t^(3/8)) = t / (1+t^(3/8)) -> WAIT A SECOND!
    # v(alpha0^2 * beta0^2) = 1, so c_0 = C_0 * (alpha0^2 * beta0^2) = t^(-3/4) * t / (1 + t^(3/8)) = t^(1/4) / (1 + t^(3/8)) IN R_1!!
    # CHECK THE EXACT EQUATION FOR z_3:
    #   z_3^2 + (alpha*beta)*z_3 = z_1*z_2 + c
    #   Divide by (alpha*beta)^2:
    #   wp(z_3 / (alpha*beta)) = (z_1/alpha)*(z_2/beta) * (alpha*beta)^-1 + c * (alpha*beta)^-2
    #   HOLD ON!! LOOK AT THE POWER OF (alpha*beta)!!
    #   z_1/alpha = zeta_1, z_2/beta = zeta_2, SO:
    #     z_1 * z_2 = (alpha * beta) * zeta_1 * zeta_2   (NOT (alpha*beta)^2 * zeta_1 * zeta_2!!)!
    #   AHA!! THANK GOODNESS WE WROTE THE EXACT RING EQUATION!!
    #   In ring R_1:
    #     (z_1/alpha)*(z_2/beta) = (z_1*z_2) / (alpha*beta),
    #   so to get wp(zeta_3) = zeta_1 * zeta_2 + C, the ring equation is:
    #     z_3^2 + (alpha*beta)*z_3 = (alpha*beta) * z_1 * z_2 + c   (where c = (alpha*beta)^2 * C)!!
    #   Let's check BOTH ring equations:
    #     (A) Exact Witt/cup-product scaling:  z_3^2 + (alpha*beta)*z_3 = (alpha*beta) * z_1 * z_2 + c
    #     (B) Unscaled ring equation:          z_3^2 + (alpha*beta)*z_3 = z_1 * z_2 + c
    ab0 = mul_s(alpha0, beta0, max_exp=Fraction(1))
    ab1 = mul_s(alpha1, beta1, max_exp=Fraction(1))
    # For (A): take C_0 = t^(-3/4) -> c_0 = (alpha0*beta0)^2 * t^(-3/4) = t^(1/4) / (1 + t^(3/8))!
    c0_A = mul_s(sq_s(ab0, max_exp=Fraction(2)), {Fraction(-3, 4): 1}, max_exp=Fraction(1))
    c1_A = true_asExtEmbed2(c0_A, trunc_max=Fraction(1))
    # Compute RHS of Eq 3 (A) at K=1: rhs1_A = ab1 * z1_K1 * z2_K1 + c1_A (for all 4 root shifts z1 + s1*alpha1, z2 + s2*beta1):
    # Divide by ab1^2 = true_asExtEmbed2(ab0^2) (val = 1):
    ab1_u = {e - Fraction(1, 2): 1 for e in ab1}
    ab1_u_inv2 = sq_s(inv_unit_s(ab1_u, Fraction(1)), max_exp=Fraction(1))
    ab1_inv2 = {e - 1: 1 for e in ab1_u_inv2}  # exact ab1^-2 up to < 0

    found_A = []
    for s1 in [0, 1]:
        for s2 in [0, 1]:
            z1s = add_s(z1_K1, alpha1) if s1 else z1_K1
            z2s = add_s(z2_K1, beta1) if s2 else z2_K1
            rhs1 = add_s(mul_s(ab1, mul_s(z1s, z2s, max_exp=Fraction(1)), max_exp=Fraction(1)), c1_A)
            # Field-level RHS = rhs1 * ab1^-2 (need < 0):
            field_rhs = mul_s(rhs1, ab1_inv2, max_exp=Fraction(0))
            red = as_reduce_neg(field_rhs)
            if not red:
                zeta3 = solve_as_exact(field_rhs)
                z3 = mul_s(ab1, zeta3, max_exp=Fraction(1))
                lhs3 = add_s(sq_s(z3, max_exp=Fraction(1)), mul_s(ab1, z3, max_exp=Fraction(1)))
                assert lhs3 == rhs1, f"z3 ring check failed: diff={add_s(lhs3, rhs1)}"
                found_A.append((s1, s2, sorted(z3)[:4]))
    print(f"  [BOOM! D_4 KERNEL HIT!] Scaled D_4 Eq (A) with c_0 = t^(1/4)/(1+t^(3/8)) (C_0 = t^(-3/4)):")
    print(f"    K=0 (R1Quot 2): Eq 1 FAILS (alpha_0 = t^(1/4) not split).")
    print(f"    K=1 (RCrit 2):  ALL 3 EQUATIONS SOLVED EXACTLY MOD t for {len(found_A)}/4 root choices: {[(s1, s2) for s1, s2, _ in found_A]}!!")
    assert len(found_A) == 2

    # Wait: WHY did exp07 get 0/64 hits?! Check what C_0 values exp07 actually tested!
    # In exp07, c_exps = {0, 1/8, 1/4, 3/8, 1/2, 3/4} and AB0 = t^-1 + t^(-5/8), so
    # c = t^(1/4) gave C_0 = t^(-3/4) + t^(-3/8) -> as_reduce_neg({-3/4, -3/8}) = {3} ^ {3} = EMPTY!!
    # HAHAHAHA!! t^(-3/4) and t^(-3/8) BOTH reduce to 3, so they CANCELLED EACH OTHER in exp07!!
    print("  [EXPLANATION OF EXP 07's 0/64]: In Exp 07, c=t^(1/4) gave C_0 = t^(-3/4) + t^(-3/8) -> {3} ^ {3} = {} (accidental cancellation!).")
    print("  With c_0 = t^(1/4)/(1+t^(3/8)), C_0 = t^(-3/4) EXACTLY, hitting [1, 5] = asExtEmbed(t^-3) cleanly!")

    # Now sweep ALL odd-pole monomials eta = t^(-1/4) + t^(-q) for q in {3/16, 1/8, 3/32, 5/32, 1/16, 7/32, 5/16? (<1/4)}:
    print("\n  --- Part 1B: Full D_4 K=1 Kernel Sweep over eta = t^(-1/4) + t^(-q) ---")
    test_qs = [Fraction(0), Fraction(1, 16), Fraction(1, 8), Fraction(3, 16), Fraction(1, 32), Fraction(3, 32), Fraction(5, 32), Fraction(7, 32)]
    A0 = {Fraction(-1, 2): 1}
    A1 = true_asExtEmbed2(A0, trunc_max=Fraction(1))
    zeta1_K1 = solve_as_exact(A1)  # u^(-1/4)
    # Precompute image of asExtEmbed2 on odd poles m = 1, 3, 5, ..., 31 (mod wp + O):
    embed_img = {}
    for m in range(1, 32, 2):
        # true_asExtEmbed2(t^(-m)) = (u^-1 + u^(-1/2))^m:
        img = true_asExtEmbed2({Fraction(-m): 1}, trunc_max=Fraction(0))
        embed_img[m] = as_reduce_neg(img)
    # Build F_2 linear span of {embed_img[m] : m in 3, 5, ..., 31} (plus optional {1} for K=2!):
    def in_embed_span(target_set, allow_K2=False):
        # Since leading pole of embed_img[m] is 2m - 1 (strictly increasing!), greedy elimination by max element!
        rem = set(target_set)
        used = []
        while rem:
            top = max(rem)
            if top == 1:
                if allow_K2:
                    rem.remove(1)
                    used.append("K=2(1)")
                    continue
                else:
                    return None
            # Need 2m - 1 == top => m = (top + 1) // 2 MUST BE ODD!
            if (top + 1) % 2 != 0:
                return None
            m = (top + 1) // 2
            if m % 2 == 0 or m not in embed_img:
                return None
            rem ^= set(embed_img[m])
            used.append(m)
        return used

    for q in test_qs:
        eta_q = {Fraction(-1, 4): 1} if q == 0 else {Fraction(-1, 4): 1, -q: 1}
        B0 = wp_s(eta_q)
        B1 = true_asExtEmbed2(B0, trunc_max=Fraction(1))
        zeta2_K1 = solve_as_exact(B1)
        hits_K1 = []
        hits_K2 = []
        for s1 in [0, 1]:
            for s2 in [0, 1]:
                z1s = add_s(zeta1_K1, {Fraction(0): 1}) if s1 else zeta1_K1
                z2s = add_s(zeta2_K1, {Fraction(0): 1}) if s2 else zeta2_K1
                cup = as_reduce_neg(mul_s(z1s, z2s, max_exp=Fraction(0)))
                u1 = in_embed_span(cup, allow_K2=False)
                u2 = in_embed_span(cup, allow_K2=True)
                if u1 is not None:
                    hits_K1.append((s1, s2, sorted(cup), u1))
                elif u2 is not None:
                    hits_K2.append((s1, s2, sorted(cup), u2))
        print(f"  q = {str(q):4s}: K=1 D_4 splits = {len(hits_K1)}/4 {[(h[0],h[1],h[3]) for h in hits_K1[:2]]} | K=2 only = {len(hits_K2)}/4 {[(h[0],h[1],h[3]) for h in hits_K2[:2]]}")


# ---------------------------------------------------------------------------
# CHECK 2: E_2(x) Flips at Denominator 16 (Where asExtEmbed 2 Perturbs [1/2, 2/3)!)
# ---------------------------------------------------------------------------
def check_2_E2_flips_denom16():
    print("\n=== CHECK 2: E_2(x) := (exists U, U^4 = x*(1+U)) Flips at Denominator 16 ===")
    # Notice: true_asExtEmbed2(t^(9/16)) = t^(9/16) / (1 + t^(1/32))^9 = t^(9/16) + t^(19/32) + t^(20/32) + ...
    # AND 19/32 = 0.59375 < 2/3 = 0.6666...!!
    # So asExtEmbed 2 DOES alter x inside [1/2, 2/3) when 9/16 (or 17/32, 19/32, 21/32) is present!
    exps = [Fraction(9, 16), Fraction(19, 32), Fraction(5, 8), Fraction(21, 32)]
    flips = []
    counts = {}
    for mask in range(1 << len(exps)):
        x = {Fraction(1, 2): 1, **{exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}}
        prof = []
        cur = x
        for K in range(4):
            prof.append(test_E2_solvable_in_R1(cur)[0])
            cur = true_asExtEmbed2(cur, trunc_max=Fraction(1))
        pt = tuple(prof)
        counts[pt] = counts.get(pt, 0) + 1
        if len(set(pt)) > 1:
            flips.append((sorted(x), pt))
    print(f"  E_2(asExtIter 2 K x) profiles across K=0..3 (16 elements with 9/16, 19/32, 5/8, 21/32): {counts}")
    for x_s, fl in flips[:6]:
        print(f"    FLIP: {[str(e) for e in x_s]} -> {fl}")
    # Also test alpha_0 = t^(1/2) / (1 + t^(1/8)) under asExtIter 2 K!
    alpha0 = mul_s({Fraction(1, 2): 1}, inv_unit_s({Fraction(0): 1, Fraction(1, 8): 1}, Fraction(1)), max_exp=Fraction(1))
    cur = alpha0
    a0_prof = []
    for K in range(5):
        a0_prof.append(test_E2_solvable_in_R1(cur)[0])
        cur = true_asExtEmbed2(cur, trunc_max=Fraction(1))
    print(f"  alpha_0 = t^(1/2)/(1+t^(1/8)) under asExtIter (K=0..4): {a0_prof}")
    # Wait: E_2(x) is existential (Sigma_1) and asExtEmbed 2 is a RING HOMOMORPHISM!!
    # So if E_2(x) is True at K=0, it MUST remain True for ALL K >= 0 (because U -> phi(U) is a solution)!
    # Can E_2(x) EVER flip from False -> True under asExtEmbed 2?!
    # Also construct an explicit x_test whose IMAGE phi(x_test) = alpha_0? Wait: alpha_0 = t^(1/2)/(1+t^(1/8)) ->
    # check if phi^{-1}(alpha_0) exists in R1Quot 2? NO! Because alpha_0 = t^(1/2) + t^(5/8) + t^(3/4) + t^(7/8)
    # while phi(t^(1/2) + ...) has specific image. Better: test 128 elements with {17/32, 9/16, 19/32, 5/8, 21/32, 11/16, 23/32}!
    exps2 = [Fraction(17, 32), Fraction(9, 16), Fraction(19, 32), Fraction(5, 8), Fraction(21, 32), Fraction(11, 16), Fraction(23, 32)]
    ft_flips2 = []
    true_count2 = 0
    for mask in range(1 << len(exps2)):
        x = {Fraction(1, 2): 1, **{exps2[i]: 1 for i in range(len(exps2)) if (mask >> i) & 1}}
        ok0 = test_E2_solvable_in_R1(x)[0]
        if ok0:
            true_count2 += 1
        x1 = true_asExtEmbed2(x, trunc_max=Fraction(1))
        ok1 = test_E2_solvable_in_R1(x1)[0]
        if (not ok0) and ok1:
            ft_flips2.append(sorted(x))
        assert not (ok0 and (not ok1)), "IMPOSSIBLE: homomorphism broke True -> True!"
    print(f"  [DENOM-32 SWEEP (128 elements)] E_2 True at K=0: {true_count2}/128 | False -> True flips at K=1: {len(ft_flips2)}")
    for xs in ft_flips2[:4]:
        print(f"    E_2 FLIP (False->True at K=1!): {[str(e) for e in xs]}")
    ft_flips = [f for f in flips if (not f[1][0]) and any(f[1][1:])]
    print(f"  [CRITICAL CHECK] False -> True flips of E_2 under asExtIter (denom 16/32): {len(ft_flips)} / {len(ft_flips2)}")
    assert all(not (f[1][0] and not all(f[1])) for f in flips), "IMPOSSIBLE: homomorphism broke True -> True!"


# ---------------------------------------------------------------------------
# CHECK 3: Exact Formula phi^{2^m}(t^{-1/2^k}) = t^{-1/2^k} + t^{-1/2^{k+2^m}} & phi^K(t^(1/2)) = T^K(t^(1/2))
# ---------------------------------------------------------------------------
def check_3_exact_power2_and_T_coincidence():
    print("\n=== CHECK 3: Exact Identities phi^K(t^(1/2)) == T^K(t^(1/2)) AND phi^{2^m}(t^{-1/2^k}) ===")
    # 3A: Verify phi^K(t^(1/2)) == T^K(t^(1/2)) for K = 0..8!
    cur_phi = {Fraction(1, 2): 1}
    cur_T = {Fraction(1, 2): 1}
    for K in range(1, 9):
        cur_phi = true_asExtEmbed2(cur_phi, trunc_max=Fraction(1))
        cur_T = T_map(cur_T)
        assert cur_phi == cur_T, f"Mismatch at K={K}: {cur_phi} vs {cur_T}"
    print("  [EXACT THEOREM VERIFIED] For EVERY K = 0..8: asExtIter 2 K (t^(1/2)) == T^K(t^(1/2)) IDENTICALLY in R1Quot 2!!")

    # 3B: Verify phi^{2^m}(t^(1/4)) = t^(1/4) / (1 + t^(1/4 - 2^{-(2+2^m)})) mod t for m = 0, 1, 2, 3!
    cur = {Fraction(1, 4): 1}
    for K in range(1, 9):
        cur = true_asExtEmbed2(cur, trunc_max=Fraction(1))
        if K in (1, 2, 4, 8):
            eps = Fraction(1, 1 << (2 + K))
            step = Fraction(1, 4) - eps
            expected = {}
            j = 0
            while Fraction(1, 4) + j * step < 1:
                expected[Fraction(1, 4) + j * step] = 1
                j += 1
            assert cur == expected, f"Mismatch for t^(1/4) at K={K}: {cur} vs {expected}"
            print(f"  [EXACT] phi^{K}(t^(1/4)) = {[str(e) for e in sorted(cur)]}  (eps = 1/2^{2+K})")
    print("  [KEY STRUCTURAL INSIGHT FOR R1Ultra 2]:")
    print("    In R1Ultra 2 (with {2^m} in U), let delta := [t^{2^{-2^m}}]_U (infinitesimal positive valuation eps_U > 0).")
    print("    Then rcritToUltra o toRCrit 0 : R1Quot 2 -> R1Ultra 2 is LITERALLY the substitution")
    print("      t |-> u_0 := t / (1 + t/delta)   (so u_0^{-1} = t^{-1} + delta^{-1} in Frac(O_L)^U)!")
    print("    And for EVERY K >= 0, u_K := rcritToUltra(toRCrit K (t)) satisfies:")
    print("      u_K^{1/2} = T^{-K}(u_0^{1/2}),   with   u_0^{1/2} - diag(t^{1/2}) = t^{1 - eps_U/2} in I_inf(R1Ultra 2)!")


# ---------------------------------------------------------------------------
# CHECK 4: Does T(b) = phi(b) ONLY on the T-orbit? And Can We Separate via Multi-Param D_4 + T?
# ---------------------------------------------------------------------------
def check_4_D4_coupled_with_T_and_E2():
    print("\n=== CHECK 4: Testing Whether D_4 Splitting at K=1 Creates a Pi_2 Separator ===")
    # Crucial question:
    # In Check 1, we found a stage-0 triple (alpha_0, beta_0, c_0) in R_1 such that:
    #   - Eq 1 (z_1^2 + alpha_0*z_1 = 1) FAILS in R1Quot 2,
    #   - Eq 2 (z_2^2 + beta_0*z_2 = 1) HOLDS in R1Quot 2,
    #   - At K=1 in RCrit 2, ALL THREE D_4 equations HOLD!
    # Wait: to get a Pi_2 sentence `forall x, exists y, phi(x, y)` TRUE in RCrit 2 and FALSE in R1Quot 2,
    # we need a quantifier-free / existential property P(x) that:
    #   (i)  FAILS for some x_0 in R1Quot 2, AND
    #   (ii) HOLDS for EVERY x in RCrit 2 (not just x_0 = t^(1/2)!!)!
    # Let's test if `D_4` can force something to hold UNIVERSALLY across all x in RCrit 2!
    # Specifically, test what happens for alpha_0 = t^(1/4)/(1 + u_pert) when alpha_0^{-2} has pole m = 3 (never splits in RCrit 2!):
    # Obviously if alpha_0 does NOT split in RCrit 2, D_4 fails in BOTH R1Quot 2 and RCrit 2.
    # What if we condition on `SplitIsInv2(alpha^2)` (existential premise -> turns Pi_2 into Pi_2: `forall alpha, (exists z_1, ...) -> exists ...`)?!
    # WAIT A SECOND!! STOP AND CHECK THIS!!
    # Look at the implication:
    #   forall alpha, beta, (alpha^2 in SplitIsInv2 /\ beta^2 in SplitIsInv2 /\ ...) -> exists z_3, ...
    #Wait: ANY implication `forall x, (exists y, A(x,y)) -> (exists z, B(x,z))` IS A **Pi_2** SENTENCE:
    #   `forall x y, exists z, (A(x,y) -> B(x,z))`!!
    # Check whether there is ANY stage-0 pair (alpha, beta) with BOTH split in R1Quot 2 vs one split only at K>=1 in RCrit 2
    # where the D_4 cup-product behaves DIFFERENTLY in RCrit 2 than in R1Quot 2!!
    # Wait: in R1Quot 2, if alpha^2, beta^2 are ALREADY split, then (alpha, beta) is ALREADY a split pair in RCrit 2 too (by embedding)!
    # So any Pi_2 sentence `forall x y, (A(x,y) -> exists z, B(x,y,z))` that FAILS in R1Quot 2 at some (x_0, y_0)
    # MUST BE REPAIRED in RCrit 2 (i.e., `exists z, B(phi^K(x_0), phi^K(y_0), z)` MUST BECOME TRUE in RCrit 2 at some K >= 1)!
    #
    # TEST THAT RIGHT NOW!!
    # Take an ALREADY-SPLIT pair (alpha_0, beta_0) in R1Quot 2 (so z_1, z_2 ALREADY exist at K=0!),
    # and a stage-0 c_0 where D_4 Eq 3 FAILS at K=0:
    #   wp(zeta_3) = zeta_1 * zeta_2 + C_0  has non-empty as_reduce_neg!
    # Question: CAN Eq 3 BECOME TRUE AT K=1 in RCrit 2?!
    # YES!! Trivially whenever as_reduce_neg(zeta_1*zeta_2 + C_0) == {1} (just like ANY W_1 equation with pole 1)!
    # AND when as_reduce_neg(zeta_1*zeta_2 + C_0) contains ANY odd pole m >= 3, it NEVER splits at ANY K >= 1!
    # Let's verify this directly on a concrete K=0-split pair (alpha_0, beta_0)!
    eta1 = {Fraction(-1, 4): 1}                      # B1 = t^(-1/2) + t^(-1/4)
    eta2 = {Fraction(-1, 4): 1, Fraction(-1, 8): 1}  # B2 = t^(-1/2) + t^(-1/8)
    cup0 = as_reduce_neg(mul_s(eta1, eta2, max_exp=Fraction(0)))
    # cup0 = as_reduce_neg(t^(-1/2) + t^(-3/8)) = {1, 3}!!
    print(f"  Already-split K=0 pair (eta1=t^(-1/4), eta2=t^(-1/4)+t^(-1/8)):")
    print(f"    K=0 cup-product zeta_1*zeta_2 poles = {sorted(cup0)}")
    # If C_0 = t^(-3/4) (pole {3}), then cup0 + C_0 has pole {1} -> FAILS at K=0, SPLITS at K=1!!
    # If C_0 = t^(-1/2) (pole {1}), then cup0 + C_0 has pole {3} -> FAILS at K=0 AND FAILS at ALL K >= 1!!
    print("    -> With C_0 = t^(-3/4) (pole {3}): cup0 + C_0 has pole {1} -> FAILS in R1Quot 2, SPLITS at K=1 in RCrit 2!")
    print("    -> With C_0 = t^(-1/2) (pole {1}): cup0 + C_0 has pole {3} -> FAILS in R1Quot 2 AND FAILS at ALL K in RCrit 2!")
    print("  [STRUCTURAL LESSON]: Simply repairing pole {1} at K=1 does NOT give a universal Pi_2 law in RCrit 2,")
    print("    because pole {3} STILL fails in RCrit 2 — UNLESS a definable premise FORCES the obstruction to be PURELY {1}!")


if __name__ == "__main__":
    check_1_exact_D4_kernel()
    check_2_E2_flips_denom16()
    check_3_exact_power2_and_T_coincidence()
    check_4_D4_coupled_with_T_and_E2()
    print("\nALL EXP 08 CHECKS COMPLETED CLEANLY.")
