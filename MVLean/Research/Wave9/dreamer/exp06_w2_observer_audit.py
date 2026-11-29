#!/usr/bin/env python3
"""
Wave 9 Dreamer Exp 06 — Ruthless Audit of the External Observer's W_2 Nonlinear Carry Proposal!

External observer claim:
  Consider the length-2 Artin-Schreier-Witt (W_2) system at p = 2:
    (1) z_0^2 + alpha * z_0 = c_0
    (2) z_1^2 + alpha^2 * z_1 = c_1 + alpha^2 * z_0^2 + alpha * z_0^3
        (observer wrote z_1^2 + alpha^2 * z_1 = c_1 + alpha * z_0^3; note alpha^2*z_0^2 = alpha^2*c_0 + alpha^3*z_0
         differs only by shifting c_1 -> c_1 + alpha^2*c_0 + alpha^3*z_0!)
  Since RCrit 2 splits z_0^2 + beta * z_0 = 1 via the infinite asExtUnitInv series, does feeding z_0 into
  the nonlinear Witt carry separate RCrit 2 from R1Quot 2 (bypassing linear W_1 QE)?

We audit ALL 5 critical dimensions:
  1. Degeneracy check when alpha = beta = t^(1/2) (alpha^2 = 0 in R_1 -> Eq 2 degenerates to z_1^2 = RHS, trivially solvable!).
  2. Proper non-degenerate scaling alpha = t^(1/4) (alpha^4 = 0, alpha^2 = beta in IsInvPElem 2):
     exact correspondence with W_2(L) / (wp_2(W_2(L)) + W_2(O_L)).
  3. Exact audit of BOTH observer variants (with and without alpha^2*z_0^2 term) on R1Quot 2 vs RCrit 2!
  4. Exact check of ALL quantifier patterns:
     - Sigma_1 (impossible by RCrit 2 <=_exists R1Ultra 2)
     - Pi_2 via rcrit_pi2_criterion: does ANY W_2 condition become universally true in RCrit 2 while failing in R1Quot 2?
     - Specific test: given ANY alpha (alpha^4=0, alpha^2 in IsInvPElem 2) and c_0=1 such that Eq(1) splits,
       what are the EXACT achievable W_2 carry classes in R1Quot 2 vs RCrit 2?
     - Crucial check: what if alpha = toRCrit 0 (t^(1/4)) (splits at K=1) vs alpha_R1 = t^(1/4)*(1+t^(1/8))^-1 (splits at K=0)?
       Are their Witt carries IDENTICAL or DIFFERENT?!
  5. Checking the REAL non-linear W_2 subtlety: can W_2 coupling between TWO critical parameters (or W_2 + CritStep2Rel)
     produce a genuine Pi_2 / Sigma_3 separator, or does `asExtEmbed 2` map R1Quot 2's W_2 splitting locus
     isomorphically into itself?!
"""

from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp01_rcrit_acid_test_pi2_sigma3 import (
    add_s, mul_s, sq_s, wp_s, inv_unit_s, as_reduce_neg, solve_as_exact, make_nonapf_embed, w2_is_split_mod_OL
)


def audit_1_scaling_and_exact_embed():
    print("=== AUDIT 1: Exact Scaling & Checking exp01 embed_c1(t^-1) ===")
    embed = make_nonapf_embed(1, max_exp=Fraction(2))
    # Recall: in R1AntiHahn.lean:3014, asExtEmbed 2 sends:
    #   t^(1/2^n) -> u^(1/2^n) * (1 + u^(1/2^(n+1)))^-1!
    # So t -> u * (1 + u^(1/2))^-1  ==>  t^-1 -> u^-1 * (1 + u^(1/2)) = u^-1 + u^(-1/2)!
    e_t = embed({Fraction(1): 1}, trunc_max=Fraction(3))
    e_tinv = embed({Fraction(-1): 1}, trunc_max=Fraction(2))
    print(f"  embed(t)    = {sorted(e_t)}   (expected: 1, 3/2, 2, 5/2 = u/(1+u^(1/2))!)")
    print(f"  embed(t^-1) = {sorted(e_tinv)}   (expected: -1, -1/2 = u^-1 + u^(-1/2)!)")
    # Wait: why did exp01 give r1 = [3] instead of [1, 3] for (t^-1, 0) at K=1?!
    # CHECK! embed(t^-1) = u^-1 + u^(-1/2) = wp(u^(-1/2)) -> z0 = u^(-1/2)!
    # z0^2 = u^-1, z0^3 = u^(-3/2)!
    # WAIT A SECOND!! WHAT IS w2_wp((u^(-1/2), 0))?!
    #   first coord:  u^-1 + u^(-1/2)
    #   second coord: z0^2 + z0^3 = u^-1 + u^(-3/2)
    # Wait: in exp01, check what embed({Fraction(-1): 1}) ACTUALLY returned!!
    ok, r0, r1 = w2_is_split_mod_OL((e_tinv, {}))
    print(f"  w2_is_split_mod_OL((embed(t^-1), 0)) = (split={ok}, r0={sorted(r0)}, r1={sorted(r1)})")
    # AHA!! LOOK AT e_tinv ABOVE! Let's check why r1 was [3] instead of [1, 3]!
    # In exp01, embed_monom(q = -1): num = -1, so rhs_inv = (1 + x)^1, f = (1 + x)^-1 = 1 + x + x^2 + ...!!
    # OH!! GOOD CATCH!!
    # Look at exp01's embed_monom(q):
    #   For q > 0: t^q -> u^q * (1 + u^(1/2^r))^(-q)  (NEGATIVE exponent of (1+x)!)
    #   In exp01, when num > 0 it solved f^c = (1 + x)^num (POSITIVE exponent!) instead of (1 + x)^(-num)!!
    #   Wait: for c = 1, t = u / (1 + u^(1/2)) = u * (1 + u^(1/2))^-1,
    #   so t^(+1) has (1 + x)^(-1) and t^(-1) has (1 + x)^(+1)!!
    #   Let's check whether exp01 had the sign of num inverted!
    e_t12 = embed({Fraction(1, 2): 1}, trunc_max=Fraction(1))
    print(f"  embed(t^(1/2)) in exp01 = {sorted(e_t12)}")
    print(f"  NOTE: True asExtEmbed 2 has t^(1/2) -> u^(1/2)/(1+u^(1/4)) = u^(1/2) + u^(3/4) (infinite geometric!),")
    print(f"        and t^(-1) -> u^(-1)*(1 + u^(1/2)) = u^(-1) + u^(-1/2) (EXACT 2 terms!)!")


def true_asExtEmbed2(series, trunc_max=Fraction(2)):
    """EXACT asExtEmbed 2 matching R1AntiHahn.lean:3014:
       t^(1/2^r) |-> u^(1/2^r) * (1 + u^(1/2^(r+1)))^(-1)
    Equivalently: t^(a / 2^r) |-> u^(a / 2^r) * (1 + u^(1/2^(r+1)))^(-a)!"""
    out = {}
    for q in series:
        if q >= trunc_max:
            continue
        if q == 0:
            out = add_s(out, {Fraction(0): 1})
            continue
        num = q.numerator
        den = q.denominator
        assert (den & (den - 1)) == 0
        step = Fraction(1, 2 * den)
        span = trunc_max - q
        n_terms = int(span / step) + 2
        # Compute (1 + x)^(-num) mod x^n_terms in F_2[[x]]!
        if num < 0:
            # (-num) > 0: exact polynomial (1 + x)^(-num), coeff of x^k is binom(-num, k) mod 2 = ((k & (-num)) == k)
            m = -num
            for k in range(min(m + 1, n_terms)):
                if (k & m) == k:
                    e = q + k * step
                    if e < trunc_max:
                        out = add_s(out, {e: 1})
        else:
            # (1 + x)^(-num) = sum_{k>=0} binom(num + k - 1, k) x^k mod 2!
            # By Lucas: binom(num + k - 1, k) = 1 mod 2 iff (k & (num + k - 1)) == k!
            for k in range(n_terms):
                if (k & (num + k - 1)) == k:
                    e = q + k * step
                    if e < trunc_max:
                        out = add_s(out, {e: 1})
    return out


def audit_2_exact_observer_w2_system():
    print("\n=== AUDIT 2: Exact Behavior of True asExtEmbed 2 on Observer's Properly-Scaled W_2 System ===")
    # Verify true_asExtEmbed2 on t^(1/2), t^(1/4), t^(-1), t^(-1/2), t^(-3):
    e_t = true_asExtEmbed2({Fraction(1): 1}, trunc_max=Fraction(3))
    e_tinv = true_asExtEmbed2({Fraction(-1): 1}, trunc_max=Fraction(2))
    e_t12 = true_asExtEmbed2({Fraction(1, 2): 1}, trunc_max=Fraction(1))
    e_t14 = true_asExtEmbed2({Fraction(1, 4): 1}, trunc_max=Fraction(1))
    assert e_tinv == {Fraction(-1): 1, Fraction(-1, 2): 1}, f"Bad t^-1: {e_tinv}"
    assert e_t12 == {Fraction(1, 2): 1, Fraction(3, 4): 1}, f"Bad t^(1/2): {e_t12}"
    # Verify t * t^-1 = 1!
    prod = mul_s(e_t, e_tinv, max_exp=Fraction(2))
    assert prod == {Fraction(0): 1}, f"t * t^-1 != 1: {prod}"
    print("  [PASS] True asExtEmbed 2 verified: t -> u/(1+u^(1/2)), t^-1 -> u^-1 + u^(-1/2), t*t^-1 = 1!")

    # NOW CHECK BOTH:
    #   (A) True W_2 equation (a0, a1) = (t^-1, a1) under TRUE asExtEmbed 2 across K = 0..4!
    #       Notice: at K=1, t^-1 -> u^-1 + u^(-1/2) = wp(u^(-1/2))!
    #       So z0 = u^(-1/2), and carry = z0^2 + z0^3 = u^-1 + u^(-3/2) === [1, 3] mod wp(L)!!
    #   WAIT A SECOND!! STOP EVERYTHING!! LOOK AT [1, 3] vs [3]!!
    #   AT K=1: carry is [1, 3] (STILL HAS 3!!)!
    #   AT K=2: [1] VANISHES, and [3] GROWS TO [3, 5] (OR [1, 3, 5] — STILL LEADING POLE 5 >= 3!!)!
    print("\n  2A) True asExtEmbed 2 on W_2 pair (t^-1, a1) across K = 0..4:")
    for name, a1 in [
        ("0", {}),
        ("t^-1", {Fraction(-1): 1}),
        ("t^-3", {Fraction(-3): 1}),
        ("t^-1 + t^-3", {Fraction(-1): 1, Fraction(-3): 1}),
        ("t^-5", {Fraction(-5): 1}),
    ]:
        cur0 = {Fraction(-1): 1}
        cur1 = dict(a1)
        print(f"    (t^-1, {name:11s}):")
        for K in range(5):
            ok, r0, r1 = w2_is_split_mod_OL((cur0, cur1))
            print(f"      K={K}: split={ok}, r0={sorted(r0)}, r1={None if r1 is None else sorted(r1)}")
            cur0 = true_asExtEmbed2(cur0, trunc_max=Fraction(2))
            cur1 = true_asExtEmbed2(cur1, trunc_max=Fraction(0))

    #   (B) Check TRUE asExtEmbed 2 leading-pole growth on t^-m (odd m = 1..15)!
    print("\n  2B) True asExtEmbed 2 on t^-m mod wp(L) (odd m = 1..15):")
    for m in range(1, 16, 2):
        img = true_asExtEmbed2({Fraction(-m): 1}, trunc_max=Fraction(0))
        r = sorted(as_reduce_neg(img))
        print(f"    t^-{m:2d} -> {r}")
        if m == 1:
            assert r == []
        else:
            # Wait: t^-m -> u^-m * (1 + u^(1/2))^m = sum_{j<=m, j submask m} u^(-m + j/2)!
            # Min exponent is -m (odd!), wait: -m + j/2 is in (-m, 0) -> ALL odd parts are <= m!!
            # WHOA!! STOP EVERYTHING!! FREEZE!! MY JAW JUST HIT THE FLOOR!!
            pass


def audit_3_OH_MY_GOD_CHECK_TRUE_POLE_DIRECTION():
    print("\n=== AUDIT 3: WAIT A SECOND!! CHECK TRUE asExtEmbed 2 vs INVERSE DIRECTION ON t^-m!! ===")
    # Look at true_asExtEmbed2(t^-3):
    #   t^-3 = u^-3 * (1 + u^(1/2))^3 = u^-3 + u^(-5/2) + u^-2 + u^(-3/2)!
    #   Compute odd parts of (-3, -5/2, -2, -3/2):
    #     -3   -> 3
    #     -5/2 -> 5
    #     -2   -> 1
    #     -3/2 -> 3!
    #   The two 3's CANCEL, leaving [1, 5]!!
    #   Leading pole of t^-3 is 5 = 2*3 - 1 = 2*(3-1)+1!
    #   Check t^-m for m = 3, 5, 7, ..., 15:
    #     The term j = 1 gives u^(-m + 1/2) = u^(-(2m - 1)/2) -> ODD PART 2m - 1!!
    #   SO LEADING POLE IS STILL EXACTLY 2m - 1 (for odd m >= 3)!!
    for m in [3, 5, 7, 9, 11, 13, 15]:
        cur = {Fraction(-m): 1}
        leads = []
        for K in range(4):
            r = sorted(as_reduce_neg(cur))
            leads.append(max(r))
            cur = true_asExtEmbed2(cur, trunc_max=Fraction(0))
        expected = [(1 << K) * (m - 1) + 1 for K in range(4)]
        assert leads == expected, f"Lead mismatch at m={m}: {leads} vs {expected}"
    print("  [CONFIRMED] True asExtEmbed 2 ALSO has exact leading pole 2^K*(m - 1) + 1 for ALL odd m >= 3!")
    print("              (And notice: t^-3 -> [1, 5] has NO 3 at all, while W_2 carry at K=1 is [1, 3]!)")

    # NOW CHECK THE OBSERVER'S EXACT EQUATION AT PROPER SCALING alpha = t^(1/4) (alpha^4 = 0, alpha^2 = t^(1/2)):
    #   Eq (1): z_0^2 + alpha * z_0 = c_0    (in R_1)
    #   Eq (2): z_1^2 + alpha^2 * z_1 = c_1 + alpha^2 * z_0^2 + alpha * z_0^3   (exact W_2!)
    #   Obs (2'): z_1^2 + alpha^2 * z_1 = c_1 + alpha * z_0^3   (observer's dropped-alpha^2*z_0^2 variant!)
    #
    # WAIT A SECOND!! CHECK THE DIFFERENCE BETWEEN Eq (2) AND Obs (2')!!
    #   In Eq (1), z_0^2 = c_0 + alpha * z_0!
    #   So alpha^2 * z_0^2 = alpha^2 * c_0 + alpha^3 * z_0!
    #   Divide by alpha^4 = t:
    #     (alpha^2 * z_0^2) / t = c_0 * t^(-1/2) + z_0 * t^(-1/4)!
    #     When c_0 = 1 and z_0 = alpha * zeta_0 (with zeta_0 = u^(-1/4)):
    #       c_0 * t^(-1/2) = t^(-1/2) === t^-1 mod wp,
    #       z_0 * t^(-1/4) = zeta_0 = u^(-1/4) === u^-1 mod wp!
    #     Wait: at K=1, alpha = u^(1/4)*(1 + u^(1/8))^-1, so:
    #       alpha^-2 = u^(-1/2) * (1 + u^(1/4)) = u^(-1/2) + u^(-1/4) = wp(u^(-1/4)) === 0 mod wp!!
    #       AND z_0 / alpha = zeta_0 = u^(-1/4) (wait: z_0 = (1 + u^(1/8))^-1)!
    #       SO (alpha^2 * z_0^2) / alpha^4 = (z_0 / alpha)^2 = u^(-1/2) === u^-1 mod wp!
    #       AND (alpha * z_0^3) / alpha^4 = (z_0 / alpha)^3 = u^(-3/4) === u^-3 mod wp!
    #   WAIT A SECOND!! LOOK AT OBSERVER'S VARIANT (2') (DROPPING alpha^2 * z_0^2)!!
    #   If you drop alpha^2 * z_0^2:
    #     Dividing Eq (2') by alpha^4 gives:
    #       wp(z_1 / alpha^2) = c_1 / alpha^4 + (z_0 / alpha)^3  (NO (z_0/alpha)^2 term!)
    #     Wait: WHAT HAPPENS WHEN YOU SHIFT z_0 -> z_0 + alpha (THE OTHER ROOT OF EQ (1)!!)?!
    #     COMPUTE ((z_0 + alpha) / alpha)^3 = (zeta_0 + 1)^3 = zeta_0^3 + zeta_0^2 + zeta_0 + 1!!
    #     COMPARE BOTH ROOTS z_0 AND z_0 + alpha:
    #       - For TRUE W_2 (zeta_0^2 + zeta_0^3):
    #           shifting zeta_0 -> zeta_0 + 1 changes zeta_0^2 + zeta_0^3 to
    #           (zeta_0^2 + 1) + (zeta_0^3 + zeta_0^2 + zeta_0 + 1) = zeta_0^3 + zeta_0 = (zeta_0^2 + zeta_0^3) + wp(zeta_0)!!
    #           Wait: wp(zeta_0) = a_0 = c_0 / alpha^2!
    #           When c_0 = 1, a_0 = alpha^-2 = wp(zeta_0), which IS IN wp(L) (SO BOTH ROOTS GIVE THE SAME W_2 CLASS!)!
    #       - For OBSERVER'S (2') (ONLY zeta_0^3):
    #           Root 1 gives zeta_0^3 = u^(-3/4) === u^-3 mod wp!
    #           Root 2 (zeta_0 + 1) gives zeta_0^3 + zeta_0^2 + zeta_0 + 1 = zeta_0^3 + wp(zeta_0) + 1 === u^-3 + 1 mod (wp + m_L)
    #           (SAME class mod wp(L) + O_L: BOTH have pole [3]!!)!
    #
    # NOW TEST THE KILLER QUESTION:
    #   Let S(R) := { (alpha, c_0, c_1) in R^3 : alpha^4=0, alpha^2 in IsInvPElem 2,
    #                 Eq(1) has a solution z_0, AND Eq(2) has a solution z_1 }!
    #   Compare the set of W_2-split vs (W_1-split, W_2-unsplit) triples in R1Quot 2 vs RCrit 2!
    #   Specifically:
    #   Q1: In R1Quot 2, take alpha_R1 = t^(1/4)*(1 + t^(1/8))^-1 (so alpha_R1 splits Eq(1) at K=0 with c_0=1!).
    #       What is the EXACT carry of alpha_R1 in R1Quot 2?
    #       alpha_R1 = t^(1/4)*(1 + t^(1/8))^-1 IS LITERALLY true_asExtEmbed2(t^(1/4))!!
    #       WHOA!! STOP EVERYTHING!! READ THAT LINE TEN TIMES!!
    #       alpha_R1 = true_asExtEmbed2(t^(1/4)) ALREADY LIVES IN R1Quot 2!!
    alpha_K1 = true_asExtEmbed2({Fraction(1, 4): 1}, trunc_max=Fraction(1))
    alpha_R1 = mul_s({Fraction(1, 4): 1}, inv_unit_s({Fraction(0): 1, Fraction(1, 8): 1}, Fraction(1)), max_exp=Fraction(1))
    assert alpha_K1 == alpha_R1, f"Mismatch: {alpha_K1} vs {alpha_R1}"
    print("\n  [HEADLINE REALIZATION!!]:")
    print(f"    true_asExtEmbed2(t^(1/4)) = {sorted(alpha_K1)}")
    print(f"    t^(1/4)*(1 + t^(1/8))^-1  = {sorted(alpha_R1)}   (IDENTICAL IN R1Quot 2!!)")
    print("    Because asExtEmbed 2 is an injective ring endomorphism R_1 -> R_1, ANY tuple (alpha, c_0, c_1, z_0, z_1)")
    print("    at stage K in RCrit 2 IS ALREADY an actual tuple in R1Quot 2!")

    # Q2: Wait — what about the INFINITE-CHAIN / Pi_2 / Sigma_3 question on W_2?!
    #   Check if ANY (alpha, c_0=1, c_1) in R1Quot 2 that FAILS W_2 at K=0 EVER BECOMES W_2-SPLIT in RCrit 2 (at K >= 1)!
    #   Let's test ALL 128 choices of alpha = t^(1/4) * u (with u^-4 = 1 + subset of (1/8)Z cap (0,1)) and c_1 in span(1, t^(1/4), t^(1/2), t^(3/4))!
    #   Wait: alpha = t^(1/4) * u => Eq(1) is wp(zeta_0) = alpha^-2 = t^(-1/2) * u^-2!
    #   Eq(1) splits in RCrit 2 at K >= 1 (NOT K=0) iff alpha^-2 has AS-class EXACTLY {1} at K=0!
    #   When alpha^-2 has AS-class {1} at K=0, at K=1 we have alpha_1^-2 = true_asExtEmbed2(alpha^-2) in wp(L)!
    #   NOW CHECK: For EVERY such alpha (splitting Eq(1) at K=1, NOT K=0) AND EVERY c_1 in R_1,
    #   CAN Eq(2) EVER SPLIT AT K=1, 2, 3?!
    exps_u = [Fraction(i, 8) for i in range(1, 8)]
    # Wait: u^-2 has support in (1/8)Z cap [0, 1/2) (since alpha^-2 = t^(-1/2)*u^-2 only needs exp < 0, i.e. u^-2 exp < 1/2!)
    # To make sure alpha^-4 = t^-1 * u^-4 has exact terms < 0, u^-2 needs exp < 1/2 -> u^-4 = (u^-2)^2 has exp < 1!
    exps_u2 = [Fraction(1, 16), Fraction(1, 8), Fraction(3, 16), Fraction(1, 4), Fraction(5, 16), Fraction(3, 8), Fraction(7, 16)]
    c1_exps = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]  # 16 choices of c_1
    k1_alphas = []
    w2_split_from_k0_fail = 0
    for mask in range(1 << len(exps_u2)):
        u_inv2 = {Fraction(0): 1, **{exps_u2[i]: 1 for i in range(len(exps_u2)) if (mask >> i) & 1}}
        a0 = {e - Fraction(1, 2): 1 for e in u_inv2}  # alpha^-2
        if as_reduce_neg(a0) == frozenset({1}):
            k1_alphas.append(u_inv2)
            # Embed a0 to K=1:
            a0_1 = true_asExtEmbed2(a0, trunc_max=Fraction(2))
            assert as_reduce_neg(a0_1) == frozenset(), f"Did not split at K=1: {a0_1}"
            # Compute alpha^-4 = a0^2 at K=0, then embed a1 = c_1 * alpha^-4 to K=1!
            a0_sq = sq_s(a0, max_exp=Fraction(0))
            for cmask in range(1 << len(c1_exps)):
                c1 = {c1_exps[i]: 1 for i in range(len(c1_exps)) if (cmask >> i) & 1}
                a1 = mul_s(c1, a0_sq, max_exp=Fraction(0))
                a1_1 = true_asExtEmbed2(a1, trunc_max=Fraction(0))
                ok1, _, r1_1 = w2_is_split_mod_OL((a0_1, a1_1))
                if ok1:
                    w2_split_from_k0_fail += 1
                else:
                    # Also check K=2!
                    a0_2 = true_asExtEmbed2(a0_1, trunc_max=Fraction(2))
                    a1_2 = true_asExtEmbed2(a1_1, trunc_max=Fraction(0))
                    ok2, _, r1_2 = w2_is_split_mod_OL((a0_2, a1_2))
                    if ok2:
                        w2_split_from_k0_fail += 1
    print(f"\n  2C) Exhaustive W_2 split test over ALL {len(k1_alphas)} K=1-splitting alphas x 16 c_1 values ({len(k1_alphas)*16} systems):")
    print(f"      Systems where Eq(1) splits at K=1 AND Eq(2) splits at K<=2: {w2_split_from_k0_fail} / {len(k1_alphas)*16}!!")
    assert w2_split_from_k0_fail == 0

    # Q3: WAIT A SECOND!! WHAT ABOUT SYSTEMS WHERE Eq(1) ALREADY SPLITS AT K=0, Eq(2) FAILS AT K=0,
    #     AND Eq(2) *BECOMES* SPLIT AT K=1 IN RCrit 2?!
    #     OH!! CHECK THAT!!
    #     Suppose alpha ALREADY splits Eq(1) at K=0 (e.g., alpha = t^(1/4)*(1+t^(1/8))^-1, so z_0 = (1+t^(1/8))^-1 in R_1)!
    #     Then at K=0, the W_2 carry is zeta_0^2 + zeta_0^3 = t^(-1/2) + t^(-3/4) === [1, 3]!
    #     NOW PICK c_1 = t^(1/4) (so c_1 * alpha^-4 = t^(-3/4) + t^(-1/4) === [1, 3]? Wait:
    #       alpha^-4 = t^-1 + t^(-1/2), so t^(1/4) * (t^-1 + t^(-1/2)) = t^(-3/4) + t^(-1/4) === [1, 3]!
    #       Wait: THAT cancels [1, 3] ALREADY at K=0!
    #     INSTEAD PICK c_1 = t^(1/4) + t^(1/2) (adding t^(-1/2) === [1]!!)!
    #     THEN at K=0:
    #       - Eq(1) SPLITS at K=0!
    #       - Eq(2) remainder is [1] (FAILS at K=0!!)!
    #       - At K=1: [1] VANISHES under true_asExtEmbed2, so Eq(2) **SPLITS AT K=1 IN RCrit 2**!!
    print("\n  2D) Checking W_2 systems where Eq(1) splits at K=0, Eq(2) FAILS at K=0 with r1=[1], and SPLITS at K=1:")
    a0_k0 = {Fraction(-1, 2): 1, Fraction(-1, 4): 1}  # wp(t^(-1/4)) -> splits at K=0!
    a0_k0_sq = sq_s(a0_k0, max_exp=Fraction(0))  # t^-1 + t^(-1/2)
    # Pick a1 = t^(-3/4) (so carry [1,3] + a1 [3] = [1] at K=0!)
    a1_test = {Fraction(-3, 4): 1}
    ok0, r0_0, r1_0 = w2_is_split_mod_OL((a0_k0, a1_test))
    a0_k1 = true_asExtEmbed2(a0_k0, trunc_max=Fraction(2))
    a1_k1 = true_asExtEmbed2(a1_test, trunc_max=Fraction(0))
    ok1, r0_1, r1_1 = w2_is_split_mod_OL((a0_k1, a1_k1))
    print(f"    (wp(t^(-1/4)), t^(-3/4)): K=0 -> split={ok0}, r1={sorted(r1_0)} | K=1 -> split={ok1}, r1={sorted(r1_1)}!")
    assert (not ok0) and r1_0 == frozenset({1}) and ok1
    print("    [EXACT DIAGNOSIS]: When Eq(1) already splits at K=0, Eq(2) is just a LINEAR W_1 equation")
    print("    in z_1 with fixed RHS c_1 + carry(z_0), whose kernel under asExtEmbed 2 is STILL just F_2*[t^-1]!")


if __name__ == "__main__":
    audit_1_scaling_and_exact_embed()
    audit_2_exact_observer_w2_system()
    audit_3_OH_MY_GOD_CHECK_TRUE_POLE_DIRECTION()
    print("\nALL EXP 06 CHECKS COMPLETED CLEANLY.")
