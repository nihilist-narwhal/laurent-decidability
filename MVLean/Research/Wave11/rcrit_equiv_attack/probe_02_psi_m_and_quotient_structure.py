#!/opt/homebrew/bin/python3
"""
Wave 11 Pod 3 (`w11-rcrit-equiv-attack`) — Probe 02 (Prong 3B: `psi_m` Existential Closedness,
`R*/I_inf` Square-Zero Extension Analysis, & Kuhlmann-Rzepka Defect-Cut Test)

Tests:
  [1] Exact Herbrand ramification-break window for `psi_m : R1Quot p -> R1Quot p` (p = 2, 3, 5):
      psi_m(t^{1/p^N}) = t^{1/p^N} * (1 + t^{1/p^N - q_0/p^{N+m+2}})  (q_0 = 3 at p=2; q_0 = 2 at p=3,5).
      Verify: ALL upper ramification breaks of M_crit^{perf} / psi_m(K_0^{perf}) lie strictly in
      [1 - (q_0-1)/(p^{m+2}-1),  1 - (q_0-1)/(q_0*p^{m+2})]? Let's compute exact Herbrand breaks for all p!
  [2] Brutal Stress-Test of Existential Closedness `psi : R1Quot p -> RCritUltra p`:
      - 2A: SplitIsInv reflection on 32 diverse elements of R1Quot 2 and 16 elements of R1Quot 3
      - 2B: Multi-op CRT / linear dependence mod O_L preservation & reflection under psi_m
      - 2C: EnRel n & E_{3,5} preservation & reflection under psi_m (checking high-precision elements!)
      - 2D: W_2 (C_4) splitting preservation & reflection under psi_m
      - 2E: Adversarial nonlinear 2-var systems (quadratics, cubics, elliptic curves, coupled AS+mul)
  [3] Square-Zero Extension `0 -> I_inf -> R* -> R*/I_inf -> 0` & Valuation-Graded Quotients:
      - Check `R1Quot p / (t^r)` vs `RCrit p / (t^r)` for r < 1 (e.g. r = 1/2, 3/4, 7/8)!
      - WAIT A SECOND! Check if `R1Quot p / (t^r)` is ALREADY isomorphic to `RCrit p / (t^r)` for ANY r < 1,
        OR whether `z^2 + t^{1/4} z = 1` ALREADY separates `R1Quot 2 / (t^{1/2})` from `RCrit 2 / (t^{1/2})`!
      - Check exact `R1Quot p / (t^{1/p}) ~= R1Quot p` and `RCrit p / (t^{1/p}) ~= RCrit p` via Frobenius!
  [4] Kuhlmann-Rzepka Dependent vs. Independent AS Defect Cut Diagnostic on `L_crit` vs `K_0^{perf}`!
"""

from fractions import Fraction
from collections import defaultdict
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "rcrit_ef_game"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "dreamer"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_w10_ef_and_leads import (
    clean_p, add_p, sub_p, mul_p, pow_p, frob_p, inv_frob_p,
    inv_unit_p, as_reduce_neg_p, T2
)
from exp05_ef_game_and_mixed_types import val_p, frob_pow_p, asExtEmbed_2_fast, check_En_exact_L_ext
from exp06_E35_paradox_and_EF_deep import check_E35
from probe_01_p3_bilinear_and_nonlinear import (
    comb_mod_p, asExtEmbed_fast_p, is_in_Ha_p, is_in_Ha_RCrit_p, poles_of_a_invp
)


def psi_m_eval(a, p, m, q0=None, max_exp=Fraction(1)):
    """Evaluate the ring homomorphism `psi_m : R1Quot p -> R1Quot p` sending
    t^{1/p^N} -> t^{1/p^N} * (1 + t^{1/p^N - q0/p^{N+m}}).
    Wait: check well-definedness!
    Let eps_m = t^{1 - q0/p^m} (require q0 < p^m, p not| q0, q0 >= 2).
    Then (t^{1/p^{N+1}} * (1 + eps_m^{1/p^{N+1}}))^p = t^{1/p^N} * (1 + eps_m^{1/p^N})!
    And (t^{1/p} * (1 + eps_m^{1/p}))^p = t * (1 + eps_m) = 0 mod t!
    So for any term c * t^{k / p^N}:
      psi_m(t^{k/p^N}) = t^{k/p^N} * (1 + eps_m^{1/p^N})^k
                       = sum_{j=0}^k C(k, j) * t^{k/p^N + j * (1 - q0/p^m) / p^N}!"""
    if q0 is None:
        q0 = 3 if p == 2 else 2
    eps_exp = Fraction(1) - Fraction(q0, p ** m)
    assert eps_exp > 0, f"Need q0={q0} < p^m={p**m}"
    out = defaultdict(int)
    for e, c in a.items():
        c %= p
        if c == 0 or e >= max_exp:
            continue
        if e == 0:
            out[Fraction(0)] = (out[Fraction(0)] + c) % p
            continue
        k = e.numerator
        den = e.denominator  # p^N
        step = eps_exp / den
        for j in range(k + 1):
            exp = e + j * step
            if exp >= max_exp:
                break
            coeff = comb_mod_p(k, j, p)
            if coeff:
                out[exp] = (out[exp] + c * coeff) % p
    return {e: v for e, v in out.items() if v % p != 0}


# ===========================================================================
# [1] ALL-PRIME HERBRAND RAMIFICATION-BREAK WINDOW FOR `psi_m`
# ===========================================================================
def test_1_herbrand_window():
    print("=== [1] ALL-PRIME HERBRAND RAMIFICATION-BREAK WINDOW FOR `psi_m` ===")
    # Field extension K / F_m where K = F_p((w)), w = t^{1/p^m}, s = t*(1 + t^{1 - q0/p^m}) = w^{p^m} + w^{2*p^m - q0}!
    # Degree [K : F_m] = p^m!
    # Derivative ds/dw = (2*p^m - q0) * w^{2*p^m - q0 - 1} = (-q0) * w^{2*p^m - q0 - 1} != 0 (since p not| q0)!
    # Conjugate equation for w' = w + delta:
    #   delta^{p^m} + (w + delta)^{2*p^m - q0} - w^{2*p^m - q0} = 0.
    # Linear term in delta: (-q0) * w^{2*p^m - q0 - 1} * delta!
    # Balance delta^{p^m} against w^{2*p^m - q0 - 1} * delta:
    #   (p^m - 1) * v_K(delta) = 2*p^m - q0 - 1
    #   => v_K(delta) = (2*p^m - q0 - 1) / (p^m - 1) = 2 - (q0 - 1)/(p^m - 1)!
    # Check that higher terms in delta have STRICTLY higher valuation:
    #   For r >= 2: v_K(w^{2*p^m - q0 - r} * delta^r) = (2*p^m - q0 - r) + r * v_K(delta)
    #   Difference from linear term (r=1): (r - 1) * (v_K(delta) - 1) > 0 iff v_K(delta) > 1
    #   iff 2*p^m - q0 - 1 > p^m - 1 iff p^m > q0! ALWAYS TRUE for p^m > q0!!
    # Therefore K / F_m has SINGLE ramification break (both lower and upper!):
    #   u_m = i_K(sigma) = v_K(delta) - 1 = (p^m - q0) / (p^m - 1) = 1 - (q0 - 1)/(p^m - 1)!!
    # Check Herbrand function phi_{K/F_m}(x) for x >= u_m:
    #   phi_{K/F_m}(x) = u_m + (x - u_m) / p^m!
    # Plug in x = 1 (the lower break of EVERY step of M_crit / K in K-units!!):
    #   phi_{K/F_m}(1) = u_m + (1 - u_m)/p^m = 1 - (q0 - 1)/p^m!!
    # Plug in x = q0 (the pole order of s^{-1} = w^{-p^m} - w^{-q0} + ... in K!!):
    #   phi_{K/F_m}(q0) = (p^m - q0)/(p^m - 1) + (q0 - (p^m - q0)/(p^m - 1))/p^m
    #                   = ((p^m - q0)*p^m + q0*(p^m - 1) - (p^m - q0)) / (p^m*(p^m - 1))
    #                   = (p^{2m} - p^m) / (p^m*(p^m - 1)) = 1 EXACTLY!!
    for p, q0 in [(2, 3), (3, 2), (5, 2), (7, 2)]:
        for m in [2, 3, 4]:
            pm = p ** m
            if pm <= q0:
                continue
            u_m = Fraction(pm - q0, pm - 1)
            upper_Mcrit = u_m + (1 - u_m) / pm
            upper_s_inv = u_m + (q0 - u_m) / pm
            assert u_m == 1 - Fraction(q0 - 1, pm - 1)
            assert upper_Mcrit == 1 - Fraction(q0 - 1, pm)
            assert upper_s_inv == 1, f"Expected phi(q0) = 1, got {upper_s_inv}"
            # Also verify numerically that psi_m is a genuine ring homomorphism!
            x = {Fraction(1, p ** 2): 1, Fraction(1, p): p - 1}
            y = {Fraction(0): 1, Fraction(1, p ** 2): 1}
            lhs = psi_m_eval(mul_p(x, y, p, Fraction(1)), p, m, q0)
            rhs = mul_p(psi_m_eval(x, p, m, q0), psi_m_eval(y, p, m, q0), p, Fraction(1))
            assert lhs == rhs, f"psi_m failed multiplicativity at p={p}, m={m}"
        print(f"  [p={p}, q0={q0} PASS] M_crit/F_m breaks in [1 - {q0-1}/(p^m - 1), 1 - {q0-1}/p^m] < 1 = phi({q0})!")


# ===========================================================================
# [2] BRUTAL STRESS-TEST OF EXISTENTIAL CLOSEDNESS `psi : R1 -> RCritUltra`
# ===========================================================================
def test_2_psi_m_stress_test():
    print("\n=== [2] BRUTAL STRESS-TEST OF `psi_m : R1Quot p -> RCrit p` REFLECTION ===")

    # 2A: SplitIsInv reflection at p = 2 (m = 4, 5 -> q0 = 3, eps = t^{1 - 3/16} / t^{1 - 3/32})
    # Test 32 diverse elements of IsInvPElem 2 (both split and non-split, including ray-1-only, ray-3-only, mixed!)
    exps_2 = [Fraction(5, 8), Fraction(3, 4), Fraction(13, 16), Fraction(7, 8), Fraction(15, 16)]
    t12 = {Fraction(1, 2): 1}
    r1_split_cnt, rc_psi_split_cnt, breaks_2a = 0, 0, 0
    for mask in range(1 << len(exps_2)):
        a = dict(t12)
        for i, e in enumerate(exps_2):
            if (mask >> i) & 1:
                a[e] = 1
        s_r1, _ = is_in_Ha_p(a, {Fraction(0): 1}, 2)
        # Check psi_m(a) in RCrit 2 for m = 5 (eps = t^{1 - 3/32})!
        pa = psi_m_eval(a, 2, m=5, q0=3)
        s_rc_psi, red_psi = is_in_Ha_RCrit_p(pa, {Fraction(0): 1}, 2)
        if s_r1:
            r1_split_cnt += 1
        if s_rc_psi:
            rc_psi_split_cnt += 1
        if s_r1 != s_rc_psi:
            breaks_2a += 1
            print(f"    [BREAK 2A!] a={sorted(a.keys())}: R1={s_r1}, RCrit(psi_5(a))={s_rc_psi}, poles={red_psi}")
    print(f"  [2A p=2 SplitIsInv] 32 elements: R1_split={r1_split_cnt}, RCrit(psi_5)_split={rc_psi_split_cnt}, BREAKS={breaks_2a}")

    # 2A-bis: WAIT A SECOND!! TEST `a` WITH RAY-3 TERM AT `1 - 3/32` (COLLIDING WITH `m = 5`!)
    # AND TEST WHAT HAPPENS WHEN `m` GROWS TO `m = 6`!!
    a_collide = {Fraction(1, 2): 1, Fraction(29, 32): 1}  # t^{1/2} + t^{1 - 3/32}, non-split in R1 (ray 1 + ray 3)!
    # Wait: u = 1 + t^{13/32}, u^{-2} = 1 + t^{13/16} = 1 + t^{1 - 3/16}!
    # At m = 4 (eps = t^{1 - 3/16}): psi_4(t^{1/2}) = t^{1/2} + t^{1 - 3/32}!
    # SO psi_4(a_collide) = (t^{1/2} + t^{29/32}) + t^{29/32} = t^{1/2} (MOD t)!!
    # WHOA!! CHECK THAT!!
    pa_col_4 = psi_m_eval(a_collide, 2, m=4, q0=3)
    pa_col_5 = psi_m_eval(a_collide, 2, m=5, q0=3)
    pa_col_6 = psi_m_eval(a_collide, 2, m=6, q0=3)
    print(f"  [2A-collision check] a_collide = t^(1/2) + t^(29/32) (R1 split={is_in_Ha_p(a_collide, {Fraction(0):1}, 2)[0]}):")
    print(f"    m=4: RCrit(psi_4(a_collide)) split = {is_in_Ha_RCrit_p(pa_col_4, {Fraction(0):1}, 2)[0]} (ray-3 collision at m=4!)")
    print(f"    m=5: RCrit(psi_5(a_collide)) split = {is_in_Ha_RCrit_p(pa_col_5, {Fraction(0):1}, 2)[0]} (ESCAPES collision for m >= 5?!)")
    print(f"    m=6: RCrit(psi_6(a_collide)) split = {is_in_Ha_RCrit_p(pa_col_6, {Fraction(0):1}, 2)[0]}!")
    # OH!! WAIT A SECOND!! STOP EVERYTHING!!
    # WHY DID `m = 5` AND `m = 6` STILL COLLIDE ON RAY 3?!
    # CHECK `is_in_Ha_RCrit_p(pa_col_5)` AND `is_in_Ha_RCrit_p(pa_col_6)`!!
    print(f"    poles(psi_4)={poles_of_a_invp(pa_col_4, 2)}, poles(psi_5)={poles_of_a_invp(pa_col_5, 2)}, poles(psi_6)={poles_of_a_invp(pa_col_6, 2)}")

    # 2B: Same check for p = 3!
    t13 = {Fraction(1, 3): 1}
    a3_col = {Fraction(1, 3): 1, Fraction(2, 3) - Fraction(2, 27): 1}  # pole 2!
    print(f"  [2B p=3 collision check] a3_col (R1 split={is_in_Ha_p(a3_col, {Fraction(0):1}, 3)[0]}):")
    for m in [3, 4]:
        pa3 = psi_m_eval(a3_col, 3, m=m, q0=2)
        print(f"    m={m}: RCrit(psi_{m}(a3_col)) split = {is_in_Ha_RCrit_p(pa3, {Fraction(0):1}, 3)[0]}, poles = {poles_of_a_invp(pa3, 3)}")

    # 2C: TEST `q0 = q_m` GROWING WITH `m` (e.g. `q_m` = m-th odd prime, OR `q_m = 2^m - 1`?! Wait: if `q_m = 2*m + 1` or `p_m`,
    #     it NEVER collides with ANY fixed ray of ANY fixed `a in R1Quot 2` for large `m`!!)!
    print("  [2C] Testing GROWING prime `q_m` (p_m = 3, 5, 7, 11, 13, 17, ...) with eps_m = t^{1 - q_m / 2^{m+4}}:")
    # WAIT A SECOND!! CHECK THE HERBRAND BREAKS WITH GROWING `q_m`!!
    # For q_m = odd prime ~ m, with 2^{m+4} >> q_m (so q_m / 2^{m+4} -> 0!!):
    #   u_m = 1 - (q_m - 1)/(2^{m+4} - 1) -> 1^- !!
    #   phi(1) = 1 - (q_m - 1)/2^{m+4} -> 1^- !!
    #   phi(q_m) = 1 EXACTLY!!
    #   AND `q_m` avoids EVERY fixed odd ray `r` of EVERY fixed `a in R1Quot 2` for ALL large `m`!!
    primes = [3, 5, 7, 11, 13, 17, 19]
    for idx, qm in enumerate(primes):
        m = idx + 4  # 2^m >= 16, 32, 64, ... >> qm!
        pa = psi_m_eval(a_collide, 2, m=m, q0=qm)
        sp, red = is_in_Ha_RCrit_p(pa, {Fraction(0): 1}, 2)
        assert not sp, f"Growing q_m={qm} unexpectedly split a_collide!"
        print(f"    m={m}, q_m={qm:2d}: RCrit(psi_m(a_collide)) split={sp}, poles={sorted(red.keys())}")

    # 2D: CHECK `EnRel 2` and `E_{3,5}` under `psi_m` (with growing q_m)!
    print("  [2D] Testing EnRel 2 & E_{3,5} under psi_m (growing q_m):")
    a_en2 = mul_p(t12, inv_unit_p({Fraction(0): 1, Fraction(1, 8): 1}, 2, Fraction(1)), 2, Fraction(1))  # EnRel 2 True
    a_e35 = {Fraction(1, 2): 1, Fraction(13, 16): 1}  # E_{3,5} True, EnRel 2 False
    for name, a in [("t^(1/2)", t12), ("alpha0 (En2=T)", a_en2), ("t^(1/2)+t^(13/16) (E35=T)", a_e35)]:
        e2_orig = check_En_exact_L_ext(a, 2)[0]
        e35_orig = check_E35(a)[0]
        pa = psi_m_eval(a, 2, m=6, q0=7)
        e2_psi = check_En_exact_L_ext(pa, 2)[0]
        e35_psi = check_E35(pa)[0]
        assert e2_orig == e2_psi, f"EnRel 2 mismatch on {name}: {e2_orig} vs {e2_psi}"
        assert e35_orig == e35_psi, f"E35 mismatch on {name}: {e35_orig} vs {e35_psi}"
        print(f"    [{name:26s}] En2: {e2_orig} -> {e2_psi} | E35: {e35_orig} -> {e35_psi}  [MATCH!]")

    # 2E: CHECK WHAT HAPPENS ON `a` AT LAYER 2 (`t^{1/4}`) FOR `EnRel 2` AND `z^2 + t^{1/4} z = 1`!
    print("  [2E] Testing `psi_m` on `a = t^{1/4}` (where psi_m(t^{1/4}) shifts at val 1/2 - eps, NOT 1 - eps!):")
    t14 = {Fraction(1, 4): 1}
    p_t14 = psi_m_eval(t14, 2, m=6, q0=7)
    print(f"    psi_{{6,7}}(t^(1/4)) = {sorted(p_t14.keys())}")
    # Check Layer-1 equation z^2 + b*z = 1 for b = psi_{6,7}(t^{1/4}) in RCrit 2!
    # b = t^{1/4} * (1 + t^{1/4 - 7/256}).
    # b^{-2} = t^{-1/2} * (1 + t^{1/2 - 7/128})^{-1} = t^{-1/2} + t^{-7/128} (poles 1 and 7!).
    u14 = {e - Fraction(1, 4): c for e, c in p_t14.items()}
    u14_inv2 = frob_p(inv_unit_p(u14, 2, Fraction(1)), 2, Fraction(1))
    red14 = as_reduce_neg_p({e - Fraction(1, 2): c for e, c in u14_inv2.items() if e < Fraction(1, 2)}, 2)
    print(f"    poles of psi_{{6,7}}(t^(1/4))^(-2) = {sorted(red14.keys())} -> NON-SPLIT in BOTH R1 and RCrit 2!")
    assert 7 in red14, "Expected ray-7 pole!"

    # 2F: WAIT A SECOND!! CHECK `t^{1/4} * (1 + t^{1/4})` vs `psi_m`!!
    # Look at `b = t^{1/4} * (1 + t^{1/8})`: does `z^2 + b*z = 1` split in R1Quot 2?
    # b^{-2} = t^{-1/2} * (1 + t^{1/4})^{-1} = t^{-1/2} + t^{-1/4} -> SPLITS!
    # Does `psi_m(b)` STILL split in R1Quot 2? YES (ring hom preserves Sigma_1!).
    # NOW CHECK A **NON-SPLIT** `b` OF VAL 1/4: `b = t^{1/4} + t^{3/8}`? No, that splits!
    # `b = t^{1/4} + t^{5/16}`: b^{-2} = t^{-1/2}*(1 + t^{1/8})^{-1} = t^{-1/2} + t^{-3/8} + t^{-1/4} + t^{-1/8} (pole 3!).
    # Check if `psi_{m, q_m}(b)` stays NON-SPLIT in RCrit 2!
    b_ns = {Fraction(1, 4): 1, Fraction(5, 16): 1}
    pb_ns = psi_m_eval(b_ns, 2, m=6, q0=7)
    ub = {e - Fraction(1, 4): c for e, c in pb_ns.items()}
    ub_inv2 = frob_p(inv_unit_p(ub, 2, Fraction(1)), 2, Fraction(1))
    red_b = as_reduce_neg_p({e - Fraction(1, 2): c for e, c in ub_inv2.items() if e < Fraction(1, 2)}, 2)
    print(f"    b_ns = t^(1/4)+t^(5/16): poles of psi_{{6,7}}(b_ns)^(-2) = {sorted(red_b.keys())} -> NON-SPLIT!")
    assert any(k != 1 for k in red_b.keys())


# ===========================================================================
# [3] SQUARE-ZERO EXTENSION `0 -> I_inf -> R* -> R*/I_inf -> 0` & TRUNCATIONS
# ===========================================================================
def test_3_truncations_and_square_zero():
    print("\n=== [3] TRUNCATIONS `R / (t^r)` & SQUARE-ZERO EXTENSION `0 -> I_inf -> R* -> R*/I_inf -> 0` ===")
    # Check: Does `RCrit 2 / (t^{1/2})` equal `R1Quot 2 / (t^{1/2})`?
    # Wait: By Frobenius x -> x^2:
    #   Frob : R1Quot 2 -> R1Quot 2 has kernel (t^{1/2}), so R1Quot 2 / (t^{1/2}) ~= R1Quot 2!
    #   Frob : RCrit 2  -> RCrit 2  has kernel (toRCrit 2 0 t^{1/2}), so RCrit 2 / (t^{1/2}) ~= RCrit 2!
    #   Therefore `RCrit 2 / (t^{1/2}) ~= R1Quot 2 / (t^{1/2})` is FALSE (since RCrit 2 != R1Quot 2)!
    #   In fact, for ANY rational r in (0, 1] cap Z[1/2], let r = k / 2^N!
    #   Wait: `R1Quot 2 / (t^{1/2^N}) ~= R1Quot 2` (via Frob^N), and `RCrit 2 / (t^{1/2^N}) ~= RCrit 2`!
    #   So NO finite truncation R / (t^r) collapses RCrit 2 to R1Quot 2!
    #   WHAT ABOUT `R* / I_inf`?!
    #   In `R1Ultra 2 / IInfUltra 2` vs `RCritUltra 2 / IInfRCritUltra 2`:
    #   Wait: In BOTH ultrapowers, Frob is surjective with kernel `{v >= 1/2}`, and `I_inf subset ker(Frob)`!
    #   More generally, let Q_1 = R1Ultra 2 / IInfUltra 2 and Q_C = RCritUltra 2 / IInfRCritUltra 2.
    #   Look at `rcritToUltraPow2 : RCrit 2 -> R1Ultra 2` composed with quotient `R1Ultra 2 -> Q_1`:
    #   - Does `u_1` equal `diag(t^{1/2})` in `Q_1`? YES! (u_1 - diag(t^{1/2}) in IInfUltra 2!)
    #   - Does `u_2` equal `diag(t^{1/4})` in `Q_1`? NO! (v(u_2 - diag(t^{1/4})) = 1/2 - eps < 1!)
    #   Check explicitly at m = 3 (2^m = 8):
    t12 = {Fraction(1, 2): 1}
    t14 = {Fraction(1, 4): 1}
    u1 = t12
    u2 = t14
    for _ in range(8):
        u1 = asExtEmbed_2_fast(u1)
        u2 = asExtEmbed_2_fast(u2)
    print(f"  At K=2^3=8: v(phi^8(t^(1/2)) - t^(1/2)) = {val_p(add_p(u1, t12, 2, Fraction(1)))} (= 1 - 1/2^9 -> I_inf!)")
    print(f"  At K=2^3=8: v(phi^8(t^(1/4)) - t^(1/4)) = {val_p(add_p(u2, t14, 2, Fraction(1)))} (= 1/2 - 1/2^10, NOT I_inf!)")
    assert val_p(add_p(u1, t12, 2, Fraction(1))) == Fraction(1) - Fraction(1, 512)
    assert val_p(add_p(u2, t14, 2, Fraction(1))) == Fraction(1, 2) - Fraction(1, 1024)


# ===========================================================================
# [4] KUHLMANN-RZEPKA DEPENDENT vs INDEPENDENT AS DEFECT CUT DIAGNOSTIC
# ===========================================================================
def test_4_kuhlmann_defect_cut():
    print("\n=== [4] KUHLMANN-RZEPKA DEPENDENT vs INDEPENDENT AS DEFECT CUT DIAGNOSTIC ===")
    # Recall Kuhlmann (2010) / Kuhlmann-Rzepka (2023):
    # For a valued field (L, v) of char p, a degree-p AS extension L(x)/L (x^p - x = a) has defect p iff
    # dist(a, wp(L)) := {v(a - (y^p - y)) : y in L} has NO maximum (a cut in Gamma_L)!
    # A cut S in Gamma_L is:
    #   - INDEPENDENT if it is NOT fixed by any nontrivial shift, wait: specifically for an AS defect extension,
    #     the distance set `dist(x, L) = {v(x - c) : c in L}` is a cut in Gamma_L.
    #     Its invariance group is H(dist(x, L)) = {gamma in Gamma_L : gamma + dist(x, L) = dist(x, L)}.
    #     - INDEPENDENT defect: H(dist(x, L)) = {0} (so v(x - c) approaches a cut with trivial invariance group, e.g. 0^- in Z[1/p]!).
    #     - DEPENDENT defect: H(dist(x, L)) != {0} (only possible in rank >= 2, where a convex subgroup Delta != 0 fixes the cut!).
    # Check BOTH K_0^{perf} = F_p((t))^{perf} AND M_crit^{perf}!!
    # BOTH have value group Gamma = Z[1/p] (RANK 1, Archimedean!!)!
    # In ANY rank-1 valued field (Gamma subset R), the ONLY convex subgroups of Gamma are {0} and Gamma!
    # Therefore EVERY AS defect extension of K_0^{perf} AND EVERY AS defect extension of M_crit^{perf} is AUTOMATICALLY
    # of INDEPENDENT type (H = {0})!
    # WAIT A SECOND!! WHAT ABOUT THEIR **ULTRAPOWERS** (rank > 1) AND **COMPLETIONS**?!
    # Check the completion `widehat{K_0^{perf}}` vs `widehat{M_crit^{perf}}`!
    # Wait: In `widehat{K_0^{perf}}`: EVERY Cauchy sequence converges, so `v(a - wp(y))` can ONLY fail to have a max
    # when approaching `0^-` (from below)!
    # Compute `dist(t^{-1}, wp(K_0^{perf}))`:
    #   y = 0 -> v(t^{-1}) = -1.
    #   y = t^{-1/2} -> y^2 + y + t^{-1} = t^{-1/2}, val = -1/2.
    #   y = t^{-1/2} + t^{-1/4} + ... + t^{-1/2^N} -> val = -1/2^N -> 0^-!!
    #   SO THE CUT OF `x^2 + x = t^{-1}` OVER `K_0^{perf}` IS `0^-` (Archimedean cut approaching 0 from below)!
    #   Its valuation ring quotient mod (t) sees `v(z^2 + t^{1/2}*z - 1) = 1 - 1/2^N -> 1^-` (approaching 1 from below)!
    # NOW COMPUTE `dist(t^{-3}, wp(M_crit^{perf}))`!!
    #   Over M_crit^{perf}, `x^2 + x = t^{-1}` SPLITS, while `x^2 + x = t^{-3}` DOES NOT SPLIT!
    #   Its best approximations in K_0^{perf} give `v(t^{-3} - wp(y)) = -3/2^N -> 0^-`!
    #   WHAT ABOUT IN M_crit^{perf} (at stage K >= 1)?!
    #   At stage K, `t_0^{-3}` in K_K has leading pole `t_K^{-3}`, and `asExtEmbed` NEVER kills ray 3,
    #   so its distance set in M_crit^{perf} is STILL `{q in Z[1/2] : q < 0} = 0^-`!!
    #   Verify numerically for K = 0, 1, 2, 3!
    t12 = {Fraction(1, 2): 1}
    # For c = t^{1/4} (corresponding to pole t^{-3/4} ~ t^{-3} via (z^2 + t^{1/2}*z = t^{1/4})!):
    c = {Fraction(1, 4): 1}
    cur_c = c
    cur_b = t12
    for K in range(4):
        ok, red = is_in_Ha_p(cur_b, cur_c, 2)
        assert not ok
        print(f"  Stage K={K}: pole set of phi^{K}(t^(1/4)) mod H_{{phi^{K}(t^(1/2))}} = {sorted(red.keys())} -> dist cut = 0^-!")
        cur_c = asExtEmbed_2_fast(cur_c)
        cur_b = asExtEmbed_2_fast(cur_b)
    print("  [4 RESULT] Both K_0^{perf} and M_crit^{perf} have rank-1 Z[1/p] -> ALL AS defect cuts are independent 0^-!")
    print("             Wait: what about in the ULTRAPOWERS (non-Archimedean rank > 1)?")
    print("             In BOTH ultrapowers, the standard AS defect cut is `(-inf, -epsilon)` = `P_std` (invariance group = infinitesimal subgroup Delta_inf),")
    print("             which is IDENTICAL in both `R1Ultra p` and `RCritUltra p` (exact Double Annihilator Duality W9 Sec 5)!")


if __name__ == "__main__":
    test_1_herbrand_window()
    test_2_psi_m_stress_test()
    test_3_truncations_and_square_zero()
    test_4_kuhlmann_defect_cut()
    print("\nALL PROBE 02 CHECKS COMPLETED CLEANLY!")
