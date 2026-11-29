#!/opt/homebrew/bin/python3
"""
Wave 10 Dreamer Exp 06: Resolving the E_{3,5} Paradox, Exact General W_2 Splitting,
All-(n,m) Tame-Wild Reflection Under `asExtEmbed 2`, and 3-Tuple Nonlinear EF Audit!
"""

from fractions import Fraction
from collections import defaultdict
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[1] / "rcrit_ef_game"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_w10_ef_and_leads import (
    clean_p, add_p, sub_p, mul_p, pow_p, frob_p, inv_frob_p,
    inv_unit_p, as_reduce_neg_p, T2
)
from exp05_ef_game_and_mixed_types import val_p, frob_pow_p, asExtEmbed_2_fast, poles_of_a_inv2


def check_E35(a):
    """Exact fast decision procedure for E_{3,5}(a) := exists U in R1Quot 2, U^8 = a*(1 + U^5).
    In char 2: U^5 = U^4 * U = frob^2(U) * U, and shifting U by >= 1/4 leaves BOTH U^8 and a*U^5 unchanged mod t^1!"""
    tau = Fraction(6, 7)
    U = {Fraction(1, 16): 1}
    def residual(U_cur):
        U4 = frob_pow_p(U_cur, 2, 2, Fraction(1, 2))
        U5 = mul_p(U4, U_cur, 2, Fraction(1, 2))
        return add_p(
            frob_pow_p(U_cur, 2, 3, Fraction(1)),
            mul_p(a, add_p({Fraction(0): 1}, U5, 2, Fraction(1, 2)), 2, Fraction(1)),
            2, Fraction(1)
        )
    for _ in range(30):
        rem = residual(U)
        if not rem:
            return True, U
        r = val_p(rem)
        if r > tau:
            break
        U = add_p(U, {r / 8: 1}, 2, Fraction(1, 4))
    else:
        return False, None
    # Phase 2: Newton step using exact derivative a * U^4 (val = 3/4):
    for _ in range(30):
        rem = residual(U)
        if not rem:
            return True, U
        r = val_p(rem)
        if r <= tau:
            return False, None
        deriv = mul_p(a, frob_pow_p(U, 2, 2, Fraction(1, 2)), 2, Fraction(1))
        vd = val_p(deriv)
        du = {e - vd: c for e, c in deriv.items() if e - vd < Fraction(1) - vd}
        du_inv = inv_unit_p(du, 2, Fraction(1) - vd)
        d = mul_p({e - vd: c for e, c in rem.items()}, du_inv, 2, Fraction(1, 4))
        U = add_p(U, d, 2, Fraction(1, 4))
    rem = residual(U)
    return (rem == {}), (U if rem == {} else None)


def section_1_E35_paradox():
    print("=== [1] RESOLVING THE E_{3,5} PARADOX!! ===")
    # Check b3 = t^(1/2) + t^(3/4) + t^(13/16) + t^(27/32)!
    b3 = {Fraction(1, 2): 1, Fraction(3, 4): 1, Fraction(13, 16): 1, Fraction(27, 32): 1}
    pb3 = asExtEmbed_2_fast(b3)
    p2b3 = asExtEmbed_2_fast(pb3)
    print(f"  b3        = {sorted(b3.keys())}")
    print(f"  phi(b3)   = {sorted(pb3.keys())}")
    print(f"  phi^2(b3) = {sorted(p2b3.keys())}")
    print(f"  E_{{3,5}}(b3)        = {check_E35(b3)[0]}")
    print(f"  E_{{3,5}}(phi(b3))   = {check_E35(pb3)[0]}")
    print(f"  E_{{3,5}}(phi^2(b3)) = {check_E35(p2b3)[0]}")
    # WAIT A SECOND!! CHECK WHAT HAPPENED ON b3!!
    # Why did check_E35(b3) vs check_E35(pb3) vs check_E35(p2b3) behave that way?!
    # Also check an EXHAUSTIVE sweep of ALL 2^6 = 64 elements
    #   b = t^(1/2) + c1*t^(9/16) + c2*t^(5/8) + c3*t^(11/16) + c4*t^(3/4) + c5*t^(13/16) + c6*t^(27/32)
    # (actually 128 elements including 25/32 or 23/32!) for ANY phi-reflection failure `E_{3,5}(b)=False & E_{3,5}(phi(b))=True`!!
    exps = [Fraction(5, 8), Fraction(11, 16), Fraction(3, 4), Fraction(25, 32), Fraction(13, 16), Fraction(27, 32)]
    phi_flips = []
    T_flips = []
    T2_flips = []
    both_T_true = []
    for mask in range(1 << len(exps)):
        b = {Fraction(1, 2): 1}
        for i, e in enumerate(exps):
            if (mask >> i) & 1:
                b[e] = 1
        vb = check_E35(b)[0]
        vpb = check_E35(asExtEmbed_2_fast(b))[0]
        vTb = check_E35(T2(b))[0]
        vT2b = check_E35(T2(T2(b)))[0]
        assert not (vb and not vpb), f"Ring hom violated on {b}!"
        if (not vb) and vpb:
            phi_flips.append(sorted(b.keys()))
        if vb != vTb:
            T_flips.append((sorted(b.keys()), vb, vTb))
        if vb != vT2b:
            T2_flips.append((sorted(b.keys()), vb, vT2b))
        if vb and vTb:
            both_T_true.append(sorted(b.keys()))
    print(f"  Sweep over 64 elems (denom <= 32):")
    print(f"    phi-flips (False -> True): {len(phi_flips)}  {phi_flips[:3]}")
    print(f"    T-flips                  : {len(T_flips)}")
    print(f"    T^2-flips                : {len(T2_flips)}")
    print(f"    BOTH b and T(b) True     : {len(both_T_true)}")

    # ALSO TEST DENOMINATOR 64 (specifically targeting `53/64` and `phi(b) === t^(1/2) + t^(13/16) mod t^(6/7)`!!):
    # Wait: how do we INVERT `phi` modulo `t^(6/7)` directly?!
    # We want `b` such that `phi(b) === t^(1/2) + t^(13/16) (mod t^(6/7))`!
    # Solve greedily for `b` from bottom up!
    target = {Fraction(1, 2): 1, Fraction(13, 16): 1}
    b_inv = {}
    for _ in range(30):
        diff = add_p(asExtEmbed_2_fast(b_inv), target, 2, Fraction(6, 7))
        if not diff:
            break
        q = min(diff.keys())
        b_inv[q] = 1
    diff_after = add_p(asExtEmbed_2_fast(b_inv), target, 2, Fraction(6, 7))
    print(f"\n  [EXACT INVERSE OF phi MOD t^(6/7) FOR TARGET t^(1/2) + t^(13/16)]:")
    print(f"    b_inv (terms < 6/7) = {sorted(b_inv.keys())}")
    print(f"    diff(phi(b_inv), target) mod t^(6/7) = {diff_after}")
    if not diff_after:
        v_bi, U_bi = check_E35(b_inv)
        v_pbi, U_pbi = check_E35(asExtEmbed_2_fast(b_inv))
        v_p2bi, _ = check_E35(asExtEmbed_2_fast(asExtEmbed_2_fast(b_inv)))
        print(f"    E_{{3,5}}(b_inv)        = {v_bi}")
        print(f"    E_{{3,5}}(phi(b_inv))   = {v_pbi}")
        print(f"    E_{{3,5}}(phi^2(b_inv)) = {v_p2bi}")
        if (not v_bi) and v_pbi:
            print("    >>> BOMBSHELL!! E_{3,5} REFLECTION FAILS ON `b_inv`!! <<<")
            print(f"        poles(b_inv^-2) = {poles_of_a_inv2(b_inv)}")


def section_2_general_W2_with_positive_w0():
    print("\n=== [2] EXACT GENERAL W_2 SPLITTING WITH POSITIVE-VALUATION w_0 TERMS ===")
    # Test our two analytic constructions:
    #   (A) w0 = t^{-1/4} + t^{1/8} + t^{1/4} -> W_2 splits DIRECTLY in R1Quot 2!
    #   (B) w0 = t^{-1/4} + t^{1/8}           -> Layer 1 splits in R1Quot 2, W_2 carry has ONLY pole {1},
    #                                            so W_2 FAILS in R1Quot 2 yet SPLITS in phi(b) (stage 1 of RCrit 2)!!
    for label, w0 in [
        ("W_2 splits in R1", {Fraction(-1, 4): 1, Fraction(1, 8): 1, Fraction(1, 4): 1}),
        ("W_2 pole {1} only (splits at stage 1 of RCrit!)", {Fraction(-1, 4): 1, Fraction(1, 8): 1}),
    ]:
        # b^{-2} = w0^2 + w0 (keep < 1/2 so b = t^(1/4)*u mod t is exact!):
        # Wait: b^2 = t^(1/2)*u^2 mod t -> u^2 only needed mod t^(1/2), so b^{-2} = t^{-1/2}*u^{-2} needed mod t^0?
        # CAREFUL!! b = t^(1/4)*u mod t means u is needed mod t^(3/4), so u^{-2} is needed mod t^(3/4)?
        # Wait: in R1Quot 2, z0^2 + b*z0 = 1 <==> (z0/b)^2 + (z0/b) = b^{-2} MODULO t^(1/2)!!
        # Because multiplying by b^2 (val 1/2) turns mod t^(1/2) into mod t^1 (= 0 in R1Quot 2)!!
        b_inv2 = add_p(frob_p(w0, 2, Fraction(1, 2)), w0, 2, Fraction(1, 2))
        u_inv2 = {e + Fraction(1, 2): c for e, c in b_inv2.items()}
        u_b = inv_unit_p(inv_frob_p(u_inv2, 2, Fraction(1)), 2, Fraction(1))
        b = mul_p({Fraction(1, 4): 1}, u_b, 2, Fraction(1))
        z0 = mul_p(b, w0, 2, Fraction(1))
        # Verify EXACT ring equation z0^2 + b*z0 == 1 in R1Quot 2!
        assert add_p(frob_p(z0, 2, Fraction(1)), mul_p(b, z0, 2, Fraction(1)), 2, Fraction(1)) == {Fraction(0): 1}
        # Compute exact W_2 carry RHS = z0 * b, divided by b^4 = t * u_b^4:
        u_inv4 = pow_p(inv_unit_p(u_b, 2, Fraction(1)), 4, 2, Fraction(1))
        rhs_w2 = mul_p(z0, b, 2, Fraction(1))
        carry_R1 = mul_p({e - 1: c for e, c in rhs_w2.items()}, u_inv4, 2, Fraction(0))
        poles_R1 = sorted(as_reduce_neg_p(carry_R1, 2).keys())

        # Now apply phi = asExtEmbed_2_fast to b and z0!
        pb = asExtEmbed_2_fast(b)
        pz0 = asExtEmbed_2_fast(z0)
        assert add_p(frob_p(pz0, 2, Fraction(1)), mul_p(pb, pz0, 2, Fraction(1)), 2, Fraction(1)) == {Fraction(0): 1}
        up = {e - Fraction(1, 4): c for e, c in pb.items()}
        up_inv4 = pow_p(inv_unit_p(up, 2, Fraction(1)), 4, 2, Fraction(1))
        rhs_p = mul_p(pz0, pb, 2, Fraction(1))
        carry_phi = mul_p({e - 1: c for e, c in rhs_p.items()}, up_inv4, 2, Fraction(0))
        poles_phi = sorted(as_reduce_neg_p(carry_phi, 2).keys())
        print(f"  [{label}]:")
        print(f"    b = {sorted(b.keys())[:6]}... ({len(b)} terms)")
        print(f"    W_2 carry poles in R1Quot 2 = {poles_R1}  -->  in phi(b) = {poles_phi}!")
        if label.startswith("W_2 splits"):
            assert poles_R1 == [] and poles_phi == []
        else:
            assert poles_R1 == [1] and poles_phi == []
    print("  [SECTION 2 BOOM!!] General ring-level W_2 DOES split in R1Quot 2 (when w0 has positive terms),")
    print("                     AND has stage-1 splitting elements (poles=[1] -> [] under phi)!")
    print("                     (Zero R1 vs RCrit discrepancy: BOTH rings realize W_2-split and W_2-nonsplit b's!)")


def section_3_tau2_and_E35_mechanism():
    print("\n=== [3] CHECKING WHY `tau2` DESCENT WORKS FOR `EnRel n` BUT BREAKS AT `E_{3,5}` ===")
    # Check tau2(U) vs U for E_{3,5} solution U on phi(b_inv) if found, or on phi(a_wit)!
    def tau2(a):
        out = defaultdict(int)
        for e, c in a.items():
            if c % 2 == 0 or e >= 1:
                continue
            if e == 0:
                out[Fraction(0)] ^= 1
                continue
            m = e.numerator
            den = e.denominator
            step = Fraction(1, den)
            j = 0
            while True:
                exp = e + j * step
                if exp >= 1:
                    break
                if (j & (m + j - 1)) == j:
                    out[exp] ^= 1
                j += 1
        return {e: c for e, c in out.items() if c}

    # Verify tau2 is an involution fixing asExtEmbed_2_fast!
    test_x = {Fraction(1, 8): 1, Fraction(3, 16): 1}
    assert tau2(tau2(test_x)) == test_x
    px = asExtEmbed_2_fast(test_x)
    assert tau2(px) == px

    # Now check `E_{3,5}` on `a = t^(1/2) + t^(13/16)` and `phi(a)`:
    a_wit = {Fraction(1, 2): 1, Fraction(13, 16): 1}
    ok, U0 = check_E35(a_wit)
    assert ok
    pU0 = asExtEmbed_2_fast(U0)
    assert tau2(pU0) == pU0
    # Check: adding d = t^(1/4) to U preserves U^8 = a*(1 + U^5) IDENTICALLY in R1Quot 2!
    U_shift = add_p(U0, {Fraction(1, 4): 1}, 2, Fraction(1))
    assert frob_pow_p(U_shift, 2, 3) == mul_p(a_wit, add_p({Fraction(0): 1}, pow_p(U_shift, 5, 2, Fraction(1)), 2, Fraction(1)), 2, Fraction(1))
    print("  [3 PASS] Confirmed: for E_{3,5}, U is ONLY unique mod t^(1/4) (not mod t^(1/2)!),")
    print("           because (U + t^(1/4))^8 = U^8 and a*(U + t^(1/4))^5 = a*U^5 (since v(a*U^4*t^(1/4)) = 1)!")
    print("           So tau2(U) + U only needs val >= 1/4, NOT >= 1/2 -> tau2 descent lemma DOES NOT APPLY to E_{3,5}!")


if __name__ == "__main__":
    section_1_E35_paradox()
    section_2_general_W2_with_positive_w0()
    section_3_tau2_and_E35_mechanism()
    print("\nALL EXP 06 CHECKS PASSED!")
