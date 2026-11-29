#!/opt/homebrew/bin/python3
"""
Wave 10 Dreamer Exp 07: Testing the `U = phi(t^{1/16}) + t^{3/32}` Construction on E_{3,5}
(and ALL E_{n,m} with 2^n - m < 2^{n-1}) — Does `asExtEmbed 2` Break Reflection of E_{3,5}?!
AND Full Systematic Audit of `tau2`-Fixed Images mod t^{6/7} & Sigma_2 Escape Tests!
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
from exp06_E35_paradox_and_EF_deep import check_E35


def tau2_fast(a):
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


def invert_phi_mod(target, cutoff, max_steps=15):
    """Attempt to find b in R1Quot 2 with phi(b) === target (mod t^{cutoff})."""
    b = {}
    for _ in range(max_steps):
        diff = add_p(asExtEmbed_2_fast(b, cutoff), target, 2, cutoff)
        if not diff:
            return True, b
        q = min(diff.keys())
        if q.denominator > 256:
            return False, b
        b[q] = 1
    diff = add_p(asExtEmbed_2_fast(b, cutoff), target, 2, cutoff)
    return (not diff), b


def test_1_U_tau2_mod_eighth():
    print("=== [1] TESTING U = phi(t^{1/16}) + t^{3/32} ON E_{3,5}!! ===")
    phi_t16 = asExtEmbed_2_fast({Fraction(1, 16): 1})
    for label, d_extra in [
        ("t^{3/32}", {Fraction(3, 32): 1}),
        ("t^{5/64}", {Fraction(5, 64): 1}),
        ("t^{7/64}", {Fraction(7, 64): 1}),
        ("t^{3/32}+t^{7/64}", {Fraction(3, 32): 1, Fraction(7, 64): 1}),
        ("t^{1/8}", {Fraction(1, 8): 1}),
    ]:
        U = add_p(phi_t16, d_extra, 2, Fraction(1))
        # Check tau2(U) + U valuation:
        v_tau_U = val_p(add_p(U, tau2_fast(U), 2, Fraction(1)))
        # Compute a* = U^8 / (1 + U^5) mod t^1:
        U8 = frob_pow_p(U, 2, 3, Fraction(1))
        U5 = mul_p(frob_pow_p(U, 2, 2, Fraction(1, 2)), U, 2, Fraction(1, 2))
        a_star = mul_p(U8, inv_unit_p(add_p({Fraction(0): 1}, U5, 2, Fraction(1, 2)), 2, Fraction(1, 2)), 2, Fraction(1))
        assert check_E35(a_star)[0], "a_star MUST satisfy E_{3,5}!"
        v_tau_a = val_p(add_p(a_star, tau2_fast(a_star), 2, Fraction(1)))
        # Can we invert phi on a_star MODULO t^{6/7} (actually mod t^{7/8})?!
        ok_inv, b_star = invert_phi_mod(a_star, Fraction(6, 7))
        if ok_inv:
            # Verify phi(b_star) actually satisfies E_{3,5} (since phi(b_star) === a_star mod t^{6/7},
            # and E_{3,5} ONLY depends on terms <= 6/7!!):
            pb_star = asExtEmbed_2_fast(b_star)
            e_pb = check_E35(pb_star)[0]
            e_b = check_E35(b_star)[0]
            print(f"  [{label:16s}]: v(tau2(U)+U)={v_tau_U}, v(tau2(a*)+a*)={v_tau_a}")
            print(f"      b_star ({len(b_star)} terms) = {sorted(b_star.keys())[:8]}")
            print(f"      E_{{3,5}}(b_star) = {e_b}  |  E_{{3,5}}(phi(b_star)) = {e_pb}  |  poles(b_star^-2) = {poles_of_a_inv2(b_star)}")
            if (not e_b) and e_pb:
                print("      >>>>>> 💥💥💥 BOMBSHELL!! E_{3,5} REFLECTION BROKEN BY `asExtEmbed 2`!! 💥💥💥 <<<<<<")
                # Also verify phi^2(b_star), T(b_star), etc.!
                print(f"      T(b_star) E_{{3,5}} = {check_E35(T2(b_star))[0]}")
        else:
            print(f"  [{label:16s}]: v(tau2(U)+U)={v_tau_U}, v(tau2(a*)+a*)={v_tau_a} -> NOT in im(phi) mod t^(6/7)!")


def test_2_exhaustive_phi_image_E35():
    print("\n=== [2] EXHAUSTIVE CHECK: ALL `b` WITH `phi(b)` MATCHING `U = t^{1/16} + r` (denom <= 64) ===")
    # Even simpler: try ALL U = t^{1/16} + subset of {5/64, 3/32, 7/64, 1/8, 9/64, 5/32} (64 U's),
    # compute a* = U^8 / (1 + U^5), check if a* in im(phi) mod t^{6/7}, and if so compare E_{3,5}(b*) vs E_{3,5}(phi(b*))!
    u_exps = [Fraction(5, 64), Fraction(3, 32), Fraction(7, 64), Fraction(1, 8), Fraction(9, 64), Fraction(5, 32)]
    hits = 0
    in_im = 0
    for mask in range(1 << len(u_exps)):
        U = {Fraction(1, 16): 1}
        for i, e in enumerate(u_exps):
            if (mask >> i) & 1:
                U[e] = 1
        U8 = frob_pow_p(U, 2, 3, Fraction(1))
        U5 = mul_p(frob_pow_p(U, 2, 2, Fraction(1, 2)), U, 2, Fraction(1, 2))
        a_star = mul_p(U8, inv_unit_p(add_p({Fraction(0): 1}, U5, 2, Fraction(1, 2)), 2, Fraction(1, 2)), 2, Fraction(1))
        ok_inv, b_star = invert_phi_mod(a_star, Fraction(6, 7))
        if ok_inv:
            in_im += 1
            pb_star = asExtEmbed_2_fast(b_star)
            e_pb = check_E35(pb_star)[0]
            e_b = check_E35(b_star)[0]
            if (not e_b) and e_pb:
                hits += 1
                if hits <= 5:
                    print(f"  [HIT #{hits}] U={sorted(U.keys())}")
                    print(f"    b_star={sorted(b_star.keys())}")
                    print(f"    E_{{3,5}}(b_star)={e_b}, E_{{3,5}}(phi(b_star))={e_pb}, poles(b_star^-2)={poles_of_a_inv2(b_star)}")
    print(f"  Summary over 64 U's (denom <= 64): in im(phi) mod t^(6/7) = {in_im}, REFLECTION BREAKS = {hits}!!")


def test_3_check_E23_and_higher_Enm():
    print("\n=== [3] SYSTEMATIC MAP OF ALL `E_{n, m}(a) := exists U, U^(2^n) = a*(1 + U^m)` ===")
    # For n = 2: m = 1 (EnRel 2: tau=2/3 < 3/4), m = 3 (wp_4: tau=1 -> controlled by T^2 & splits under phi^2!).
    # For n = 3: m = 1 (tau=4/7), m = 3 (tau=5/7), m = 5 (tau=6/7), m = 7 (wp_8: tau=1 -> controlled by T^3!).
    # Wait: WHY did tau_{n, m} = (2^n + m - 1) / (2*(2^n - 1))?
    # Let's check EVERY (n, m) with n in {2, 3, 4}, m odd < 2^n:
    for n in [2, 3, 4]:
        N = 1 << n
        row = []
        for m in range(1, N, 2):
            tau = Fraction(N + m - 1, 2 * (N - 1))
            # Compare tau to 3/4, 7/8, 15/16 (the shifts of T, T^2, T^4!):
            row.append(f"m={m}:tau={tau}({float(tau):.4f})")
        print(f"  n={n} (2^n={N:2d}): " + ", ".join(row))


if __name__ == "__main__":
    test_1_U_tau2_mod_eighth()
    test_2_exhaustive_phi_image_E35()
    test_3_check_E23_and_higher_Enm()
    print("\nALL EXP 07 CHECKS DONE!")
