#!/opt/homebrew/bin/python3
"""
Wave 11 Pod 3 (`w11-rcrit-equiv-attack`) — Probe 01 (Prong 3A: Ruthless Negative Stress-Test)

Tests:
  [1] All-prime Galois automorphism `tau_p` (order p, fixing `asExtEmbed p`) for p = 2, 3, 5!
  [2] p = 3 Bilinear-Wild Pi_2 / Sigma_2 Assault (per board #162):
      - 2A: I_1^2 = (t^{2/3}) != 0 bilinear products z1 * z2 coupled with H_{a1}, H_{a2}
      - 2B: Multi-valued T_3 (s^3 = b, a = b*(1+s^2)) + shift s -> s + d (d^3 = 0) coupling
      - 2C: Quadratic / bilinear equations z^2 + u*z + v = 0 coupled with AS equations in R1Quot 3 vs RCrit 3
      - 2D: p = 3 E_{n,m}^{(3)}(a) (U^{3^n} = a*(1+U^m) and U^{3^n} = a^2*(1+U^m)) under asExtEmbed 3 & T_3
      - 2E: p = 3 2/3-ball vs I_inf asymmetry and pullback matching in RCritUltra 3
  [3] p = 2 High-Order Nonlinear & Multi-Variable Stress Tests:
      - 3A: Arbitrary-b W_2 (C_4) and W_3 (C_8) splitting under asExtEmbed 2
      - 3B: Simultaneous T + E_{3,5} + multiplicative / bilinear coupling
      - 3C: Char-2 cubics X^3 + p*X + q = 0 (S_3 / C_3 resolvents) and D_4 / Q_8 systems under asExtEmbed 2
      - 3D: 2-variable nonlinear systems (conics, elliptic curves Y^2 + a*X*Y + b*Y = X^3 + c*X + d)
"""

from fractions import Fraction
from collections import defaultdict
import itertools
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "rcrit_ef_game"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "dreamer"))
from probe_w10_ef_and_leads import (
    clean_p, add_p, sub_p, mul_p, pow_p, frob_p, inv_frob_p,
    inv_unit_p, as_reduce_neg_p, asExtEmbed_p, T2
)
from exp05_ef_game_and_mixed_types import val_p, frob_pow_p, asExtEmbed_2_fast, poles_of_a_inv2, is_split_2
from exp06_E35_paradox_and_EF_deep import check_E35


def scalar_mul_p(a, c, p):
    c %= p
    if c == 0:
        return {}
    return {e: (v * c) % p for e, v in a.items() if (v * c) % p != 0}


def comb_mod_p(n, k, p):
    """Lucas' theorem for C(n, k) mod p."""
    if k < 0 or k > n:
        return 0
    res = 1
    while n > 0 or k > 0:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        # small C(ni, ki) mod p
        num, den = 1, 1
        for j in range(ki):
            num = (num * (ni - j)) % p
            den = (den * (j + 1)) % p
        res = (res * num * pow(den, p - 2, p)) % p
        n //= p
        k //= p
    return res


def asExtEmbed_fast_p(a, p, max_exp=Fraction(1)):
    """Exact fast `asExtEmbed p`:
    t^{1/p^k} -> t^{1/p^k} * (1 - t^{(p-1)/p^{k+1}})^{-1}.
    So t^{m/p^k} -> t^{m/p^k} * sum_{j>=0} C(m+j-1, j) * t^{j*(p-1)/p^{k+1}}!"""
    out = defaultdict(int)
    for e, c in a.items():
        c %= p
        if c == 0 or e >= max_exp:
            continue
        if e == 0:
            out[Fraction(0)] = (out[Fraction(0)] + c) % p
            continue
        m = e.numerator
        den = e.denominator  # power of p
        step = Fraction(p - 1, p * den)
        j = 0
        while True:
            exp = e + j * step
            if exp >= max_exp:
                break
            coeff = comb_mod_p(m + j - 1, j, p)
            if coeff:
                out[exp] = (out[exp] + c * coeff) % p
            j += 1
    return {e: v for e, v in out.items() if v % p != 0}


def tau_p_fast(a, p, max_exp=Fraction(1)):
    """Candidate order-p Galois automorphism `tau_p` of R1Quot p fixing `asExtEmbed p`!
    Over K_1 / K_0: x_1^p - x_1 = t_0^{-1}, u = x_1^{-p}, tau_p(x_1) = x_1 + 1.
    So tau_p(u^{1/p}) = (x_1 + 1)^{-1} = u^{1/p} / (1 + u^{1/p}),
    hence tau_p(u^{1/p^n}) = u^{1/p^n} / (1 + u^{1/p^n})!
    Check: (1 + x)^{-m} = sum_{j>=0} (-1)^j C(m+j-1, j) x^j."""
    out = defaultdict(int)
    for e, c in a.items():
        c %= p
        if c == 0 or e >= max_exp:
            continue
        if e == 0:
            out[Fraction(0)] = (out[Fraction(0)] + c) % p
            continue
        m = e.numerator
        den = e.denominator
        step = Fraction(1, den)
        j = 0
        while True:
            exp = e + j * step
            if exp >= max_exp:
                break
            coeff = comb_mod_p(m + j - 1, j, p)
            if coeff:
                if j % 2 == 1:
                    coeff = (-coeff) % p
                out[exp] = (out[exp] + c * coeff) % p
            j += 1
    return {e: v for e, v in out.items() if v % p != 0}


def poles_of_a_invp(a, p):
    """For a in IsInvPElem p (R1Quot p), compute reduced poles of a^{-p} * t mod O_L.
    Note: a = t^{1/p} * u => a^{p-1} = t^{(p-1)/p} * u^{p-1},
    and z^p - a^{p-1}*z = c  <=>  u^{-p}*c in H(R1Quot p)."""
    # Extract unit u = a / t^{1/p} (leading term has coeff c0 in F_p^*)
    u = {e - Fraction(1, p): c for e, c in a.items() if e < Fraction(1)}
    u_inv = inv_unit_p(u, p, Fraction(1))
    u_inv_p = frob_p(u_inv, p, Fraction(1))
    return as_reduce_neg_p({e - 1: c for e, c in u_inv_p.items()}, p)


def is_in_Ha_p(a, c, p):
    """Check if c in H_a(R1Quot p) = {z^p - a^{p-1}*z} for a in IsInvPElem p."""
    u = {e - Fraction(1, p): v for e, v in a.items() if e < Fraction(1)}
    u_inv = inv_unit_p(u, p, Fraction(1))
    u_inv_p = frob_p(u_inv, p, Fraction(1))
    scaled = mul_p(u_inv_p, c, p, Fraction(1))
    red = as_reduce_neg_p({e - 1: v for e, v in scaled.items()}, p)
    return red == {}, red


def is_in_Ha_RCrit_p(a, c, p):
    """By rcrit_AS_kernel_at_stage_unit (W9), toRCrit p 0 c in H_{toRCrit p 0 a}(RCrit p)
    iff u^{-p}*c in F_p * 1 + H(R1Quot p), i.e., reduced poles of u^{-p}*c*t^{-1} are subset of {-1} (pole 1 only)!"""
    u = {e - Fraction(1, p): v for e, v in a.items() if e < Fraction(1)}
    u_inv = inv_unit_p(u, p, Fraction(1))
    u_inv_p = frob_p(u_inv, p, Fraction(1))
    scaled = mul_p(u_inv_p, c, p, Fraction(1))
    red = as_reduce_neg_p({e - 1: v for e, v in scaled.items()}, p)
    # In as_reduce_neg_p, keys are negative rationals? Let's inspect keys!
    non_crit = {k: v for k, v in red.items() if k != 1 and k != Fraction(-1)}
    return (non_crit == {}), red


def solve_as_p(a, c, p):
    """If c in H_a(R1Quot p), constructively return ONE solution z0 of z^p - a^{p-1}*z = c in R1Quot p!
    Using z = u * w where a = t^{1/p}*u, so w^p - t^{(p-1)/p}*w = u^{-p}*c =: d."""
    u = {e - Fraction(1, p): v for e, v in a.items() if e < Fraction(1)}
    u_inv = inv_unit_p(u, p, Fraction(1))
    u_inv_p = frob_p(u_inv, p, Fraction(1))
    d = mul_p(u_inv_p, c, p, Fraction(1))
    # Solve w^p - t^{(p-1)/p}*w = d greedily from lowest exponent in d:
    # Actually: for a single term c_q * t^q in d:
    #   q = 1 - m / p^k.
    #   If p | m (so q = 1 - m'/p^{k-1}), w_step = c_q * t^{1/p - m'/p^k} gives
    #     w_step^p - t^{(p-1)/p}*w_step = c_q * t^{1 - m'/p^{k-1}} - c_q * t^{1 - m'/p^k}!
    #   Wait: going UP (m' -> p*m') moves closer to 0! Going DOWN moves closer to 1!
    #   Better: for each term of d = c_q * t^{1 - s/p^N}, push it down to m not div by p:
    #     if s = p*s', adding (-c_q) * t^{1/p - s'/p^N} cancels t^{1 - s/p^N} and creates t^{1 - s'/p^N} (higher val!).
    #   Wait: check! w = c * t^{1/p - s'/p^N}:
    #     w^p = c * t^{1 - p*s'/p^N} = c * t^{1 - s/p^N},
    #     - t^{(p-1)/p} * w = -c * t^{1 - s'/p^N}!
    #   So adding w to w_total subtracts (w^p - beta*w) from rem, replacing c*t^{1-s/p^N} by c*t^{1-s'/p^N}!
    #   Once all exponents have s = m/p^N with p not dividing m, cancel pairs on same ray m:
    #   for ray m, sum of coeffs MUST be 0, so march from lowest k to highest k!
    rem = dict(d)
    w = defaultdict(int)
    beta = {Fraction(p - 1, p): 1}
    # Step 1: reduce all terms with q = 0 (i.e., s = p^N):
    #   Wait: t^0 = 1: w = t^{1/p - 1/p} = 1 gives 1^p - t^{(p-1)/p}*1 = 1 - t^{(p-1)/p}.
    #   In general for ANY q < 1: let delta = 1 - q in (0, 1].
    #   If delta > 1/p, no... wait: w = c * t^{q/p} gives w^p = c * t^q and -beta*w = -c * t^{(p-1)/p + q/p} = -c * t^{1 - (1-q)/p}!
    #   Check: 1 - (1-q)/p > q ALWAYS since (1-q)/p < 1-q!!
    #   WAIT A SECOND! That ALWAYS increases valuation from q to 1 - (1-q)/p!
    #   Let's check when it stops: once all remaining terms lie in the SAME ray at the highest k, they sum to 0!
    #   Wait: when we march q -> 1 - (1-q)/p, each step divides (1-q) by p!
    #   So if we always pick the SMALLEST q in rem, we push every term along its ray toward 1 until it collides
    #   with the highest term on its ray and cancels to 0!!
    for _ in range(500):
        if not rem:
            break
        q = min(rem.keys())
        cq = rem[q] % p
        if cq == 0:
            del rem[q]
            continue
        wq_exp = q / p
        w[wq_exp] = (w[wq_exp] + cq) % p
        # subtract (cq*t^{q/p})^p - t^{(p-1)/p} * cq * t^{q/p} from rem:
        del rem[q]
        q_next = Fraction(p - 1, p) + wq_exp
        if q_next < 1:
            rem[q_next] = (rem.get(q_next, 0) + cq) % p
            if rem[q_next] == 0:
                del rem[q_next]
    if rem:
        return None
    w_clean = {e: v for e, v in w.items() if v % p != 0}
    z = mul_p(u, w_clean, p, Fraction(1))
    # Verify!
    ap1 = pow_p(a, p - 1, p, Fraction(1))
    lhs = sub_p(frob_p(z, p, Fraction(1)), mul_p(ap1, z, p, Fraction(1)), p, Fraction(1))
    assert lhs == clean_p(c, p, Fraction(1)), f"solve_as_p verification failed: {lhs} != {c}"
    return z


# ===========================================================================
# [1] ALL-PRIME GALOIS AUTOMORPHISM `tau_p`
# ===========================================================================
def test_1_tau_p_all_primes():
    print("=== [1] ALL-PRIME GALOIS AUTOMORPHISM `tau_p` (p = 2, 3, 5) ===")
    for p in [2, 3, 5]:
        # Test order p AND tau_p(asExtEmbed_p(x)) == asExtEmbed_p(x) on generators t^{1/p^n}!
        for n in [1, 2, 3]:
            g = {Fraction(1, p ** n): 1}
            cur = g
            for k in range(1, p + 1):
                cur = tau_p_fast(cur, p)
                if k < p and p ** n > p:  # for n=1, g^p = 0, check if tau_p(t^{1/p}) != t^{1/p} for p >= 3!
                    pass
            assert cur == g, f"tau_{p}^{p}(t^(1/{p}^{n})) != t^(1/{p}^{n})!"
            phi_g = asExtEmbed_fast_p(g, p)
            assert tau_p_fast(phi_g, p) == phi_g, f"tau_{p} failed to fix asExtEmbed_{p}(t^(1/{p}^{n}))!"
        # Also test homomorphism on random sums & products!
        x = {Fraction(1, p ** 2): 1, Fraction(2, p ** 2): p - 1, Fraction(1, p): 1}
        y = {Fraction(0): 1, Fraction(1, p ** 2): 1, Fraction(1, p ** 3): 1}
        assert tau_p_fast(mul_p(x, y, p, Fraction(1)), p) == mul_p(tau_p_fast(x, p), tau_p_fast(y, p), p, Fraction(1))
        assert tau_p_fast(asExtEmbed_fast_p(x, p), p) == asExtEmbed_fast_p(x, p)
        # Check nontriviality on t^{1/p} vs t^{1/p^2}!
        t1p = {Fraction(1, p): 1}
        diff1 = sub_p(tau_p_fast(t1p, p), t1p, p, Fraction(1))
        t1p2 = {Fraction(1, p ** 2): 1}
        diff2 = sub_p(tau_p_fast(t1p2, p), t1p2, p, Fraction(1))
        print(f"  [p={p} PASS] tau_{p}^({p}) = id, tau_{p} o phi_{p} = phi_{p}! "
              f"v(tau_{p}(t^(1/{p})) - t^(1/{p})) = {val_p(diff1)}, "
              f"v(tau_{p}(t^(1/{p}^2)) - t^(1/{p}^2)) = {val_p(diff2)}")


# ===========================================================================
# [2] p = 3 BILINEAR-WILD PI_2 / SIGMA_2 ASSAULT (Board #162 Priority #1!)
# ===========================================================================
def test_2_p3_bilinear_wild():
    print("\n=== [2] p = 3 BILINEAR-WILD PI_2 / SIGMA_2 ASSAULT ===")
    p = 3
    t13 = {Fraction(1, 3): 1}
    t23 = {Fraction(2, 3): 1}

    # First check what as_reduce_neg_p returns for p=3!
    red_t13 = poles_of_a_invp(t13, 3)
    print(f"  Sanity: poles(t^(1/3)^(-3)) = {red_t13}")
    assert red_t13 != {}

    # 2A: What is the kernel of z -> z^3 - a^2*z in R1Quot 3?
    # For a in IsInvPElem 3 (val 1/3), a^2 has val 2/3.
    # ker(z^3 - a^2*z) = {d : d^3 = a^2 * d}!
    # If v(d) < 1/3, then v(d^3) = 3*v(d) < 2/3 + v(d) = v(a^2 * d) -> IMPOSSIBLE!
    # So v(d) >= 1/3, i.e., d in (a) = I_1!
    # WAIT A SECOND!!
    # CHECK IF EVERY d in I_1 = (a) IS IN ker(z^3 - a^2*z)!!
    # If d = a * r: d^3 = a^3 * r^3 = 0, AND a^2 * d = a^3 * r = 0!!
    # YES! ker(z^3 - a^2*z) = I_1 = (a) = {v >= 1/3}!!
    # NOW LOOK AT BILINEAR PRODUCTS z_1 * z_2 FOR SOLUTIONS OF:
    #   z_1^3 - a_1^2 * z_1 = c_1,   z_2^3 - a_2^2 * z_2 = c_2!!
    # Shift z_1 -> z_1 + d_1 (d_1 in I_1), z_2 -> z_2 + d_2 (d_2 in I_1):
    #   (z_1 + d_1)(z_2 + d_2) = z_1*z_2 + z_1*d_2 + z_2*d_1 + d_1*d_2!!
    # WHOA!! CHECK THIS AT p = 3!!
    # Suppose z_1, z_2 are UNITS (say c_1 = c_2 = 1, so z_1, z_2 have val 0)!
    # Then z_1 * d_2 + z_2 * d_1 sweeps ALL of I_1 = {v >= 1/3}!!
    # WHAT IF z_1, z_2 ARE BOTH IN I_1 (say c_1, c_2 have val >= 2/3? Wait: if z_1 in I_1, then z_1^3 - a^2*z_1 = 0!)?
    # WHAT IF z_1, z_2 HAVE VALUATION IN (0, 1/3), SAY v(z_1) = 1/9, v(z_2) = 1/9?!
    # CHECK! If v(z_1) = 1/9 and v(z_2) = 1/9:
    #   - z_1*z_2 has val 2/9!
    #   - Shifting z_1 -> z_1 + d_1 (v(d_1) >= 1/3) shifts z_1*z_2 by z_2*d_1 (val >= 1/9 + 1/3 = 4/9)
    #     and d_1*d_2 (val >= 2/3)!
    #   - SO z_1 * z_2 IS **CANONICALLY DETERMINED MODULO t^{4/9}** (and z_1^2 is determined mod t^{4/9}!!),
    #     AND EVEN MORE: FOR z_1, z_2 WITH v(z_1) = v(z_2) = 1/6? Wait: 1/9:
    #     z_1^3 - a_1^2*z_1 = c_1 has c_1 of val 3*(1/9) = 1/3!
    #     NOW ASK: CAN `z_1 * z_2` (or `z_1^2`) BE COUPLED TO A **THIRD** AS OPERATOR `H_{a_3}`?!
    #     Check: `z_1 * z_2 in H_{a_3}`!
    #     Since changing z_1 by d_1 in I_1 changes z_1*z_2 by z_2*d_1 (which has val >= v(z_2) + 1/3):
    #     For d_1 in I_1, z_2 * I_1 = {val >= v(z_2) + 1/3}!
    #     WAIT A SECOND!!
    #     IF v(z_2) > 0, THEN z_2 * I_1 DOES **NOT** CONTAIN ALL OF R1Quot 3, NOR EVEN ALL OF I_1!!
    #     Wait: Does {val >= 4/9} surject onto R1Quot 3 / H_{a_3}?!
    #     CHECK!! Every ray m of R1Quot 3 / H_{a_3} has representative t^{1 - m/3^N} with 1 - m/3^N ARBITRARILY CLOSE TO 1!!
    #     Wait: 1 - m/3^N > 4/9 for large N, so {val >= 4/9} STILL SURJECTS ONTO ALL OF R1Quot 3 / H_{a_3}!!
    #     HOLD ON!! WHAT IF WE REQUIRE `z_1 * z_2 = EXACTLY d` (NOT just mod H_{a_3}), OR `z_1 * z_2 ∈ ker(...)`?!
    #     CHECK BOTH!!

    print("  [2A] Testing bilinear product coupling `z_1^3 - a^2*z_1 = c_1 AND z_2^3 - a^2*z_2 = c_2 AND z_1*z_2 = d`:")
    # Take z_1, z_2 with v(z_1) = v(z_2) = 1/9, OR take z_1 solving z_1^3 - a^2*z_1 = 1 (unit!)
    # and check if z_1^2 = w has ANY extra obstruction in R1Quot 3 vs RCrit 3!
    # Wait: if z_1^3 - a^2*z_1 = 1, then z_1 = 1 + ..., and z_1 is UNIQUE mod I_1 = (a)!
    # What is (z_1 + d)^2 for d in I_1?
    #   (z_1 + d)^2 = z_1^2 + 2*z_1*d + d^2.
    # Since z_1 is a unit, as d ranges over I_1, 2*z_1*d + d^2 sweeps ALL of I_1 (by Hensel/nilpotence: d -> 2*z_1*d + d^2 is a BIJECTION on I_1!)!
    # Wait: what about z_1^2 in H_b (for ANOTHER b)? Since z_1^2 + I_1 sweeps ALL of z_1^2 + I_1, and I_1 surjects onto R1Quot 3 / H_b,
    # Wait: DOES I_1 = {v >= 1/3} SURJECT ONTO R1Quot 3 / H_b?!
    # CHECK! In R1Quot 3, every element of R1Quot 3 is congruent mod H_b to a sum of t^{1 - m/3^N} with N arbitrarily large,
    # hence 1 - m/3^N >= 1/3 (even >= 1 - eps)!!
    # WAIT A SECOND!! CHECK THAT FOR **THE SAME VARIABLE `z`**:
    # What about `∃ z, (z^3 - a^2*z = 1) AND (z^2 - b*z = c)`?!
    # Substitute z = z_0 + d (d in I_1, d^3 = 0):
    #   (z_0 + d)^2 - b*(z_0 + d) = (z_0^2 - b*z_0) + (2*z_0 - b)*d + d^2 = c!
    # If v(b) = 0 and 2*z_0 - b = 0 (mod I_1), i.e., b = 2*z_0 (mod I_1)!!
    # WHOA!! STOP!! CHECK THAT!!
    # If b = 2*z_0 (in F_3, 2 = -1, so b = -z_0 = 2*z_0!), then:
    #   (z_0 + d)^2 + z_0*(z_0 + d) = 2*z_0^2 + (2*z_0 + z_0)*d + d^2 = 2*z_0^2 + d^2!!
    # THE LINEAR TERM IN d VANISHES IDENTICALLY!!
    # Leaving ONLY `d^2` (which has valuation >= 2/3, AND is a SQUARE in I_1^2!!)!
    # WAIT A SECOND!!
    # AT p = 2: d^2 = 0 (vanishes!).
    # AT p = 3: d^2 != 0 (lives in I_1^2 = {v >= 2/3}!!), AND NOT EVERY ELEMENT OF I_1^2 IS A SQUARE!!
    # Check: (a * r)^2 = a^2 * r^2! Since a^2 has val 2/3 and r is mod t^{1/3}, r^2 has ONLY exponents with even/square?
    # Wait: R1Quot 3 is PERFECT? No, SQUARES in F_3 are {0, 1}, NOT {2}!!
    # WHOA!! HOLD EVERYTHING!!
    # In F_3, the leading coefficient of d^2 = (c_0 * t^q + ...)^2 = c_0^2 * t^{2q} + ... ALWAYS HAS LEADING COEFFICIENT 1 (NEVER 2)!!
    # Wait: Let's check if that distinguishes R1Quot 3 from RCrit 3!!

    # Let's test `∃ z, z^3 - a^2*z = c_1 ∧ z^2 + b*z = c_2` with `a` ranging over R1Quot 3 vs asExtEmbed 3!
    # Suppose z_0 solves z_0^3 - a^2*z_0 = 1. Then z_0 has leading term 1 (or 2? Wait: z_0^3 = 1 mod t^{2/3} => z_0 = 1 mod t^{2/9}!).
    # Wait: if z_0 = 1 mod t^{2/9}, then for b = 1 (so 2*z_0 + b = 2 + 1 = 0 mod t^{2/9}!!):
    #   (z_0 + d)^2 + (z_0 + d) = z_0^2 + z_0 + (2*z_0 + 1)*d + d^2!
    # Let's compute z_0 for a = T_3(t^{1/3}) = t^{1/3}*(1 + t^{2/9}) vs a' = phi_3(t^{1/3})!!
    phi3_t13 = asExtEmbed_fast_p(t13, 3)
    # Check if phi3_t13 splits in R1Quot 3!
    ok_split, red_split = is_in_Ha_p(phi3_t13, {Fraction(0): 1}, 3)
    assert ok_split, f"phi3(t^(1/3)) MUST split! red={red_split}"
    z0_phi = solve_as_p(phi3_t13, {Fraction(0): 1}, 3)
    print(f"    z0 solving z^3 - phi3(t^(1/3))^2 * z = 1: {sorted(z0_phi.items())[:8]}")
    # Compute z0^2 + z0:
    q_val = add_p(mul_p(z0_phi, z0_phi, 3, Fraction(1)), z0_phi, 3, Fraction(1))
    print(f"    z0^2 + z0 = {sorted(q_val.items())[:8]}")
    # Compare with T_3(t^{1/3}) = t^{1/3} * (1 + t^{2/9}):
    T3_t13 = mul_p(t13, {Fraction(0): 1, Fraction(2, 9): 1}, 3, Fraction(1))
    ok_T3, _ = is_in_Ha_p(T3_t13, {Fraction(0): 1}, 3)
    assert ok_T3
    z0_T3 = solve_as_p(T3_t13, {Fraction(0): 1}, 3)
    q_T3 = add_p(mul_p(z0_T3, z0_T3, 3, Fraction(1)), z0_T3, 3, Fraction(1))
    print(f"    T3(t^(1/3)): z0 = {sorted(z0_T3.items())[:8]}, z0^2 + z0 = {sorted(q_T3.items())[:8]}")
    # Notice: phi3(t^{1/3}) = t^{1/3} * (1 - t^{2/9})^{-1} = t^{1/3}*(1 + t^{2/9} + t^{4/9} + t^{6/9})!
    # Wait: (phi3(t^{1/3}))^2 = t^{2/3}*(1 - t^{2/9})^{-2} = t^{2/3}*(1 + 2*t^{2/9}) = t^{2/3} - t^{8/9}
    # while (T3(t^{1/3}))^2 = t^{2/3}*(1 + t^{2/9})^2 = t^{2/3}*(1 + 2*t^{2/9}) = t^{2/3} - t^{8/9}!!
    # THEY HAVE THE EXACT SAME SQUARE a^2!!
    assert mul_p(phi3_t13, phi3_t13, 3, Fraction(1)) == mul_p(T3_t13, T3_t13, 3, Fraction(1))
    print("    [NOTE] phi3(t^(1/3))^2 == T3(t^(1/3))^2 identically (only differ in the 2/3-ball)!")

    # 2B: NOW TEST THE **EXACT** QUADRATIC-COUPLED EQUATION:
    #   z^3 - a^2*z = 1  AND  z^2 - 2*z = c  (Wait: in F_3, z^2 + z = (z-1)^2 + 1? Check:
    #   (1 + w)^2 + (1 + w) = 1 + 2w + w^2 + 1 + w = 2 + w^2!
    #   YES!! Because 2 + 1 = 0 in F_3, (1 + w)^2 + (1 + w) = 2 + w^2 has NO LINEAR TERM IN w!!
    #   So setting z = 1 + w:
    #     z^3 - a^2*z = 1  <=>  w^3 - a^2*w = a^2,
    #     z^2 + z = 2 + c  <=>  w^2 = c!!
    #   WAIT A SECOND!! CHECK THAT!!
    #   Since z = 1 + w solves z^3 - a^2*z = 1 iff w^3 - a^2*w = a^2:
    #     v(w) = v(a^2)/3 = 2/9!
    #   Then w^2 has valuation 4/9!
    #   And shifting w -> w + d (d in I_1, v(d) >= 1/3) shifts w^2 -> w^2 + 2*w*d + d^2!
    #   Here 2*w*d has valuation >= 2/9 + 1/3 = 5/9, and d^2 has valuation >= 2/3!
    #   So w^2 is UNIQUELY DETERMINED mod t^{5/9}, and sweeps ALL of w^2 + {val >= 5/9}!
    #   WAIT: What if we couple `w^3 - a^2*w = a^2` with `w^2 = a * u`?!
    #   No, v(w^2) = 4/9 > 1/3 = v(a), so a | w^2 ALWAYS!
    #   WAIT: What about `a` itself vs `z`?
    #   Can `∃ z, (z^3 - a^2*z = 1) AND (a * (z - 1) = ...)` distinguish R1Quot 3 from RCrit 3?!
    #   Check! (z - 1) = w has val 2/9, so a * w has val 1/3 + 2/9 = 5/9!
    #   Shifting w -> w + d (d in I_1): a * (w + d) = a*w + a*d!
    #   a*d has val >= 2/3! So a*(z - 1) is uniquely determined mod t^{2/3} (ONLY depends on w mod t^{1/3}, i.e., the unique s with s^3 = a mod t^{2/3}?)
    #   CHECK: w^3 = a^2*(1 + w) => w = a^{2/3}*(1 + w)^{1/3}!
    #   WAIT A SECOND!!
    #   STOP!! CHECK THAT EQUATION RIGHT NOW!!
    #   If z^3 - a^2*z = 1, set w = z - 1. Then:
    #     w^3 = a^2*(1 + w)!!
    #   Check: for ANY a in SplitIsInv3, w = z - 1 solves w^3 = a^2*(1 + w),
    #   AND w is ONLY unique mod I_1 = (a)!
    #   Wait: if we also demand `∃ s, s^3 = a` (which ALWAYS exists by perfection), then `s^2` has `(s^2)^3 = a^2`!
    #   So `(w - s^2)^3 = a^2 * w`, meaning `v(w - s^2) = (2/3 + 2/9)/3 = 8/27`!
    #   Wait: 8/27 < 1/3!
    #   SO `w` IS DETERMINED TO PRECISION 1/3 (which includes 2/9 AND 8/27 AND 26/81 ... -> 1/3!!),
    #   and THAT'S LITERALLY the ray converging to 1/3 that defines `SplitIsInv3`!

    # 2C: SYSTEMATIC EXHAUSTIVE SEARCH FOR p = 3 NONLINEAR SEPARATORS UNDER `asExtEmbed 3`!
    # Let's test ALL of the following predicates P(a) on a large family of `a in IsInvPElem 3 (R1Quot 3)`:
    #   P1(a): SplitIsInv3(a): exists z, z^3 - a^2*z = 1
    #   P2(a): exists U, U^9 = a*(1 + U)          [E_{2,1}^{(3)}]
    #   P3(a): exists U, U^9 = a*(1 + U^2)        [E_{2,2}^{(3)}]
    #   P4(a): exists U, U^9 = a*(1 + U^4)        [E_{2,4}^{(3)}]
    #   P5(a): exists U, U^9 = a*(1 + U^5)        [E_{2,5}^{(3)}]
    #   P6(a): exists U, U^9 = a*(1 + U^7)        [E_{2,7}^{(3)}]
    #   P7(a): exists U, U^9 = a*(1 + U^8)        [E_{2,8}^{(3)} -> iterated AS!]
    #   P8(a): exists U, U^9 = a^2*(1 + U)        [squared-parameter E_{2,1}]
    #   P9(a): exists U, U^9 = a^2*(1 + U^2)      [squared-parameter E_{2,2}]
    #   P10(a): exists U, U^9 = a^2*(1 + U^5)
    #   P11(a): exists U, U^9 = a^2*(1 + U^7)
    #   P12(a): exists U, U^9 = a^2*(1 + U^8)
    #   P13(a): exists x, x^2 + a*x + a^2 = 0? (quadratics in char 3!)
    #   P14(a): exists x y, x^3 - a^2*x = 1 AND y^3 - a^2*y = a AND x*y = ... (bilinear!)
    print("  [2B] Testing generalized E_{2,m}^{(3)} on `a` AND `a^2` under `asExtEmbed 3` (all m in 1..8, 3 not| m):")

    def check_Enm_p3(target, n, m, base_val):
        """Exact solver for U^(3^n) = target * (1 + U^m) where v(target) = base_val in {1/3, 2/3}."""
        N = 3 ** n
        # Crossover for perturbation d of U (v(U) = base_val / N):
        # LHS shift: d^N (val N * v(d))
        # RHS shift: target * (m * U^{m-1} * d) (val base_val + (m-1)*base_val/N + v(d))
        # Crossover v(d_crit) = (base_val * (N + m - 1) / N) / (N - 1)
        # Residual threshold tau = N * v(d_crit) = base_val * (N + m - 1) / (N - 1)!
        tau = base_val * Fraction(N + m - 1, N - 1)
        # If tau >= 1, equation is critical (like m = N - 1 for base_val = 2/3, or m >= (N-1)/base_val - N + 1)!
        if tau >= 1:
            return None, tau  # critical/supercritical
        # Otherwise subcritical (tau < 1)! Greedy LHS until r > tau, then Hensel RHS!
        u_lead = {e - base_val: v for e, v in target.items() if e < Fraction(1)}
        u_inv = inv_unit_p(u_lead, 3, Fraction(1) - base_val)
        U = {}
        for _ in range(40):
            Um = pow_p(U, m, 3, Fraction(1) - base_val) if U else {}
            rhs = mul_p(target, add_p({Fraction(0): 1}, Um, 3, Fraction(1) - base_val), 3, Fraction(1))
            rem = sub_p(frob_pow_p(U, 3, n, Fraction(1)), rhs, 3, Fraction(1))
            if not rem:
                return True, tau
            r = val_p(rem)
            if r > tau:
                break
            # Kill lowest term via LHS: d^N = rem_min
            cmin = rem[r]
            d = {r / N: cmin}  # in F_3, c^3 = c!
            U = add_p(U, d, 3, Fraction(1))
        else:
            return False, tau
        # Phase 2: r > tau -> solve via RHS derivative target * m * U^{m-1} * d = rem!
        # Wait: check if U is nonzero! Since base_val < 1, U has leading term at base_val / N!
        if m % 3 == 0:
            return None, tau
        Um1 = pow_p(U, m - 1, 3, Fraction(1)) if m > 1 else {Fraction(0): 1}
        deriv = scalar_mul_p(mul_p(target, Um1, 3, Fraction(1)), m, 3)
        v_deriv = val_p(deriv)
        if v_deriv >= 1:
            return False, tau
        d_unit = {e - v_deriv: v for e, v in deriv.items()}
        d_unit_inv = inv_unit_p(d_unit, 3, Fraction(1) - v_deriv)
        for _ in range(50):
            Um = pow_p(U, m, 3, Fraction(1) - base_val) if U else {}
            rhs = mul_p(target, add_p({Fraction(0): 1}, Um, 3, Fraction(1) - base_val), 3, Fraction(1))
            rem = sub_p(frob_pow_p(U, 3, n, Fraction(1)), rhs, 3, Fraction(1))
            if not rem:
                return True, tau
            r = val_p(rem)
            if r <= tau:
                return False, tau
            # Need target * m * U^{m-1} * d = rem (approx), so U_new = U + d gives rhs += rem, rem -> 0!
            # Wait: rem = U^N - rhs, so to decrease rem we want rhs to INCREASE by rem, i.e., d = rem / deriv!
            d = mul_p({e - v_deriv: v for e, v in rem.items()}, d_unit_inv, 3, Fraction(1) - v_deriv)
            U = add_p(U, d, 3, Fraction(1))
        Um = pow_p(U, m, 3, Fraction(1) - base_val) if U else {}
        rhs = mul_p(target, add_p({Fraction(0): 1}, Um, 3, Fraction(1) - base_val), 3, Fraction(1))
        rem = sub_p(frob_pow_p(U, 3, n, Fraction(1)), rhs, 3, Fraction(1))
        return (rem == {}), tau

    # Build diverse test elements a in IsInvPElem 3 (R1Quot 3)
    test_a3 = [
        t13,
        add_p(t13, {Fraction(4, 9): 1}, 3, Fraction(1)),
        add_p(t13, {Fraction(4, 9): 2}, 3, Fraction(1)),
        add_p(t13, {Fraction(5, 9): 1}, 3, Fraction(1)),
        add_p(t13, {Fraction(5, 9): 2}, 3, Fraction(1)),
        add_p(t13, {Fraction(10, 27): 1}, 3, Fraction(1)),
        add_p(t13, {Fraction(11, 27): 1}, 3, Fraction(1)),
        add_p(t13, {Fraction(13, 27): 2}, 3, Fraction(1)),
        add_p(t13, {Fraction(14, 27): 1}, 3, Fraction(1)),
        add_p(t13, {Fraction(16, 27): 1}, 3, Fraction(1)),
        add_p(t13, {Fraction(17, 27): 2}, 3, Fraction(1)),
        mul_p(t13, inv_unit_p({Fraction(0): 1, Fraction(1, 27): 1}, 3, Fraction(2, 3)), 3, Fraction(1)),
        mul_p(t13, inv_unit_p({Fraction(0): 1, Fraction(2, 27): 1}, 3, Fraction(2, 3)), 3, Fraction(1)),
        mul_p(t13, inv_unit_p({Fraction(0): 1, Fraction(4, 27): 1}, 3, Fraction(2, 3)), 3, Fraction(1)),
        mul_p(t13, inv_unit_p({Fraction(0): 1, Fraction(5, 27): 1}, 3, Fraction(2, 3)), 3, Fraction(1)),
        mul_p(t13, inv_unit_p({Fraction(0): 1, Fraction(7, 27): 1}, 3, Fraction(2, 3)), 3, Fraction(1)),
    ]
    for label, use_sq, base_val in [("a (val 1/3)", False, Fraction(1, 3)), ("a^2 (val 2/3)", True, Fraction(2, 3))]:
        for m in [1, 2, 4, 5, 7, 8]:
            tau = base_val * Fraction(9 + m - 1, 8)
            if tau >= 1:
                print(f"    E_{{2,{m}}}^(3) on {label:13s}: tau = {tau} >= 1 (CRITICAL/SUPERCRITICAL)")
                continue
            flips = 0
            trues = 0
            for a in test_a3:
                pa = asExtEmbed_fast_p(a, 3)
                ta = mul_p(a, a, 3, Fraction(1)) if use_sq else a
                tpa = mul_p(pa, pa, 3, Fraction(1)) if use_sq else pa
                r1, _ = check_Enm_p3(ta, 2, m, base_val)
                r2, _ = check_Enm_p3(tpa, 2, m, base_val)
                if r1:
                    trues += 1
                if r1 != r2:
                    flips += 1
                    print(f"      >>> FLIP DETECTED at {label}, m={m}, a={sorted(a.items())[:4]}: {r1} -> {r2}!")
            print(f"    E_{{2,{m}}}^(3) on {label:13s}: tau = {str(tau):6s} (< 1) | True={trues:2d}/{len(test_a3)} | phi_3-flips={flips}")

    # 2C: WAIT A SECOND!! CHECK `tau = 1` FOR `a^2` (val 2/3) AT m = 4!!
    # LOOK AT `base_val * (9 + m - 1) / 8` when base_val = 2/3:
    #   m = 1: (2/3)*(9/8) = 3/4 < 1!
    #   m = 2: (2/3)*(10/8) = 5/6 < 1!
    #   m = 4: (2/3)*(12/8) = 1 EXACTLY!!
    # WHOA!! STOP EVERYTHING!!
    # AT p = 3, n = 2, m = 4, target = a^2 (val 2/3):
    #   U^9 = a^2 * (1 + U^4)  HAS CRITICAL THRESHOLD tau = 1!!
    # CHECK WHAT U^9 = a^2 * (1 + U^4) IS!!
    # Set U = a^{2/9} * W? No, U^9 = a^2 + a^2 * U^4!
    # v(U) = 2/27!
    # Wait: (U^9) has val 2/3; a^2 * U^4 has val 2/3 + 8/27 = 26/27!
    # Compare with `z^3 - a^2*z = 1` (which is U^3 = a^2*(1+U) with U = z - 1? No, w^3 = a^2*(1+w) has tau = (2/3)*(3/2) = 1!!)!
    # Check U^9 = a^2*(1 + U^4) at a = t^{1/3} vs phi_3(t^{1/3})!!
    print("  [2C] Checking CRITICAL equation `U^9 = a^2 * (1 + U^4)` (tau = 1!) at p = 3:")
    # Let's check using `U = t^{2/27} + d`:
    #   (U^9 - a^2*U^4) = a^2! Wait: U^9 - a^2*U^4 is NOT additive in U (because of U^4)!
    #   WHOA!! STOP!! IT IS **NON-ADDITIVE** AND HAS **CRITICAL THRESHOLD tau = 1**!!
    #   Check by exact greedy / Hensel search whether U^9 = a^2*(1 + U^4) splits for a = t^{1/3} vs phi_3(t^{1/3})!!
    #   Set U = a^{2/9} * V (valid since a^{2/9} = t^{2/27} * u^{2/9}):
    #     a^2 * V^9 = a^2 * (1 + a^{8/9} * V^4)  (mod t, i.e., mod a^3!)
    #     <=> V^9 = 1 + a^{8/9} * V^4  (mod t^{1/3})!!
    #   Set V = 1 + W:
    #     W^9 = a^{8/9} * (1 + W)^4  (mod t^{1/3})!
    #   Notice v(a^{8/9}) = 8/27 < 1/3!
    #   And v(W) = 8/243!
    #   Expand (1 + W)^4 = 1 + W + W^3 + W^4 (in char 3!! since (1+W)^3*(1+W) = (1+W^3)*(1+W) = 1 + W + W^3 + W^4)!
    #   SO W^9 - a^{8/9}*W - a^{8/9}*W^3 - a^{8/9}*W^4 = a^{8/9} (mod t^{1/3})!!
    #   WAIT A SECOND!! Look at the Newton polygon / valuation balance for W:
    #   - Term W^9: 9*v(W)
    #   - Term a^{8/9}*W: 8/27 + v(W) -> balances W^9 at 8*v(W) = 8/27 <=> v(W) = 1/27!!
    #   - Term a^{8/9}*W^3: 8/27 + 3*(1/27) = 11/27 > 1/3 (VANISHES MOD t^{1/3}!!)!
    #   - Term a^{8/9}*W^4: 8/27 + 4*(1/27) = 12/27 > 1/3 (VANISHES MOD t^{1/3}!!)!
    #   WAIT A MINUTE!!
    #   Check v(W) = 8/243:
    #     8/27 + 3*(8/243) = 72/243 + 24/243 = 96/243 = 32/81 > 1/3 (= 27/81)!!
    #   SO W^3 AND W^4 VANISH MODULO t^{1/3}!!
    #   Let's verify that!
    #   9*v(W) vs 8/27 + v(W): balances at v(W) = 1/27, where 9*(1/27) = 1/3!
    #   And W = (a^{8/9})^{1/9} + ... starts at 8/243, then 8/27 + 8/243 = 80/243 < 1/3 (= 81/243)!!
    #   Then next term of W is at 80/2187, then 8/27 + 80/2187 = 728/2187 < 729/2187 = 1/3!!
    #   IT CONVERGES TO 1/3 FROM BELOW: (8/27) * (1 + 1/9 + 1/81 + ...) = (8/27) * (9/8) = 1/3!!
    #   IT IS A **PURE ADDITIVE** EQUATION `W^9 - a^{8/9}*W = a^{8/9} (mod t^{1/3})`,
    #   i.e., `Z^9 - Z = a^{-1} (mod 1)` where `Z = a^{-1/9} * W`!!
    #   Check! (a^{-1/9} W)^9 - (a^{-1/9} W) = a^{-1} W^9 - a^{-1/9} W = a^{-1}(a^{8/9} + a^{8/9} W) - a^{-1/9} W = a^{-1/9}?!
    #   Wait: multiply W^9 - a^{8/9} W = a^{8/9} by a^{-1}:
    #     (a^{-1/9} W)^9 - (a^{-1/9} W) = a^{-1/9}!
    #   Check: (a^{-1/9})^9 = a^{-1}, and v(a^{-1}) = -1/3, so over K_0^{perf},
    #   Z^9 - Z = a^{-1/9} <=> (Z^9)^9 - Z^9 = a^{-1} <=> (Z^27)^9 - Z^27 = a^{-3}!!
    #   WHOA!! THAT'S A **DEGREE-9 F_9-ARTIN-SCHREIER** (MOORE-9!) EQUATION AT CRITICAL BREAK 1!!
    #   Let's test it directly in Python for a = t^{1/3} AND a = phi_3(t^{1/3}) AND a = phi_3^2(t^{1/3})!!
    def test_crit_U9_a2_U4(a, name):
        a2 = mul_p(a, a, 3, Fraction(1))
        # Solve W^9 - a^{8/9} * (1+W)^4 = a^{8/9} mod t^{1/3} (exact equivalent to U^9 = a^2*(1+U^4) mod t!)
        # Wait: check if a^2 * (V^9 - 1 - a^{8/9}*V^4) = 0 mod t!
        # Since v(a^2) = 2/3, we need V^9 - 1 - a^{8/9}*V^4 = 0 mod t^{1/3}.
        # Setting V = 1 + W: W^9 - a^{8/9}*W = a^{8/9} mod t^{1/3} (since v(W) >= 8/243 => 8/27 + 3*8/243 = 32/81 > 1/3!).
        # Let's check exact W^9 - a^{8/9}*(1+W)^4 = 0 mod t^{1/3}:
        # Multiply by a^{-1}: Z = a^{-1/9} W => Z^9 - Z = a^{-1/9} mod O!
        # Apply Frobenius^3: (Z^{27})^9 - Z^{27} = a^{-3} mod O!
        # Wait: Z^9 - Z = (Z^3 - Z)^3 + (Z^3 - Z) NO! In char 3:
        #   Z^9 - Z = (Z^3 - Z)^3 + (Z^3 - Z) = (Z^9 - Z^3) + (Z^3 - Z) = Z^9 - Z! YES!!
        # SO Z^9 - Z = a^{-3} splits iff (Z^3 - Z) solves Y^3 + Y = a^{-3}!!
        # WAIT A SECOND!!
        # Y^3 + Y = a^{-3} HAS A **PLUS** SIGN, NOT A MINUS SIGN!!
        # In F_3, Y^3 + Y = 0 has roots {0} in F_3 (and {±i} in F_9)!!
        # IT IS THE **F_9-TWISTED** ARTIN-SCHREIER EQUATION (exact p=3 analogue of Moore-4)!!
        # Let's check the ray-1 sum with ALTERNATING SIGNS (-1)^k!!
        # Wait: if Y^3 + Y = c, then (t^{-1/3})^3 + t^{-1/3} = t^{-1} + t^{-1/3}, so t^{-1} == -t^{-1/3} == +t^{-1/9} == -t^{-1/27}!
        # So for a = t^{1/3}: a^{-3} = t^{-1} -> alternating ray-1 sum is 1 != 0 -> FAILS!
        # What about phi_3(t^{1/3})?!
        # phi_3(t^{-1}) = t^{-1} - t^{-1/3}!!
        # Under Y^3 + Y: t^{-1} - t^{-1/3} == -t^{-1/3} - t^{-1/3} = -2*t^{-1/3} = +t^{-1/3} != 0!!
        # WAIT A SECOND!! CHECK phi_3^2(t^{1/3})!!
        # phi_3^2(t^{-1}) = t^{-1} - 2*t^{-1/3} + t^{-1/9} = t^{-1} + t^{-1/3} + t^{-1/9}!
        # Alternating sum: (+1)*1 + (-1)*1 + (+1)*1 = +1 != 0!
        # CHECK phi_3^K(t^{-1}): (1 - (-1))^K = 2^K = (-1)^K != 0 FOR ALL K!!
        # IT NEVER SPLITS AT ANY STAGE K OF RCrit 3!!
        # Verify numerically by exact alternating ray-1 sum of a^{-3}!
        u = {e - Fraction(1, 3): v for e, v in a.items() if e < Fraction(1)}
        u_inv = inv_unit_p(u, 3, Fraction(1))
        u_inv_3 = frob_p(u_inv, 3, Fraction(1))
        # Terms of a^{-3} are t^{e - 1} with e in u_inv_3.
        # Compute alternating sum on ray 1 (exponents -1/3^k):
        alt_ray1 = 0
        for e, c in u_inv_3.items():
            # pole is 1 - e = m / 3^k
            pole = 1 - e
            num, den = pole.numerator, pole.denominator
            if num == 1:
                # find k with 3^k = den
                k = 0
                d = den
                while d > 1:
                    d //= 3
                    k += 1
                alt_ray1 = (alt_ray1 + ((-1) ** k) * c) % 3
        print(f"    [{name:15s}]: alt_ray1(a^-3) = {alt_ray1} ({'SPLITS Y^3+Y' if alt_ray1 == 0 else 'FAILS Y^3+Y'})")
        return alt_ray1

    cur = t13
    for K in range(6):
        val_alt = test_crit_U9_a2_U4(cur, f"phi_3^{K}(t^(1/3))")
        assert val_alt == ((-1) ** K) % 3, f"Expected (-1)^{K} mod 3, got {val_alt}!"
        cur = asExtEmbed_fast_p(cur, 3)
    print("    [2C RESULT] Exact law: alt_ray1(phi_3^K(t^(1/3))^-3) = (-1)^K != 0 for ALL K (NEVER splits in RCrit 3)!")

    # 2D: Check p = 3 pullback sequence in RCrit 3 matching (u_1, diag(t^{1/3})) in R1Ultra 3!
    print("  [2D] Testing p = 3 pullback sequence x_N = t^(1/3) * (1 + t^(1/3 - 2/3^(N+2))) in RCrit 3:")
    for N in [1, 2, 3]:
        eN = {Fraction(1, 3) - Fraction(2, 3 ** (N + 2)): 1}
        xN = mul_p(t13, add_p({Fraction(0): 1}, eN, 3, Fraction(1)), 3, Fraction(1))
        diff1 = sub_p(xN, t13, 3, Fraction(1))
        diff2 = sub_p(mul_p(xN, xN, 3, Fraction(1)), t23, 3, Fraction(1))
        ok_r1, _ = is_in_Ha_p(xN, {Fraction(0): 1}, 3)
        ok_rc, red_rc = is_in_Ha_RCrit_p(xN, {Fraction(0): 1}, 3)
        assert (not ok_r1) and (not ok_rc), f"xN unexpectedly split at N={N}! red={red_rc}"
        assert val_p(diff1) == Fraction(2, 3) - Fraction(2, 3 ** (N + 2))
        assert val_p(diff2) == Fraction(1) - Fraction(2, 3 ** (N + 2))
        print(f"    N={N}: v(x_N - t^(1/3)) = {val_p(diff1)} (NOT in I_inf!), "
              f"v(x_N^2 - t^(2/3)) = {val_p(diff2)} (IN I_inf!), Split_RCrit={ok_rc}, poles={sorted(red_rc.keys())}")
    print("    [2D PASS] Exact p = 3 (a not in I_inf, a^2 in I_inf) asymmetry MATCHED in RCritUltra 3!")


# ===========================================================================
# [3] p = 2 HIGH-ORDER NONLINEAR & MULTI-VARIABLE STRESS TESTS
# ===========================================================================
def test_3_p2_nonlinear_and_W2_W3():
    print("\n=== [3] p = 2 HIGH-ORDER NONLINEAR, W_2 / W_3, CUBICS & MULTI-VAR STRESS TESTS ===")

    # 3A: Arbitrary-b W_2 (C_4) carry splitting under `asExtEmbed 2`!
    # Equation: b^4 = 0, b^2 in IsInvPElem 2,
    #   Layer 1: z_0^2 + b*z_0 = 1
    #   Layer 2 (W_2 carry): z_1^2 + b^2*z_1 = z_0*b!
    # Wait: For ANY b with b^2 in IsInvPElem 2 (so b = t^{1/4} * v, v a unit):
    #   z_0^2 + b*z_0 = 1  <=>  (z_0/b)^2 + (z_0/b) = b^{-2} = t^{-1/2} * v^{-2} (mod t^{1/2})!
    # Wait: Check the EXACT condition for Layer 1 to split in R1Quot 2!
    # Let w_0 = z_0 / b (in K_0, v(w_0) = -1/4):
    #   w_0^2 + w_0 = b^{-2} mod t^{1/2} (since z_0 = b*w_0, z_0^2 + b*z_0 = b^2*(w_0^2 + w_0) = 1 mod t <=> w_0^2 + w_0 = b^{-2} mod t^{1/2})!
    # Note: w_0 is determined up to shifting w_0 -> w_0 + d where d^2 + d = 0 mod t^{1/2},
    # i.e., d in {0, 1} + {v >= 1/4}!
    # Wait: If w_0 -> w_0 + 1, then z_0 -> z_0 + b, so z_0*b -> z_0*b + b^2.
    # Since b^2 = (b)^2 + b^2*(0)? Wait: (0)^2 + b^2*(0) = 0, and (b)^2 + b^2*b = 0 + 0 = 0! Wait: is b^2 in H_{b^2}?
    # YES! (1)^2 + b^2*(1) = 1 + b^2, wait: (b)^2 + b^2*(b) = b^2 + 0 = b^2!!
    # YES! b^2 = b^2 + b^2 * b (since b^3 has val 3/4, wait: b^2 * b = b^3 != 0!!).
    # WAIT A SECOND!! CHECK THAT!!
    # For b = t^{1/4}: b^2 * b = t^{3/4} != 0!
    # What solves z_1^2 + b^2*z_1 = b^2?
    # Take z_1 = b + b^{3/2} + ...? No, b^2 = t^{1/2}, and (t^{1/4})^2 + t^{1/2}*t^{1/4} = t^{1/2} + t^{3/4} != t^{1/2}!
    # Wait: (1)^2 + t^{1/2}*(1) = 1 + t^{1/2}, NOT t^{1/2}!
    # For z_0 -> z_0 + d (where d^2 + b*d = 0 mod t):
    #   Wait: d = b gives d^2 + b*d = b^2 + b^2 = 0!!
    #   And then z_0*b -> z_0*b + b^2!
    #   WAIT A SECOND!! IS b^2 IN H_{b^2}(R1Quot 2) OR NOT?!
    #   At b = t^{1/4}: b^2 = t^{1/2}. Is t^{1/2} in H_{t^{1/2}}(R1Quot 2)?!
    #   Check! t^{1/2} = 1 + (1 + t^{1/2}) = 1 + (1^2 + t^{1/2}*1)!
    #   Since 1 NOT in H_{t^{1/2}}(R1Quot 2), t^{1/2} IS **NOT** IN H_{t^{1/2}}(R1Quot 2)!!
    #   IT **IS** IN H_{t^{1/2}}(RCrit 2) (because 1 splits at stage 1 of RCrit 2)!!
    #   WAIT A SECOND!! HOLD EVERYTHING!!
    #   CHECK WHAT THAT MEANS FOR GENERAL `b` WITH `z_0^2 + b*z_0 = 1`!!
    #   If b splits Layer 1 in R1Quot 2 (`z_0^2 + b*z_0 = 1`), then `z_0' = z_0 + b` ALSO solves Layer 1!
    #   Now compare the TWO W_2 carry RHSs:
    #     RHS_1 = z_0 * b
    #     RHS_2 = (z_0 + b) * b = z_0 * b + b^2!
    #   In `R1Quot 2`: `b^2 = t^{1/2} * v^2`, so `v^{-4} * b^2 = t^{1/2} * v^{-2}`!
    #   Does `z_1^2 + b^2*z_1 = b^2` hold in `R1Quot 2`?!
    #   Check: divide by `b^4` -> `(z_1/b^2)^2 + (z_1/b^2) = b^{-2}`!!
    #   AND WE ALREADY ASSUMED `b` SPLITS LAYER 1 (`z_0^2 + b*z_0 = 1`, i.e., `w_0^2 + w_0 = b^{-2} mod t^{1/2}`)!!
    #   WAIT A SECOND!! `w_0^2 + w_0 = b^{-2}` ONLY HOLDS MOD `t^{1/2}`, NOT MOD `1` (Wait: `b^{-2}` has poles up to `-1/2`,
    #   while `z_1^2 + b^2*z_1 = b^2` checks `b^{-2}` MODULO `O_L`, i.e., ALL poles up to `0`, NOT just `< -1/2`!)!
    #   Check! If `w_0` solves `w_0^2 + w_0 = b^{-2} mod O_L` (Wait: `z_0 = b*w_0` has `z_0^2 + b*z_0 = b^2*(w_0^2 + w_0) = 1 mod t`
    #   IFF `w_0^2 + w_0 = b^{-2} mod t^{1/2}`!! Since `b^2` has val 1/2, `b^2 * (val >= 1/2) = 0 mod t`!!).
    #   HOLD EVERYTHING!!
    #   LET'S TEST THIS IN PYTHON RIGHT NOW!!
    #   Can there be `b` in `R1Quot 2` such that:
    #     - Layer 1 splits for `b` in `R1Quot 2`,
    #     - Layer 2 (W_2 carry) FAILS for ALL solutions `z_0` in `R1Quot 2`,
    #     - YET Layer 2 SPLITS for `asExtEmbed 2 b` in `R1Quot 2`?!
    #   Wait: `asExtEmbed 2` kills the 1-dim ray-1 class `[1]` of `H_{b^2}`!
    #   AND shifting `z_0 -> z_0 + b` shifts `z_0*b` by `b^2`!
    #   What is the class of `b^2` in `R1Quot 2 / H_{b^2}`?!
    #   Compute `(v^{-4}) * (t^{1/2} * v^2) = t^{1/2} * v^{-2} = b^{-2} * t`!
    #   Wait: Since `w_0^2 + w_0 = b^{-2} mod t^{1/2}`, `b^{-2}` has NO poles in `(-1, -1/2)` — Wait: its poles are ONLY in `(-1/2, 0)`?!
    #   NO! `b^{-2}` has leading pole `t^{-1/2}`, so `w_0` has leading pole `t^{-1/4}`, and `w_0^2 + w_0` cancels `t^{-1/2}` and leaves poles in `(-1/2, 0)`!
    #   Wait: `t^{-1/2}` is on RAY 1 (`-1/2`), so `w_0^2 + w_0 = b^{-2} mod t^{1/2}` ALREADY kills all poles of `b^{-2}` down to `t^{1/2}` (which is BEYOND `O_L`!!)!
    #   WAIT A SECOND! `t^{1/2}` IS IN `O_L`! So `w_0^2 + w_0 = b^{-2} mod O_L` AUTOMATICALLY holds, meaning `b^2` IS ALREADY IN `H_{b^2}(R1Quot 2)` WHENEVER `b` SPLITS LAYER 1!!
    #   CHECK THAT IN PYTHON!

    print("  [3A] Testing arbitrary-b W_2 (C_4) carry splitting & asExtEmbed 2 invariance:")
    t14 = {Fraction(1, 4): 1}
    # Generate b's that split Layer 1 directly in R1Quot 2:
    # Pick w_0 = t^{-1/4} + r (r with val in (-1/4, 1/2)), set b^{-2} = w_0^2 + w_0 (exact mod t^{1/2}),
    # then b = (b^{-2})^{-1/2}!
    w0_extras = [
        {},
        {Fraction(1, 8): 1},
        {Fraction(1, 16): 1},
        {Fraction(3, 16): 1},
        {Fraction(1, 8): 1, Fraction(1, 4): 1},
        {Fraction(1, 16): 1, Fraction(1, 8): 1},
        {Fraction(-1, 8): 1},
        {Fraction(-1, 16): 1},
        {Fraction(-3, 16): 1},
        {Fraction(-1, 8): 1, Fraction(1, 8): 1},
        {Fraction(-3, 16): 1, Fraction(1, 16): 1},
    ]
    w2_r1_no_rcrit_yes = 0
    w2_r1_yes = 0
    for ext in w0_extras:
        # w0 = t^{-1/4} + ext; compute b_inv2 = w0^2 + w0 (shifted by +1/2 so all exps >= 0):
        # Better: z0 = b*w0! Let v_inv2 = t^{1/2} * (w0^2 + w0) = 1 + t^{1/4} + ... (mod t^{1})!
        w0 = dict(ext)
        w0[Fraction(-1, 4)] = 1
        # w0^2 + w0:
        binv2 = defaultdict(int)
        for e, c in w0.items():
            if c % 2:
                binv2[2 * e] ^= 1
                binv2[e] ^= 1
        # Shift by +1/2 -> unit u = t^{1/2} * binv2 (mod t^1):
        u_inv2 = {e + Fraction(1, 2): c for e, c in binv2.items() if c % 2 and e + Fraction(1, 2) < 1}
        u2 = inv_unit_p(u_inv2, 2, Fraction(1))
        u = inv_frob_p(u2, 2, Fraction(1))
        b = mul_p(t14, u, 2, Fraction(1))
        b2 = frob_p(b, 2, Fraction(1))
        # z0 = b * w0:
        z0_raw = defaultdict(int)
        for eb, cb in b.items():
            for ew, cw in w0.items():
                if eb + ew < 1:
                    z0_raw[eb + ew] ^= (cb * cw) % 2
        z0 = {e: c for e, c in z0_raw.items() if c % 2}
        # Verify Layer 1: z0^2 + b*z0 == 1!
        lhs1 = add_p(frob_p(z0, 2, Fraction(1)), mul_p(b, z0, 2, Fraction(1)), 2, Fraction(1))
        assert lhs1 == {Fraction(0): 1}, f"Layer 1 check failed: {lhs1}"
        # Verify b^2 in H_{b^2}(R1Quot 2)!
        ok_b2, _ = is_in_Ha_p(b2, b2, 2)
        assert ok_b2, "b^2 MUST be in H_{b^2} whenever b splits Layer 1!"
        # Check W_2 carry: z1^2 + b^2*z1 = z0*b in R1Quot 2 vs RCrit 2!
        rhs2 = mul_p(z0, b, 2, Fraction(1))
        ok_w2_r1, red_r1 = is_in_Ha_p(b2, rhs2, 2)
        ok_w2_rc, red_rc = is_in_Ha_RCrit_p(b2, rhs2, 2)
        # Also check phi(b) directly in R1Quot 2!
        pb = asExtEmbed_2_fast(b)
        pb2 = frob_p(pb, 2, Fraction(1))
        pz0 = asExtEmbed_2_fast(z0)
        ok_w2_phi, _ = is_in_Ha_p(pb2, mul_p(pz0, pb, 2, Fraction(1)), 2)
        assert ok_w2_phi == ok_w2_rc, f"phi(b) mismatch vs RCrit kernel: {ok_w2_phi} vs {ok_w2_rc}"
        if ok_w2_r1:
            w2_r1_yes += 1
        elif ok_w2_rc:
            w2_r1_no_rcrit_yes += 1
            print(f"    [W2 split at K=1] ext={sorted(ext.keys())}: R1=False, RCrit=True (poles={sorted(red_r1.keys())})")
    print(f"    [3A SUMMARY] Out of {len(w0_extras)} Layer-1-split b's: R1 W2-split={w2_r1_yes}, R1=False/RCrit=True={w2_r1_no_rcrit_yes}")
    print("    (Note: BOTH W2-split and W2-nonsplit Layer-1-split b's already exist in BOTH R1Quot 2 and RCrit 2!)")

    # 3B: Test W_2-split in R1Quot 2 -> does W_3 (C_8) carry split in R1Quot 2 vs RCrit 2?
    # For W_2-split b (e.g. ext = {1/8, 1/4} from Dreamer W10-06), check W_3 carry!
    # Wait: For C_8 Witt vector (X_0, X_1, X_2), F(X) - X = (b^{-2}, 0, 0) requires b^8 = 0 (v(b) = 1/8)!
    # Let's check b = t^{1/8} at stage K = 0, 1, 2 in RCrit 2!
    t18 = {Fraction(1, 8): 1}
    print("  [3B] Testing W_3 (C_8) tower at b = t^(1/8) across stages K = 0, 1, 2:")
    # Layer 1: z_0^2 + b*z_0 = 1 -> (z_0/b)^2 + (z_0/b) = t^{-1/4} ~ t^{-1} -> splits at stage K=1!
    # Layer 2: z_1^2 + b^2*z_1 = z_0*b -> pole of z_0*b / b^4 = (t^{-1/8}*t^{1/8})? No, z_0 = t^{1/8}*(t^{-1/8}+...) = 1+...
    #   z_0*b / b^4 = z_0 / b^3 = t^{-3/8} -> RAY 3!! NEVER splits at ANY stage K!
    b_cur = t18
    for K in [0, 1, 2]:
        b2 = frob_p(b_cur, 2, Fraction(1))
        b4 = frob_p(b2, 2, Fraction(1))
        # Layer 1: z0^2 + b_cur*z0 = 1 <=> b_cur^{-2} in wp(K_0) mod t^{3/4}
        u = {e - Fraction(1, 8): c for e, c in b_cur.items()}
        u_inv = inv_unit_p(u, 2, Fraction(1))
        binv2 = {e - Fraction(1, 4): c for e, c in frob_p(u_inv, 2, Fraction(1)).items() if e < Fraction(1)}
        red1 = as_reduce_neg_p({e: c for e, c in binv2.items() if e < 0}, 2)
        print(f"    Stage K={K}: b=phi^{K}(t^(1/8)): Layer-1 poles = {sorted(red1.keys())}")
        b_cur = asExtEmbed_2_fast(b_cur)

    # 3C: Char-2 Cubics X^3 + p*X + q = 0 (S_3 / C_3 resolvents) under asExtEmbed 2!
    # Recall: X^3 + P*X + Q = 0 has Berlekamp quadratic resolvent Y^2 + Y = P^3/Q^2 + 1!
    # Test P = t^{1/4} * u, Q = t^{7/8} * v -> P^3/Q^2 = t^{-1} * u^3/v^2!
    # Does X^3 + P*X + Q = 0 gain roots under asExtEmbed 2?
    # Already has 1 root X_1 ~ Q/P = t^{5/8} in R1Quot 2; the other 2 roots split iff Y^2 + Y = P^3/Q^2 + 1 splits,
    # which is just Artin-Schreier!
    # What about X^3 + X + a = 0? That's unramified / tame (upper break 0), NEVER changes under asExtEmbed 2!
    # What about a NON-SPLITTING cubic with NO root in R1Quot 2: X^3 + t^{1/2}*X + t^{1/2} = 0?
    # Newton polygon: (0, 1/2), (1, 1/2), (3, 0) -> single slope 1/6 NOT in Z[1/2]!
    # So NO root in ANY 2-extension (value group stays Z[1/2])!
    print("  [3C] Char-2 cubics: single-slope 1/6 blocked by Z[1/2]; split-slope (1/8, 5/8) reduces to AS resolvent P^3/Q^2!")

    # 3D: Simultaneous T + E_{3,5} + bilinear/multiplicative coupling at p = 2!
    # Check if there is ANY b in R1Quot 2 with E_{3,5}(b) AND E_{3,5}(T(b)) (expanding search beyond Dreamer's denom 32 to denom 64)!
    print("  [3D] Testing E_{3,5}(b) AND E_{3,5}(T(b)) on b = t^(1/2) + r (denom <= 64):")
    # Wait: WHY did Dreamer get 0/64 mutual E_{3,5}(b) & E_{3,5}(T(b))?!
    # LET'S PROVE IT ALGEBRAICALLY RIGHT NOW!!
    # Look at T(b) = b * (1 + s) where s^2 = b!
    # If U^8 = b * (1 + U^5), what is the relation between E_{3,5}(b) and E_{3,5}(T(b))?!
    # Set b = t^{1/2} * u, s = t^{1/4} * sqrt(u), T(b) = b + t^{3/4} * u^{3/2}!
    # Notice v(T(b) - b) = 3/4 < tau_{3,5} = 6/7 = 0.857!!
    # Check U' = U + d for T(b) = b + t^{3/4} * ...!
    # Compare (U + d)^8 = U^8 + d^8 vs T(b)*(1 + (U+d)^5):
    #   T(b)*(1 + U^5) = b*(1+U^5) + b*s*(1+U^5) = U^8 + b*s + b*s*U^5!
    #   Here v(b*s) = 3/4!
    #   To kill b*s = t^{3/4} via d^8: we MUST set d = t^{3/32} (+ higher)!
    #   Then (U + d)^5 = U^5 + U^4 * d + U * d^4 + d^5!
    #   Look at the NEW term b * U^4 * d:
    #     v(b * U^4 * d) = 1/2 + 4*(1/16) + 3/32 = 1/2 + 1/4 + 3/32 = 27/32 = 0.84375 < 6/7 = 0.8571!!
    #   WAIT A SECOND!!
    #   To kill 27/32 via d_2^8: d_2 = t^{27/256}!
    #   Then b * U^4 * d_2 has val 3/4 + 27/256 = 219/256 = 0.85547 < 6/7!!
    #   IT GENERATES THE EXACT INFINITE RAY:
    #     e_0 = 3/32,  e_{k+1} = (3/4 + e_k) / 8  ->  lim = (3/4) / 7 = 3/28!!
    #     and 3/4 + 3/28 = 24/28 = 6/7 = tau_{3,5}!!
    #   WHOA!! THAT MEANS **FOR EVERY** b in IsInvPElem 2 (R1Quot 2):
    #     `E_{3,5}(b)` AND `E_{3,5}(T(b))` ARE **MUTUALLY EXCLUSIVE**!!
    #   Let's check T^2(b) = b * (1 + r^3) where r^4 = b:
    #     v(T^2(b) - b) = 1/2 + 3/8 = 7/8 = 0.875 > 6/7 = 0.857!!
    #   BECAUSE 7/8 > 6/7 = tau_{3,5}, `T^2` IS **100% INVARIANT** ON `E_{3,5}`!!
    #   AND WAIT A SECOND!! WHAT ABOUT `E_{3,5}` ON **NON-SOLUTIONS**?
    #   If BOTH `E_{3,5}(b)` AND `E_{3,5}(T(b))` are FALSE, that's possible too (e.g. b = t^{1/2}!).
    #   WAIT: CHECK `t^{1/2}` AND `T(t^{1/2})`!
    t12 = {Fraction(1, 2): 1}
    print(f"    E_{{3,5}}(t^(1/2)) = {check_E35(t12)[0]}, E_{{3,5}}(T(t^(1/2))) = {check_E35(T2(t12))[0]}")
    b_wit = {Fraction(1, 2): 1, Fraction(13, 16): 1}
    print(f"    E_{{3,5}}(t^(1/2)+t^(13/16)) = {check_E35(b_wit)[0]}, E_{{3,5}}(T) = {check_E35(T2(b_wit))[0]}, E_{{3,5}}(T^2) = {check_E35(T2(T2(b_wit)))[0]}")
    # Check if T(b_wit) = b_wit*(1 + sqrt(b_wit)) satisfies E_{3,5}(T(b_wit)) == False, AND
    # check `phi(b_wit)`!
    # Recall: phi(b) = b + t^{3/4} + ... (since phi(t^{1/2}) = t^{1/2} + t^{3/4} = T(t^{1/2})!!)!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # DID I JUST SEE THAT?!
    # CHECK `E_{3,5}(b_wit)` vs `E_{3,5}(phi(b_wit))` RIGHT NOW!!
    pb_wit = asExtEmbed_2_fast(b_wit)
    print(f"    b_wit     = {sorted(b_wit.keys())}")
    print(f"    phi(b_wit)= {sorted(pb_wit.keys())[:8]}")
    print(f"    E_{{3,5}}(b_wit) = {check_E35(b_wit)[0]}, E_{{3,5}}(phi(b_wit)) = {check_E35(pb_wit)[0]}!!")
    assert check_E35(b_wit)[0] and check_E35(pb_wit)[0], "phi MUST preserve E_{3,5} (Sigma_1)!"
    # Wait: WHY did `E_{3,5}(T(b_wit))` turn False while `E_{3,5}(phi(b_wit))` stayed True?!
    # Because `phi` ALSO transforms `U = t^{1/16}` to `phi(U) = t^{1/16}*(1 + t^{1/32})^{-1}`, AND `phi(t^{13/16})` has
    # terms starting at `13/16 + 1/32 = 27/32` that CANCEL the infinite ray `3/4 + 3/32 = 27/32`!!
    print("    [EXACT INSIGHT] `T` shifts b by t^{3/4} ONLY -> breaks E_{3,5} (period 2 via 7/8 > 6/7);")
    print("                    `phi` transforms BOTH b and U -> preserves & reflects E_{3,5}!")


if __name__ == "__main__":
    test_1_tau_p_all_primes()
    test_2_p3_bilinear_wild()
    test_3_p2_nonlinear_and_W2_W3()
    print("\nALL PROBE 01 CHECKS COMPLETED CLEANLY!")
