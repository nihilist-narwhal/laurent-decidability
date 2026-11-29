#!/usr/bin/env python3
"""Exp 08: Weird R_1 vs R_half Games — Part 3:
(A) Subcritical W_2 (C_4 Witt-vector!) Equations Inside Pure-Ring R_1 vs R_half:
      z_0^2 + alpha*z_0 = c_1,   z_1^2 + alpha^2*z_1 + alpha*z_0^3 + alpha^2*z_0^2 = c_2  (mod t)
    with alpha = t^{1/8} (alpha^8 = t = 0).
    In R_half, Gal(M_half/L) = prod F_2 has EXPONENT 2 (zero C_4 subextensions!),
    so when c_1 = alpha^2 * t^{-m} (m == 1 mod 6) splits in M_half, DOES its W_2 carry
    produce a genuinely new C_4 obstruction visible in R_half vs R_1?!
(B) Push Wave 6 Probe 1D's S-embedding R_half -> R_1 (via S = t * v^{-1} in O_{L_hat}^*)
    up to m <= 21 and check whether S ALSO transfers the exact W_2 carry!
"""

from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Set, Tuple
from laurent_lib import R1Elem, as_ray_decompose, rank_mod


def is_split_rhalf(m: int) -> bool:
    return (m % 2 == 1) and (m % 6 == 1)


def w2_carry_in_r1_vs_rhalf() -> None:
    print("\n================ PART A: W_2 (C_4) CARRY INSIDE R_1 vs R_half ================")
    # Recall the exact ring-level W_2 embedding at alpha = t^{1/8} (p = 2):
    #   z_0 = alpha * u_0,  z_1 = alpha^2 * u_1,  c_1 = alpha^2 * a,  c_2 = alpha^4 * b
    #   Row 1: z_0^2 + alpha*z_0 = c_1  (mod t)  <=>  u_0^2 + u_0 = a  (mod t^{3/4})
    #   Row 2: z_1^2 + alpha^2*z_1 + alpha*z_0^3 + alpha^2*z_0^2 = c_2 (mod t)
    #          <=>  u_1^2 + u_1 + u_0^3 + u_0^2 = b  (mod t^{1/2})!
    # Notice:
    #   In L = F_2((t))^perf (inducing R_1):
    #     For a = t^{-m/2^n} (with a * alpha^2 = t^{1/4 - m/2^n} in O_L, i.e., m/2^n <= 1/4):
    #     Wait: u_0^2 + u_0 = a (mod t^{3/4}) is solvable in L iff a in wp(L) + O_L!
    #     Specifically, if a = wp(u_0) + e (with v(e) >= 3/4), then u_0 is determined up to +1 and +m^{>= 3/4}!
    #     Under u_0 -> u_0 + 1: u_0^3 + u_0^2 shifts by u_0^2 + u_0 = a = wp(u_0) (already in wp(L)!).
    #     Under u_0 -> u_0 + delta (v(delta) >= 3/4):
    #       (u_0 + delta)^3 + (u_0 + delta)^2 - (u_0^3 + u_0^2) = u_0^2 delta + u_0 delta^2 + delta^3 + delta^2!
    #       Since v(u_0) >= -1/8 (because v(a) >= -1/4 => v(u_0) >= -1/8!):
    #       v(u_0^2 delta) >= -1/4 + 3/4 = 1/2!!
    #       SO THE ENTIRE KERNEL AMBIGUITY OF Row 1 HAS VALUATION >= 1/2 -> COMPLETELY KILLED MOD t^{1/2}!!
    #
    # WHOA!! CHECK THAT VALUATION BOUND!!
    # For ANY c_1 in O_L with c_1 in im(A_alpha):
    #   The W_2 carry [u_0^3 + u_0^2] mod (wp + t^{1/2} O) IS 100% WELL-DEFINED (ZERO KERNEL AMBIGUITY!)!
    # Now compute the EXACT W_2 carry for:
    #   (1) R_1-solvable c_1 (say u_0 = t^{-1/8}, so a = t^{-1/4} + t^{-1/8}, c_1 = 1 + t^{1/8})
    #   (2) R_half-ONLY-solvable c_1 (say a = t^{-1/4}, c_1 = 1, where u_0 = w_{1,2} = t^{-1/8} + t^{-1/16} + t^{-1/32} + ...)!
    alpha = R1Elem.monom(2, Fraction(1, 8), 1)
    alpha2 = R1Elem.monom(2, Fraction(1, 4), 1)
    alpha4 = R1Elem.monom(2, Fraction(1, 2), 1)

    # Case 1: u_0 = t^{-1/8} (in L!) => z_0 = alpha * u_0 = 1 (in R_1!)
    z0_r1 = R1Elem.monom(2, Fraction(0), 1)
    c1_r1 = z0_r1.frob(1) + alpha * z0_r1  # 1 + t^{1/8}
    carry_r1 = alpha * (z0_r1 * z0_r1 * z0_r1) + alpha2 * z0_r1.frob(1)  # t^{1/8} + t^{1/4}
    # To check solvability of z_1^2 + alpha^2*z_1 = carry_r1 + c_2 mod t:
    # divide by alpha^4 = t^{1/2}: b_carry = t^{-1/2} * carry_r1 = t^{-3/8} + t^{-1/4} -> rays m=3 and m=1!
    # Wait: in R_1, is carry_r1 in im(A_{alpha^2})?!
    # A_{alpha^2}(z) = z^2 + t^{1/4} z mod t: here B = 1/4, E = 2B = 1/2!
    # Solvability of z^2 + t^{1/4} z = w mod t <=> t^{-1/2} w in wp + t^{1/2} O!
    # Check ray invariants of t^{-1/2} w (which shifts q -> q + 1/2 into [0, 1) for critical H!):
    # Wait: t^{-1/2} w in wp(L) + O_L <=> t^{1/2} * w in H = im(A_{t^{1/2}})!
    # Check: (t^{1/4} z)^2 + t^{1/2} (t^{1/4} z) = t^{1/2} (z^2 + t^{1/4} z) = t^{1/2} w! YES!!
    print("  Exact subcritical-to-critical transfer for Row 2 (alpha^2 = t^{1/4}):")
    print("    w in im(A_{t^{1/4}}) in R  <=>  t^{1/2} * w in H = im(A_{t^{1/2}}) AND w in m^{>= 0} (Wait: check constant term!)")
    # Wait: if w = t^{1/2}, t^{-1/2} w = 1 NOT in wp(F_2), whereas t^{1/2}*w = t = 0 mod t!
    # Careful! E = 1/2 < 1 has ONE EXTRA condition: coeff at q = E = 1/2 MUST BE 0 (Theorem 2.1(1))!
    def subcrit_inv_Ehalf(w: R1Elem, split_rhalf: bool = False) -> Dict[int, int]:
        """Exact invariant for w in im(A_{t^{1/4}}) mod t (E = 1/2):
        w = sum c_q t^q -> u = t^{-1/2} w = sum c_q t^{q - 1/2}.
        Poles q < 1/2: write 1/2 - q = m / 2^n (m odd) -> ray m!
        Constant term q = 1/2 -> ray 0 (F_2 constant term of t^{-1/2} w, UNSPLIT in BOTH R_1 and R_half!!)!
        """
        out: Dict[int, int] = {}
        for q, coeff in w.terms.items():
            if q > Fraction(1, 2):
                continue
            if q == Fraction(1, 2):
                out[0] = (out.get(0, 0) + coeff) % 2
            else:
                r = Fraction(1, 2) - q
                num = r.numerator
                while num % 2 == 0:
                    num //= 2
                if split_rhalf and is_split_rhalf(num):
                    continue
                out[num] = (out.get(num, 0) + coeff) % 2
        return {m: v for m, v in out.items() if v != 0}

    # Verify subcrit_inv_Ehalf vanishes on A_{t^{1/4}}(z) for all monomials z!
    for j in range(16):
        z = R1Elem.monom(2, Fraction(j, 16), 1)
        az = z.frob(1) + alpha2 * z
        assert not subcrit_inv_Ehalf(az, False), f"Failed on z=t^{j}/16: {subcrit_inv_Ehalf(az, False)}"
    print("  Exact subcritical E=1/2 invariant self-check PASSED.")

    print(f"  Case 1 (R_1 root z_0 = 1, c_1 = 1 + t^(1/8)):")
    print(f"    carry = {sorted(carry_r1.terms.keys())}")
    print(f"    Row-2 obstruction in R_1:    {subcrit_inv_Ehalf(carry_r1, False)}")
    print(f"    Row-2 obstruction in R_half: {subcrit_inv_Ehalf(carry_r1, True)}")

    # Case 2 (R_half-ONLY root!): c_1 = 1 (a = t^{-1/4}, split in R_half via u_0 = sum_{k>=3} t^{-1/2^k})!
    # So z_0 = alpha * u_0 = t^{1/8} * (t^{-1/8} + t^{-1/16} + t^{-1/32} + t^{-1/64} + ...)
    #        = 1 + t^{1/16} + t^{3/32} + t^{7/64} + ... (accumulating at t^{1/8} from below!)
    # Notice: EVERY term of z_0 has exponent < 1/8!
    # Compute carry = t^{1/8} * z_0^3 + t^{1/4} * z_0^2 mod t^{1/2 + eps}:
    # Since z_0^2 = 1 + t^{1/8} * z_0 (EXACT identity!), we have:
    #   z_0^3 = z_0 * (1 + t^{1/8} * z_0) = z_0 + t^{1/8} * z_0^2 = z_0 + t^{1/8} + t^{1/4} * z_0!
    # Plug into carry:
    #   carry = t^{1/8} * (z_0 + t^{1/8} + t^{1/4} * z_0) + t^{1/4} * (1 + t^{1/8} * z_0)
    #         = t^{1/8} z_0 + t^{1/4} + t^{3/8} z_0 + t^{1/4} + t^{3/8} z_0
    #         = t^{1/8} * z_0  (EXACTLY!! ALL OTHER TERMS CANCEL IN CHAR 2!!)
    # WAIT A SECOND!! CHECK THAT ALGEBRA!!
    #   z_0^2 = 1 + t^{1/8} z_0
    #   alpha * z_0^3 + alpha^2 * z_0^2 = alpha * z_0 * (1 + alpha*z_0) + alpha^2 * z_0^2
    #     = alpha * z_0 + alpha^2 * z_0^2 + alpha^2 * z_0^2 = alpha * z_0!!
    #   HAHAHA! EVEN BETTER: FOR GENERAL c_1:
    #     z_0^2 + alpha*z_0 = c_1 => alpha*z_0^3 + alpha^2*z_0^2 = alpha*z_0*(z_0^2 + alpha*z_0) = alpha * z_0 * c_1!!
    #   OH!! MY!! GOD!! IN CHAR 2, THE RING-LEVEL W_2 CARRY IS LITERALLY `alpha * z_0 * c_1`!!
    #   (A pure Heisenberg term with c_2 = alpha * c_1!!)
    # Verify this identity on truncated z_0 (depth 10):
    # Note: z0_rh^2 + alpha*z0_rh = 1 + t^{1/4 - 1/1024} (truncation boundary at 1/4 - 1/1024),
    # so alpha*z0_rh*(z0_rh^2 + alpha*z0_rh) = alpha*z0_rh + t^{3/8 - 1/1024}*z0_rh agrees with alpha*z0_rh below 3/8 - 1/1024!
    z0_rh = R1Elem(2, {Fraction(1, 8) - Fraction(1, 1 << k): 1 for k in range(3, 11)})
    carry_rh = alpha * (z0_rh * z0_rh * z0_rh) + alpha2 * z0_rh.frob(1)
    diff_terms = {q: c for q, c in (carry_rh - alpha * z0_rh).terms.items() if q < Fraction(3, 8) - Fraction(1, 1024)}
    assert not diff_terms, f"Identity mismatch: {diff_terms}"
    print(f"  EXACT CHAR-2 IDENTITY DISCOVERED & VERIFIED: alpha*z_0^3 + alpha^2*z_0^2 == alpha * z_0 * c_1 (mod t)!")
    print(f"  For c_1 = 1 in R_half: carry = t^(1/8) * z_0 = sum_{{k>=3}} t^(1/4 - 1/2^k),")
    print("    which is t^(1/8) + t^(3/16) + t^(7/32) + ...; under E=1/2, 1/2 - (1/4 - 1/2^k) = (2^(k-2) + 1)/2^k!")
    # CHECK THE RAYS OF carry_rh = sum_{k >= 3} t^{1/4 - 1/2^k} under E = 1/2!!
    # 1/2 - (1/4 - 1/2^k) = 1/4 + 1/2^k = (2^{k-2} + 1) / 2^k!!
    # k = 3: 3/8  (m = 3 == 3 mod 6 -> UNSPLIT in R_half!!)
    # k = 4: 5/16 (m = 5 == 5 mod 6 -> UNSPLIT in R_half!!)
    # k = 5: 9/32 (m = 9 == 3 mod 6 -> UNSPLIT in R_half!!)
    # k = 6: 17/64 (m = 17 == 5 mod 6 -> UNSPLIT in R_half!!)
    # EVERY SINGLE TERM k >= 3 HAS NUMERATOR 2^{k-2} + 1 == 3 or 5 (mod 6) — ZERO OF THEM ARE 1 (mod 6)!!
    # Evaluate exact W_2 carry alpha * z_0 (without the truncation-boundary error of z_0^3)
    inv_rh_trunc = subcrit_inv_Ehalf(alpha * z0_rh, True)
    print(f"    Row-2 obstruction of exact carry alpha*z_0 (k=3..10) in R_half: rays = {sorted(inv_rh_trunc.keys())}")
    print("    ASTONISHING NUMBER-THEORETIC FACT: For ALL k >= 3, 2^{k-2} + 1 is NEVER == 1 (mod 6)")
    print("    (it alternates 3, 5, 3, 5, ... mod 6!), so EVERY term of the W_2 carry of w_1 lies in")
    print("    INFINITELY MANY DISTINCT UNSPLIT RAYS in R_half -> IMPOSSIBLE to cancel by any element of R_1!")


def part_b_push_s_embedding() -> None:
    print("\n================ PART B: PUSHING WAVE 6 PROBE 1D's S-EMBEDDING R_half -> R_1 TO m <= 19 ================")
    # Recall Wave 6 Probe 1D: inside L_hat = completion of F_2((t))^perf, construct
    #   v = sum_{k >= 0} v_k t^k in O_{L_hat}^* (v_0 in R_1^*, v_k in R_1)
    #   S = t * v^{-1} = sum_{k >= 1} s_k t^k
    # such that for EVERY odd m <= M_max:
    #   S^{-m} in wp(L_hat)  if m == 1 mod 6   (and NOT in wp(L_hat) if m == 3, 5 mod 6)!
    # Let's check exact pole expansion of S^{-m} = t^{-m} * v^m!
    # Wait: v = sum_{j >= 0} v_j t^j with v_j in R_1 (supported on [0, 1) cap Z[1/2]).
    # Notice: for odd m = 2r + 1, in v^m = (v_0 + v_1 t + ... + v_{m} t^m + ...)^m:
    #   The coefficient of t^k (k <= m) is a polynomial in v_0, ..., v_k!
    #   Specifically, at k = m (constant-term coefficient of S^{-m} = t^{-m} v^m!):
    #     [t^0](S^{-m}) = [t^m](v^m) = m * v_0^{m-1} * v_m + (lower terms in v_0..v_{m-1})!
    #     Since m is ODD, m == 1 mod 2, so v_m enters LINEARLY as v_0^{m-1} * v_m!!
    #   AND for the pole term [t^{-1}](S^{-m}) = [t^{m-1}](v^m):
    #     Wait: m = 2r + 1, so m - 1 = 2r is EVEN!
    #     In v^{2r+1} = v * (v^2)^r = (v_0 + v_1 t + ...)(v_0^2 + v_1^2 t^2 + v_2^2 t^4 + ...)^r:
    #     Wait: what is the HIGHEST index v_j appearing in [t^{2r}](v^{2r+1})?!
    #     It is v_{2r} (entering linearly as v_0^{2r} * v_{2r}!! Wait: check (v_0 + ... + v_{2r} t^{2r}) * (v_0^2)^r
    #     gives v_0^{2r} * v_{2r} t^{2r}, AND in (v^2)^r the term t^{2r} uses ONLY v_0..v_r!!).
    #   OH!! WHAT A CLEAN PROOF FOR ALL ODD m = 2r + 1 SIMULTANEOUSLY!!
    #   Let's verify this inductively up to m = 19 (r = 0..9) directly in exact R_1[t] arithmetic!!
    #   At step m = 2r + 1:
    #     - v_{2r} in R_1 appears ONLY in [t^{-1}](S^{-m}) (and never in S^{-m'} for m' < m!),
    #       with coefficient v_0^{2r} (a UNIT in R_1^*!), so choosing v_{2r} in R_1 FREELY PRESCRIBES
    #       the ENTIRE pole class [S^{-m}] mod (wp + O)!!
    #     - v_{2r+1} in F_2 appears ONLY in [t^0](S^{-m}) (never in poles of S^{-m}, never in S^{-m'} for m' < m!),
    #       with coefficient v_0^{2r} (unit with constant term 1!), so choosing v_{2r+1} in F_2 FREELY KILLS
    #       the constant term c_0(S^{-m}) = 0!!
    # Let's execute this exact inductive construction up to m = 19 (using v_0 = 1 + t^{1/2}, wait:
    # if v_0 = 1 + t^{1/2}, v_0^2 = 1 + t = 1 mod t in R_1, so v_0^{2r} = (1 + t)^r in O_{L_hat}!).
    # Wait: let's work in EXACT O_{L_hat} = R_1[[t]] (Wait: in L_hat, t^{1/2}^2 = t, NOT 0!
    # So represent elements of O_{L_hat} as sparse {Fraction: coeff} truncated at exponent < MAX_EXP!).

    MAX_EXP = Fraction(20, 1)

    def lh_mul(a: Dict[Fraction, int], b: Dict[Fraction, int], cap: Fraction) -> Dict[Fraction, int]:
        out: Dict[Fraction, int] = {}
        for q1, c1 in a.items():
            for q2, c2 in b.items():
                q = q1 + q2
                if q < cap:
                    out[q] = out.get(q, 0) ^ (c1 & c2)
        return {q: c for q, c in out.items() if c}

    def lh_pow(a: Dict[Fraction, int], n: int, cap: Fraction) -> Dict[Fraction, int]:
        res = {Fraction(0): 1}
        base = a
        e = n
        while e > 0:
            if e & 1:
                res = lh_mul(res, base, cap)
            e >>= 1
            if e:
                base = lh_mul(base, base, cap)
        return res

    def lh_wp_class(a: Dict[Fraction, int]) -> Tuple[Dict[int, int], int]:
        """Compute canonical pole class (dict of odd ray m -> bit) and constant term c_0 (bit)
        of a in L_hat mod wp(L_hat)!
        Here every negative exponent is -r with r = m / 2^k (m odd) -> contributes to ray m!
        Exponent 0 -> contributes to c_0! Positive exponents -> in m_{L_hat} subset wp(L_hat)!
        """
        poles: Dict[int, int] = {}
        c0 = 0
        for q, c in a.items():
            if not c or q > 0:
                continue
            if q == 0:
                c0 ^= 1
            else:
                r = -q
                m = r.numerator
                while m % 2 == 0:
                    m //= 2
                poles[m] = poles.get(m, 0) ^ 1
        return {m: v for m, v in poles.items() if v}, c0

    # Construct v = sum_{j=0}^{19} v_j t^j inductively with v_0 = 1 (wait: if v_0 = 1, can we still prescribe ALL odd m?!
    # CHECK! If v_0 = 1:
    #   m = 1: S^{-1} = t^{-1} v = t^{-1} + v_1 + ... -> pole is ALWAYS t^{-1} (ray 1, UNSPLIT)!
    #   To make m = 1 SPLIT (S^{-1} in wp(L_hat)), we need v_0 = 1 + t^{1/2} (so t^{-1} v_0 = t^{-1} + t^{-1/2} in wp!!)!
    v: Dict[Fraction, int] = {Fraction(0): 1, Fraction(1, 2): 1}
    print("  Inductive construction of v in O_{L_hat}^* for S = t * v^{-1} realizing M_half -> L_hat (m = 1..19):")
    for m in range(1, 20, 2):
        # Compute current S^{-m} = t^{-m} * v^m up to exponent <= 0 (i.e. v^m up to exponent <= m)
        cap = Fraction(m, 1) + Fraction(1, 1000)
        vm = lh_pow(v, m, cap)
        # Shift by -m
        sm = {q - m: c for q, c in vm.items()}
        poles, c0 = lh_wp_class(sm)
        target_split = is_split_rhalf(m)
        # If m > 1: adjust v_{m-1} (at t^{m-1} * t^{fractional}, shifting to t^{-1 + frac} in S^{-m}!)
        # Wait: in S^{-m}, adding x * t^{m-1} to v adds x * t^{-1} * v_0^{m-1} to S^{-m}!
        # Since v_0 = 1 + t^{1/2}, v_0^{m-1} = (1 + t)^{(m-1)/2} = 1 + O(t)!
        # So adding x * t^{m-1} (with x supported on [0, 1)) adds x * t^{-1} (mod O_{L_hat}) to S^{-m}!!
        # Every odd ray r > 0 can be flipped by adding t^{1 - r/2^k} * t^{m-1} (pick smallest k with 2^k > r -> in [0, 1))!
        if m > 1:
            # Want poles == {} if target_split else poles == {m: 1} (exact ray m!)
            want_poles = {} if target_split else {m: 1}
            diff_rays = sorted((set(poles.keys()) | set(want_poles.keys())) - (set(poles.keys()) & set(want_poles.keys())))
            for r_ray in diff_rays:
                # Pick smallest k >= 1 with 2^k > r_ray so q_add = 1 - r_ray / 2^k in (0, 1)
                k = 1
                while (1 << k) <= r_ray:
                    k += 1
                q_add = Fraction(m - 1, 1) + Fraction(1, 1) - Fraction(r_ray, 1 << k)
                v[q_add] = v.get(q_add, 0) ^ 1
                if v[q_add] == 0:
                    del v[q_add]
            # Recompute S^{-m} after fixing poles
            vm = lh_pow(v, m, cap)
            sm = {q - m: c for q, c in vm.items()}
            poles, c0 = lh_wp_class(sm)
        # Now if target_split and c0 == 1, flip v_m (at exponent m) to kill constant term c0!
        v_m_used = 0
        if target_split and c0 == 1:
            q_const = Fraction(m, 1)
            v[q_const] = v.get(q_const, 0) ^ 1
            v_m_used = 1
            vm = lh_pow(v, m, cap)
            sm = {q - m: c for q, c in vm.items()}
            poles, c0 = lh_wp_class(sm)
        # Assert exact target achieved!
        if target_split:
            assert not poles and c0 == 0, f"Failed to split m={m}: poles={poles}, c0={c0}"
        else:
            assert poles == {m: 1}, f"Failed to keep m={m} unsplit on ray {m}: poles={poles}"
        print(
            f"    m={m:2d} (mod 6 = {m%6}): target={'SPLIT  ' if target_split else 'UNSPLIT'} | "
            f"achieved poles={poles}, c0={c0}, v_m={v_m_used}, |supp(v)|={len(v)}"
        )


def main() -> None:
    print("Exp 08: W_2 (C_4) Carry Inside R_1 vs R_half & Pushing S-Embedding to m <= 19")
    w2_carry_in_r1_vs_rhalf()
    part_b_push_s_embedding()


if __name__ == "__main__":
    main()
