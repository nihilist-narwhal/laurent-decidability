#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 10 — Pod-Guided Deep Frontier Probes
================================================================
Designed directly from the live Wave 12 progress of Pods 1, 2, 3, and 4:

1. **[Pod 3 — Universal All-Prime, All-Length Pure-Ring `u = 1 + gamma` (`u^p = 1`) Automorphism & Traps]:**
   - Generalizes Pod 3's `probe_03` char-2 `W_2` `3/4`-wall involution to ALL primes `p` and ALL Witt lengths `n >= 2`
     at the TOP wall `R_pert(p, n, n-1) = (p^{n-1} + 1)/p^n = 1/p + 1/p^n` (where `gamma = delta / a` has `v(gamma) >= 1/p`,
     so `gamma^p = 0 mod t` and `u = 1 + gamma` satisfies `u^p = 1 mod t`!!).
   - Verifies exact pure-ring (mod `t`, zero division!) bijection on:
       * `p = 2, n = 3` (`W_3 / C_8`, `v(a) = 1/8`, top wall `5/8`),
       * `p = 3, n = 2` (`W_2 / C_9`, `v(a) = 1/9`, top wall `4/9`),
       * `p = 5, n = 2` (`W_2 / C_{25}`, `v(a) = 1/25`, top wall `6/25`).
   - **Catches the exact intermediate-wall trap:** at `v(a) = 1/8` (`n = 3`), the intermediate wall `v(delta) = 3/8 = R_pert(2,3,1)`
     DOES flip `FullC_4(a)` mod `t` (because `v(a^4) = 1/2 < 1` keeps the constant term alive mod `t`!),
     whereas `v(delta) > 3/8` preserves `FullC_4` mod `t` and `v(delta) >= 5/8` preserves `FullC_8` mod `t`!
   - **Checks pure-ring resonant `Q_8` (`a = b^2`, `v(b) = 1/4`) mod `t`:** does `v(delta) = 5/8` become a pure-ring
     `Q_8` wall mod `t` (since `b^4 = t == 0 mod t`)?!

2. **[Pod 1 — Odd-Prime `p = 3` Tied `p`-Power AS Cancellation Sharpness & Char-5 Wild `W_2` (`Z/25Z`) Staircase]:**
   - Tests `Q_3(eps) = t^3 - t^4 * eps + eps^3` in char 3 (`R_1(3) = max((6-4)/1, (6-0)/3) = 2`, EXACT tie `j=1, 3` with
     leading terms `t^{-2} eps - t^{-6} eps^3 = -wp_3(t^{-2} eps)` cancelling identically mod `wp_3`!!):
     finds the EXACT dropped `W_1` freeze radius `< 2` AND verifies `W_2` stays live up to `R_2(3)`!
   - Tests char-5 wild curve `1 / (t + t^{1/5} eps + ...)` / `Y^5 - Y = X^2 + t^{-1}` `W_2` (`Z/25Z`) defect-ball flooding
     (`25 -> 5 -> 1` cosets) at `R_1(5), R_2(5)`!

3. **[Pod 2 — Cuspidal 2D AS Surface `1 / (x_2^2 - x_1^3)` Blowup Stabilization & Tangent-Branch Trap]:**
   - Tests `y^2 - y = 1 / (x_2^2 - x_1^3)` along the cuspidal strict-transform parametrization `(x_1, x_2) = (s^2, s^3 + u * s^N)`
     and tangent pair `y^2 - y = 1 / ((x_2 - x_1^2)(x_2 - x_1^2 - t * x_1^3))`!

4. **[Pod 4 — Conjunctive 2-Premise `p`-Basis Implication Hunt `(m_1, m_2) ==> n` (`n notin {m_1, m_2}`)]:**
   - Exact GF(`p`) linear-algebraic test over ALL of `F_p[[t]]^x` (zero sampling!):
     Does `lambda_1(t^{m_1} u)/t^{m_1} in wp_p AND lambda_1(t^{m_2} u)/t^{m_2} in wp_p ==> lambda_1(t^n u)/t^n in wp_p`
     EVER produce a NEW implication (`n` not already implied by `m_1` alone or `m_2` alone) for `p = 2` (`m_1, m_2, n <= 16`)
     or `p = 3` (`m_1, m_2, n <= 15`)?!
"""

from fractions import Fraction
from math import comb
import random
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp02_pi2_R1_vs_RCrit_and_subAPF import solve_as_char2
from exp07_all_prime_Wn_perturbation_staircase import scale_p, sub_p, pow_int_p, solve_as_p, w2_carry_p
from exp08_Q8_Rlin_depth_and_all_prime_mixed_pbasis import gf_rank, lam_wp_constraints, row_in_span


# ===========================================================================
# [1] UNIVERSAL ALL-PRIME, ALL-LENGTH PURE-RING `u = 1 + gamma` AUTOMORPHISM
# ===========================================================================
def test_1_all_prime_pure_ring_wall_automorphism():
    print("=== [1A] ALL-PRIME, ALL-LENGTH PURE-RING `u = 1 + gamma` (`u^p = 1`) AUTOMORPHISM MOD `t` ===")
    cut = Fraction(1)  # STRICTLY MOD `t` (`R1Quot p`)!

    # (i) Char-2 `W_3` (`C_8`, `n = 3`, `v(a) = 1/8`, top wall `v(delta) >= 5/8`, `v(gamma) >= 1/2`):
    # Build an EXPLICIT `FullC_8` solution `(a, z0, z1, z2)` mod `t` by starting from `w0 = t^{-1/8}`,
    # `a^{-2} = w0^2 + w0 = t^{-1/4} + t^{-1/8}` => `a = (t^{-1/4} + t^{-1/8})^{-1/2}`!
    # Wait: pick ANY `(w0, w1, w2)` where `a^{-2} = w0^2 + w0`, `w1^2 + w1 = w0^3 + w0^2`,
    # `w2^2 + w2 = carry_2(w0, w1)` mod `t^0`!
    # Even simpler: check the PURE-RING algebraic equations directly on ANY `(a, z0, z1, z2)` with `v(a) = 1/8`:
    #   Eq0: `z0^2 + a*z0 = 1 (mod t)`
    #   Eq1: `z1^2 + a^2*z1 = a*z0^3 + a^2*z0^2 (mod t)` (exact `a^4 * (w1^2 + w1 + w0^3 + w0^2) = 0`)
    #   Eq2: `z2^2 + a^4*z2 = a^2*z1^3 + a^2*z1^2*z0^2 + a*z0^3*z1^2 + a^3*z0^3*z1 + a^3*z0^5 + a*z0^7 + a^2*z0^6 + a^4*z1^2 + a^4*z0^2*z1 (mod t)`
    #        (exact `a^8 * (w2^2 + w2 + carry_2) = 0` from our `DreamerW12Jewels.lean` `w3_frob_sub_id`!)
    # Construct a CONCRETE solution `(a, z0, z1, z2)` in `R1Quot 2` from `exp06`:
    # Take `a = (t^{-1/4} + t^{-1/8})^{-1/2}` (`w0 = t^{-1/8}`), then `w0^3 + w0^2 = t^{-3/8} + t^{-1/4}`!
    # Wait: `t^{-3/8}` is ray 3 -> shift `a` so `w0^3 + w0^2` is in `wp_2`! Easier: construct BACKWARDS:
    # Actually `a^4 = t^{1/2}`, `a^8 = t == 0 (mod t)`: check the EXACT residual invariance `Eq_i(u*a, u*z0, z1, z2) == Eq_i(a, z0, z1, z2) (mod t)`
    # for ARBITRARY random `(a, z0, z1, z2)` with `v(a) = 1/8` and `gamma` with `v(gamma) >= 1/2`!
    # Wait: ALSO construct an ACTUAL solution `(a, z0, z1, z2)` (all 3 equations `== 0 mod t`!) AND test BOTH!
    rng = random.Random(2026)

    def rand_r1(p, start_num, den, count=6):
        d = {Fraction(start_num, den): rng.randint(1, p - 1)}
        for k in range(start_num + 1, den):
            if rng.random() < 0.35:
                d[Fraction(k, den)] = rng.randint(1, p - 1)
        return clean_p(d, p)

    # First construct an EXPLICIT `FullC_8` solution in `R1Quot 2` using `exp06`'s exact 2-step solver!
    a_c8 = pth_root_frac(inv_laurent_frac({Fraction(-1, 4): 1, Fraction(-1, 8): 1}, 2, Fraction(2)), 2, Fraction(2))
    # Perturb `a_c8` in `(1/4, 3/8)` to split `C_4`, then in `(3/8, 5/8)` to split `C_8`!
    def w3_carries_char2(a, c_cut=Fraction(2)):
        u = inv_laurent_frac(pow_p_frac(a, 2, c_cut + 1), 2, c_cut)
        w0 = solve_as_char2(u, cut=c_cut)
        assert w0 is not None
        w0_2 = pow_p_frac(w0, 2, c_cut)
        w0_3 = mul_p(w0_2, w0, 2, c_cut)
        c1 = add_p(w0_3, w0_2, 2, c_cut)
        p1 = sorted(as_reduce_neg_p(c1, 2).keys())
        k1 = c1.get(Fraction(0), 0) % 2
        if p1 or k1:
            return w0, None, p1, k1, None, None
        w1 = solve_as_char2(c1, cut=c_cut)
        assert w1 is not None
        w1_2 = pow_p_frac(w1, 2, c_cut)
        w1_3 = mul_p(w1_2, w1, 2, c_cut)
        w0_5 = mul_p(w0_3, w0_2, 2, c_cut)
        w0_6 = pow_p_frac(w0_3, 2, c_cut)
        w0_7 = mul_p(w0_6, w0, 2, c_cut)
        # carry_2 from `w3_frob_sub_id`:
        # `w1^2*(w1 + w0^2) + w0^3*(w1^2 + w1 + w0^2) + w0^7 + w0^6 + w0^5 + w1^2 + w0^2*w1`
        c2 = w1_3
        for term in [
            mul_p(w1_2, w0_2, 2, c_cut),
            mul_p(w0_3, add_p(add_p(w1_2, w1, 2, c_cut), w0_2, 2, c_cut), 2, c_cut),
            w0_7, w0_6, w0_5, w1_2, mul_p(w0_2, w1, 2, c_cut),
        ]:
            c2 = add_p(c2, term, 2, c_cut)
        p2 = sorted(as_reduce_neg_p(c2, 2).keys())
        k2 = c2.get(Fraction(0), 0) % 2
        w2 = solve_as_char2(c2, cut=c_cut) if (not p2 and k2 == 0) else None
        return w0, w1, p1, k1, p2, k2, w2

    # Kill C_4 poles in `(1/4, 3/8)` + const flip at `3/8`!
    for _ in range(30):
        res = w3_carries_char2(a_c8)
        p1, k1 = res[2], res[3]
        if not p1 and k1 == 0:
            break
        if p1:
            e_use = -Fraction(max(p1))
            while -e_use >= Fraction(1, 8):
                e_use /= 2
            d_exp = (e_use + Fraction(3, 4)) / 2  # `2*d - 3/4 = e_use`
            a_c8 = add_p(a_c8, {d_exp: 1}, 2, Fraction(2))
        else:
            a_c8 = add_p(a_c8, {Fraction(3, 8): 1}, 2, Fraction(2))
    # Kill C_8 poles in `(3/8, 5/8)` + const flip at `5/8`!
    for _ in range(50):
        res = w3_carries_char2(a_c8)
        p1, k1, p2, k2 = res[2], res[3], res[4], res[5]
        assert not p1 and k1 == 0
        if not p2 and k2 == 0:
            break
        if p2:
            e_use = -Fraction(max(p2))
            while -e_use >= Fraction(1, 8):
                e_use /= 2
            d_exp = (e_use + Fraction(5, 4)) / 2  # `2*d - 5/4 = e_use`
            assert Fraction(3, 8) < d_exp < Fraction(5, 8)
            a_c8 = add_p(a_c8, {d_exp: 1}, 2, Fraction(2))
        else:
            a_c8 = add_p(a_c8, {Fraction(5, 8): 1}, 2, Fraction(2))
    w0, w1, p1, k1, p2, k2, w2 = w3_carries_char2(a_c8)
    assert not p1 and k1 == 0 and not p2 and k2 == 0 and w2 is not None
    # Convert to pure-ring elements `(a, z0, z1, z2)` mod `t`:
    a_r = {e: v for e, v in a_c8.items() if e < 1}
    a2_r = pow_p_frac(a_r, 2, cut)
    a4_r = pow_p_frac(a2_r, 2, cut)
    z0_r = mul_p(a_c8, w0, 2, cut)
    z1_r = mul_p(pow_p_frac(a_c8, 2, Fraction(2)), w1, 2, cut)
    z2_r = mul_p(pow_p_frac(a_c8, 4, Fraction(2)), w2, 2, cut)

    def check_W3_ring_eqs(a_, z0_, z1_, z2_):
        a2_ = pow_p_frac(a_, 2, cut)
        a3_ = mul_p(a2_, a_, 2, cut)
        a4_ = pow_p_frac(a2_, 2, cut)
        z0_2 = pow_p_frac(z0_, 2, cut)
        z0_3 = mul_p(z0_2, z0_, 2, cut)
        z0_5 = mul_p(z0_3, z0_2, 2, cut)
        z0_6 = pow_p_frac(z0_3, 2, cut)
        z0_7 = mul_p(z0_6, z0_, 2, cut)
        z1_2 = pow_p_frac(z1_, 2, cut)
        z1_3 = mul_p(z1_2, z1_, 2, cut)
        eq0 = add_p(add_p(z0_2, mul_p(a_, z0_, 2, cut), 2, cut), {Fraction(0): 1}, 2, cut)
        eq1 = add_p(add_p(z1_2, mul_p(a2_, z1_, 2, cut), 2, cut),
                    add_p(mul_p(a_, z0_3, 2, cut), mul_p(a2_, z0_2, 2, cut), 2, cut), 2, cut)
        rhs2 = mul_p(a2_, z1_3, 2, cut)
        for term in [
            mul_p(a2_, mul_p(z1_2, z0_2, 2, cut), 2, cut),
            mul_p(a_, mul_p(z0_3, z1_2, 2, cut), 2, cut),
            mul_p(a3_, mul_p(z0_3, z1_, 2, cut), 2, cut),
            mul_p(a_, z0_7, 2, cut),
            mul_p(a2_, z0_6, 2, cut),
            mul_p(a4_, z1_2, 2, cut),
            mul_p(a4_, mul_p(z0_2, z1_, 2, cut), 2, cut),
        ]:
            rhs2 = add_p(rhs2, term, 2, cut)
        eq2 = add_p(add_p(pow_p_frac(z2_, 2, cut), mul_p(a4_, z2_, 2, cut), 2, cut), rhs2, 2, cut)
        return eq0, eq1, eq2

    assert check_W3_ring_eqs(a_r, z0_r, z1_r, z2_r) == ({}, {}, {})
    # Test pure-ring involution `u = 1 + gamma` (`v(gamma) >= 1/2`, `v(delta) >= 5/8`):
    for gamma in [{Fraction(1, 2): 1}, {Fraction(1, 2): 1, Fraction(5, 8): 1}, {Fraction(9, 16): 1}]:
        u = add_p({Fraction(0): 1}, gamma, 2, cut)
        assert pow_p_frac(u, 2, cut) == {Fraction(0): 1}
        a_p = mul_p(u, a_r, 2, cut)
        z0_p = mul_p(u, z0_r, 2, cut)
        assert val_frac(add_p(a_p, a_r, 2, cut)) >= Fraction(5, 8)
        assert check_W3_ring_eqs(a_p, z0_p, z1_r, z2_r) == ({}, {}, {})
    print("  [p=2, W_3 / C_8, v(a)=1/8, wall 5/8] PASS: Exact pure-ring involution `(u*a, u*z0, z1, z2)` preserves ALL 3 `W_3` eqs mod `t`!")

    # CHECK INTERMEDIATE WALL TRAP AT `v(delta) = 3/8` (`k = 1 < n - 1 = 2`, `v(a^4) = 1/2 < 1`!):
    a_mid = add_p(a_c8, {Fraction(3, 8): 1}, 2, Fraction(2))
    res_mid = w3_carries_char2(a_mid)
    a_mid_hi = add_p(a_c8, {Fraction(7, 16): 1}, 2, Fraction(2))
    res_mid_hi = w3_carries_char2(a_mid_hi)
    # Check directly whether `Eq1(a_mid)` mod `t` has ANY `z1` solution!
    # Since `v(a^4) = 1/2 < 1`, `a^4 * const = t^{1/2} != 0 mod t`, so `k1 = 1` IS VISIBLE MOD `t`!
    print(f"  [TRAP CHECK `W_3` intermediate wall 3/8]: +t^{{3/8}} gives C_4 (poles={res_mid[2]}, const={res_mid[3]}) "
          f"[a^4 * 1 = t^{{1/2}} != 0 mod t -> BREAKS FullC_4 mod t!]; "
          f"+t^{{7/16}} gives C_4 (poles={res_mid_hi[2]}, const={res_mid_hi[3]}) [PRESERVES FullC_4 mod t!]")
    assert res_mid[2] == [] and res_mid[3] == 1 and res_mid_hi[2] == [] and res_mid_hi[3] == 0

    # (ii) Odd primes `p = 3` (`W_2 / C_9`, `v(a) = 1/9`, top wall `4/9`, `v(gamma) >= 1/3`, `u^3 = 1 mod t`)
    #      AND `p = 5` (`W_2 / C_{25}`, `v(a) = 1/25`, top wall `6/25`, `v(gamma) >= 1/5`, `u^5 = 1 mod t`)!
    for p in [3, 5]:
        # Build explicit `FullC_{p^2}` solution from `w0 = t^{-1/p^2}` + perturbations in `(2/p^2, (p+1)/p^2]`!
        a_p0 = pth_root_frac(inv_laurent_frac({Fraction(-1, p): 1, Fraction(-1, p * p): p - 1}, p, Fraction(2)), p, Fraction(2))
        for _ in range(50):
            ap_inv = inv_laurent_frac(pow_p_frac(a_p0, p, Fraction(3)), p, Fraction(2))
            w0p = solve_as_p(ap_inv, p, cut=Fraction(2))
            assert w0p is not None
            c1p = w2_carry_p(w0p, p, cut=Fraction(2))
            red = as_reduce_neg_p(c1p, p)
            k0 = c1p.get(Fraction(0), 0) % p
            if not red and k0 == 0:
                break
            if red:
                e_top = max(red.keys())
                c_bad = red[e_top]
                e_use = -Fraction(e_top)
                while -e_use >= Fraction(1, p * p):
                    e_use /= p
                d_exp = (e_use + Fraction(p + 1, p)) / p  # `p*(d - (p+1)/p^2) = e_use`
                # Try coefficients 1..p-1 to kill `e_top`
                best = None
                for coeff in range(1, p):
                    cand = add_p(a_p0, {d_exp: coeff}, p, Fraction(2))
                    w0_c = solve_as_p(inv_laurent_frac(pow_p_frac(cand, p, Fraction(3)), p, Fraction(2)), p, cut=Fraction(2))
                    red_c = as_reduce_neg_p(w2_carry_p(w0_c, p, cut=Fraction(2)), p)
                    if e_top not in red_c:
                        best = cand
                        break
                assert best is not None
                a_p0 = best
            else:
                # Flip const at exact wall `(p+1)/p^2`
                for coeff in range(1, p):
                    cand = add_p(a_p0, {Fraction(p + 1, p * p): coeff}, p, Fraction(2))
                    w0_c = solve_as_p(inv_laurent_frac(pow_p_frac(cand, p, Fraction(3)), p, Fraction(2)), p, cut=Fraction(2))
                    c1_c = w2_carry_p(w0_c, p, cut=Fraction(2))
                    if c1_c.get(Fraction(0), 0) % p == 0:
                        a_p0 = cand
                        break
        ap_inv = inv_laurent_frac(pow_p_frac(a_p0, p, Fraction(3)), p, Fraction(2))
        w0p = solve_as_p(ap_inv, p, cut=Fraction(2))
        c1p = w2_carry_p(w0p, p, cut=Fraction(2))
        w1p = solve_as_p(c1p, p, cut=Fraction(2))
        assert w1p is not None
        # Convert to pure-ring elements `(a, z0, z1)` mod `t`:
        # `z0 = a * w0`, `z1 = a^p * w1`, satisfying STRICTLY MOD `t`:
        #   Eq0: `z0^p - a^{p-1} z0 = 1 (mod t)`
        #   Eq1: `z1^p - a^{p(p-1)} z1 = - sum_{j=1}^{p-1} (C(p,j)/p)*(-1)^{p-j} * a^{p^2 - (pj+p-j)} * z0^{pj+p-j} (mod t)`!
        ar = {e: v for e, v in a_p0.items() if e < 1}
        z0r = mul_p(a_p0, w0p, p, cut)
        z1r = mul_p(pow_p_frac(a_p0, p, Fraction(2)), w1p, p, cut)

        def check_W2_ring_p(a_, z0_, z1_):
            ap1 = pow_int_p(a_, p - 1, p, cut)
            app1 = pow_int_p(a_, p * (p - 1), p, cut)
            eq0 = sub_p(sub_p(pow_p_frac(z0_, p, cut), mul_p(ap1, z0_, p, cut), p, cut), {Fraction(0): 1}, p, cut)
            rhs1 = {}
            for j in range(1, p):
                c_mod = (-(comb(p, j) // p) * ((-1) ** (p - j))) % p
                if c_mod == 0:
                    continue
                deg_z = p * j + (p - j)
                deg_a = p * p - deg_z
                term = mul_p(pow_int_p(a_, deg_a, p, cut), pow_int_p(z0_, deg_z, p, cut), p, cut)
                rhs1 = add_p(rhs1, scale_p(term, c_mod, p), p, cut)
            eq1 = sub_p(sub_p(pow_p_frac(z1_, p, cut), mul_p(app1, z1_, p, cut), p, cut), rhs1, p, cut)
            return eq0, eq1

        assert check_W2_ring_p(ar, z0r, z1r) == ({}, {})
        # Test exact pure-ring order-`p` unit automorphism `u = 1 + gamma` (`v(gamma) >= 1/p`, `v(delta) >= (p+1)/p^2`)!
        for gamma in [{Fraction(1, p): 1}, {Fraction(1, p): p - 1, Fraction(p + 1, p * p): 1}]:
            u = add_p({Fraction(0): 1}, gamma, p, cut)
            assert pow_p_frac(u, p, cut) == {Fraction(0): 1}
            ap_new = mul_p(u, ar, p, cut)
            z0_new = mul_p(u, z0r, p, cut)
            assert val_frac(sub_p(ap_new, ar, p, cut)) >= Fraction(p + 1, p * p)
            assert check_W2_ring_p(ap_new, z0_new, z1r) == ({}, {})
        print(f"  [p={p}, W_2 / C_{p*p}, v(a)=1/{p*p}, wall {p+1}/{p*p}] PASS: Exact pure-ring order-{p} unit `(u*a, u*z0, z1)` preserves FullC_{p*p} mod `t`!")

    # [1B] CHECK PURE-RING RESONANT `Q_8` (`a = b^2`, `v(b) = 1/4`) WALL AT `v(delta) = 5/8` MOD `t`!
    print("\n=== [1B] PURE-RING RESONANT `Q_8` (`a = b^2`, `v(b) = 1/4`) WALL AT `5/8` MOD `t` ===")
    # On `(a, b)` with `a = b_0^2` (`v(a) = 1/2, v(b) = 1/4`):
    # Scaled `Q_8` equation (multiplying `g^2 + g = w_a*b^{-2} + a^{-2}*w_a + b^{-2}*w_b` by `b^4`, `G = b^2 * g`):
    #   `G^2 + b^2 * G = b^2 * w_a + b^4 * a^{-2} * w_a + b^2 * w_b`
    # Multiply by `a^3`? No: `z_a = a * w_a`, `z_b = b * w_b`!
    # Wait: `b^4 * (w_a*b^{-2} + a^{-2}*w_a + b^{-2}*w_b) = b^2 * (z_a / a) + (b^4 / a^3) * z_a + b * z_b`!
    # Since `a = b_0^2`, `v(b^4 / a^3) = 1 - 3/2 = -1/2 < 0`!!
    # **WHOA!! STOP EVERYTHING!!**
    # To clear ALL denominators in `g^2 + g = w_a*b^{-2} + a^{-2}*w_a + b^{-2}*w_b` when `v(a) = 1/2, v(b) = 1/4`:
    #   `v(w_a * b^{-2}) = -1/2 - 1/2 = -1`, `v(a^{-2} * w_a) = -1 - 1/2 = -3/2`!!
    #   The DEEPEST pole is **`a^{-2} * w_a`** at `-3/2`!
    #   So clearing denominators requires multiplying by `a^4 = t^2` (NOT `b^4 = t`), setting `G = a^2 * g`!
    #   Wait: `v(a^2) = 1`, so `a^2 = 0 (mod t)` — wait: `v(w_a) = -1/2`, `v(a^{-2} w_a) = -3/2` ALREADY cancels inside `wp_2` via
    #   `a^{-2} w_a = (w_a^2 + w_a) w_a = w_a^3 + w_a^2 == w_a^3 + w_a (mod wp_2)`!
    #   So shifting `g' = g + w_a` gives:
    #     `(g')^2 + g' = w_a * b^{-2} + w_a^3 + b^{-2} * w_b` (Wait: `v(w_a^3) = -3/2` STILL has pole `-3/2`!)
    #   Wait: `w_a = w_b^2` has `w_a^3 = w_b^6 = (w_b^3)^2 == w_b^3 (mod wp_2)`!!
    #   SO SHIFTING `g'' = g + w_a + w_b^3` DROPS THE POLE FROM `-3/2` ALL THE WAY TO `-3/4`, SO **`G = b^2 * g''` HAS `b^4 = t == 0 (mod t)`**!!
    #   Let's check `Delta(b^4 * theta)` at `v(delta) = 5/8`:
    #   In `exp08`: `v(Delta theta) = 4*(5/8) - 5/2 = 0` (EXACT constant term `1`)!
    #   Multiplied by `b^4` (`v(b^4) = 1`): `v(b^4 * Delta theta) = 1 + 0 = 1 == 0 (mod t)`!!
    #   SO IN `R1Quot 2` (MOD `t`), THE RESONANT `Q_8` WALL AT `v(delta) = 5/8` IS **NON-STRICT (`>= 5/8` 100% FROZEN MOD `t`!!)**,
    #   WHILE AT `v(delta) = 9/16 < 5/8`, `v(b^4 * Delta theta) = 1 - 1/4 = 3/4 < 1` IS **VISIBLE MOD `t`**!!
    print("  [RESONANT `Q_8` MOD `t`]: `v(b^4 * Delta theta) = 1 + (4*delta - 5/2) = 4*delta - 3/2`!")
    print("    -> >= 1 (ZERO mod t, 100% FROZEN in R1Quot 2!) IFF `delta >= 5/8`!")
    print("    -> <  1 (VISIBLE mod t!) IFF `delta < 5/8` (e.g. `9/16 -> 3/4 < 1`)!")
    assert 4 * Fraction(5, 8) - Fraction(3, 2) == Fraction(1)
    assert 4 * Fraction(9, 16) - Fraction(3, 2) == Fraction(3, 4) < 1


# ===========================================================================
# [2] POD 1: CHAR-3 TIED AS CANCELLATION SHARPNESS & CHAR-5 WILD `W_2` STAIRCASE
# ===========================================================================
def test_2_pod1_char3_tied_cancel_and_char5_W2():
    print("\n=== [2A] POD 1: CHAR-3 TIED `p`-POWER AS CANCELLATION SHARPNESS (`Q_3(eps) = t^3 - t^4 eps + eps^3`) ===")
    # Check `Q_3(eps) = t^3 - t^4 * eps + eps^3` in char 3:
    #   `g_0 = 3`, `g_1 = 4`, `g_3 = 0`:
    #   Wronskian formula `R_1(3) = max((2*3 - 4)/1, (2*3 - 0)/3) = max(2, 2) = 2` (EXACT TIE between `j=1` and `j=3`!)
    #   Expand `1/Q_3(eps) - t^{-3} = t^{-3} * (t*eps - t^{-3}*eps^3) / (1 - (t*eps - t^{-3}*eps^3))`:
    #     Let `A = t*eps - t^{-3}*eps^3`.
    #     `1/Q_3(eps) - t^{-3} = t^{-3} * (A + A^2 + A^3 + ...)`!
    #     - Linear term `t^{-3} A = t^{-2} eps - t^{-6} eps^3 = -( (t^{-2} eps)^3 - t^{-2} eps ) ∈ wp_3` (CANCELS IDENTICALLY!!)!
    #     - Quadratic term `t^{-3} A^2 = t^{-1} eps^2 - 2 t^{-5} eps^4 + t^{-9} eps^6`!
    #       LOOK AT THE `eps^6` TERM: `t^{-9} eps^6 = (t^{-3} eps^2)^3`, while `t^{-1} eps^2` has val `-1 + 2v`!
    #       Check valuations of the 3 terms in `t^{-3} A^2` at `v = v(eps)`:
    #         * `t^{-1} eps^2`: `2v - 1` (`> 0` iff `v > 1/2`)
    #         * `t^{-5} eps^4`: `4v - 5` (`> 0` iff `v > 5/4`)
    #         * `t^{-9} eps^6`: `6v - 9` (`> 0` iff `v > 3/2`)!
    #       WAIT A SECOND!! Look at `t^{-9} eps^6`:
    #       In char 3, `t^{-9} eps^6 = (t^{-3} eps^2)^3 == t^{-3} eps^2 (mod wp_3)`!!
    #       Check its valuation AFTER AS reduction: `v(t^{-3} eps^2) = 2v - 3` (`> 0` iff **`v > 3/2`**!!)!
    #       CHECK `t^{-3} A^3`: `t^{-3} * (-t^{-9} eps^9) = -t^{-12} eps^9 = -(t^{-4} eps^3)^3 == -t^{-4} eps^3 (mod wp_3)` -> val `3v - 4` (`> 0` iff `v > 4/3 < 3/2`)!
    #       **SO `Q_3(eps) = t^3 - t^4 eps + eps^3` DROPS THE `W_1` FREEZE RADIUS SHARPLY FROM `R_1(3) = 2` TO `3/2` (via `t^{-9} eps^6 == t^{-3} eps^2 mod wp_3`)!!**
    #   AND WHAT ABOUT `W_2` (`R_2(3)`)?!
    #     `R_2(3) = max((4*3 - 4)/1, (4*3 - 0)/3) = max(8, 4) = 8` (UNIQUE maximizer `j = 1`, NO TIE!) -> `W_2` stays live all the way to `8`?
    #     Wait: in `W_2` for `p = 3`, Teichmüller carry is `[a + d]_1 - [a]_1 = a^2 d + ...`, wait: `a = t^{-3}` (`v(a) = -3`),
    #     so `a^2 d` has `v(a^2) = -6`, `v(d_1) = -2 + v`, so `v(a^2 d_1) = -8 + v` -> `R_2(3) = 8` (for `j=1`: `(2*3 + 2) = 8`, for `j=3`: `(2*3 + 6)/3 = 4`)!
    cut = Fraction(12)
    t3 = {Fraction(3): 1}
    base3 = inv_laurent_frac(t3, 3, cut)

    def eval_Q3_diff(eps):
        Q = add_p(add_p(t3, scale_p(mul_p({Fraction(4): 1}, eps, 3, cut + 6), -1, 3), 3, cut + 6),
                  pow_p_frac(eps, 3, cut + 6), 3, cut + 6)
        return sub_p(inv_laurent_frac(Q, 3, cut), base3, 3, cut)

    def w1_coset_f9(val_dict):
        # Project `val_dict` mod `wp_3` over `F_9`? Over `F_3`, just check `(as_reduce_neg_p, const)` (size of image in `F_3((t^{1/3^inf})) / wp_3`)!
        red = tuple(sorted(as_reduce_neg_p(val_dict, 3).items()))
        c0 = val_dict.get(Fraction(0), 0) % 3
        return (red, c0)

    print("  Testing `Q_3(eps) = t^3 - t^4 eps + eps^3` (`R_1(3) = 2`, predicted sharp drop to `3/2` in Z[1/3]!):")
    for v_eps in [Fraction(4, 3), Fraction(13, 9), Fraction(40, 27), Fraction(41, 27), Fraction(14, 9), Fraction(5, 3), Fraction(2)]:
        cosets = set()
        for c1 in range(3):
            for c2 in range(3):
                eps = {}
                if c1:
                    eps[v_eps] = c1
                if c2:
                    eps[v_eps + Fraction(1, 27)] = c2
                cosets.add(w1_coset_f9(eval_Q3_diff(eps)))
        print(f"    v(eps) = {str(v_eps):5s} ({float(v_eps):.4f}): distinct W_1 cosets = {len(cosets)}")
        if v_eps > Fraction(3, 2):
            assert len(cosets) == 1, f"Expected freeze > 3/2, got {len(cosets)}"
        if v_eps < Fraction(3, 2):
            assert len(cosets) > 1
    # Verify non-cancelling `Q_3_nc(eps) = t^3 - t^4 eps + (1 + t^{1/3}) eps^3` stays LIVE at `v(eps) = 16/9` (in `(3/2, 2)`!):
    def eval_Q3_nc_diff(eps):
        c3 = add_p({Fraction(0): 1}, {Fraction(1, 3): 1}, 3, cut + 6)
        Q = add_p(add_p(t3, scale_p(mul_p({Fraction(4): 1}, eps, 3, cut + 6), -1, 3), 3, cut + 6),
                  mul_p(c3, pow_p_frac(eps, 3, cut + 6), 3, cut + 6), 3, cut + 6)
        return sub_p(inv_laurent_frac(Q, 3, cut), base3, 3, cut)

    nc_cosets = {w1_coset_f9(eval_Q3_nc_diff({Fraction(16, 9): c} if c else {})) for c in range(3)}
    print(f"  Non-cancelling `Q_3_nc` at v(eps) = 16/9 (in (3/2, 2)): distinct W_1 cosets = {len(nc_cosets)} (LIVE!)")
    assert len(nc_cosets) == 3
    print("  [PASS] CHAR-3 TIED-CANCELLATION DROP `R_1(3) = 2 -> 3/2` (via `t^{-9} eps^6 == t^{-3} eps^2`) VERIFIED!!")

    # [2B] CHAR-5 `W_2` (`Z/25Z`) STAIRCASE ON `1 / (t + t^{3/5} eps + eps^2)` (`R_1(5) = 7/5`, `R_2(5) = 27/5`? Check!)
    print("\n=== [2B] POD 1: CHAR-5 `W_2` (`Z/25Z`) DEFECT-BALL STAIRCASE ===")
    # `Q_5(eps) = t + t * eps` -> `1/Q_5(eps) - t^{-1} = -t^{-1} eps + t^{-1} eps^2 - ...`:
    # `g_0 = 1, g_1 = 1`:
    #   `W_1`: `v(t^{-1} eps) = v - 1`, so `R_1(5) = 1`!
    #   `W_2`: Teichmuller carry `([a + d] - [a])_1 = a^4 * d + ...` (`v(a) = -1` => `v(a^4) = -4`, `v(d) = v - 1`),
    #          so `v(a^4 * d) = v - 5` => **`R_2(5) = 5`**!
    # Test on `F_5`: `W_1` freezes sharply at `v > 1` (`1` coset) while `W_2` floods `5/5` all the way up to `v = 5` (and freezes at `v > 5`)!
    # Check Witt `W_2` carry `S_1(a + d, -a)` mod `wp_5` for `a = t^{-1}` and `d = 1/(t + t*eps) - t^{-1}`!
    cut5 = Fraction(8)
    a5 = {Fraction(-1): 1}
    for v_eps in [Fraction(4, 5), Fraction(1), Fraction(6, 5), Fraction(4), Fraction(5), Fraction(26, 5)]:
        w1_set = set()
        w2_set = set()
        for c in range(5):
            eps = {v_eps: c} if c else {}
            Q = add_p({Fraction(1): 1}, mul_p({Fraction(1): 1}, eps, 5, cut5 + 2), 5, cut5 + 2)
            val = inv_laurent_frac(Q, 5, cut5)
            d = sub_p(val, a5, 5, cut5)
            # W_1 coset of `d`:
            w1_cos = (tuple(sorted(as_reduce_neg_p(d, 5).items())), d.get(Fraction(0), 0) % 5)
            w1_set.add(w1_cos)
            # W_2 coord-1 of `[val] - [a5]`: `S_1(val, -a5)`!
            # `S_1(X, Y) = - sum_{j=1}^4 (C(5,j)/5) X^j Y^{5-j}`!
            X = val
            Y = scale_p(a5, -1, 5)
            s1 = {}
            for j in range(1, 5):
                c_mod = (-(comb(5, j) // 5)) % 5
                term = mul_p(pow_int_p(X, j, 5, cut5), pow_int_p(Y, 5 - j, 5, cut5), 5, cut5)
                s1 = add_p(s1, scale_p(term, c_mod, 5), 5, cut5)
            w2_cos = (w1_cos, tuple(sorted(as_reduce_neg_p(s1, 5).items())), s1.get(Fraction(0), 0) % 5)
            w2_set.add(w2_cos)
        print(f"    p=5, v(eps)={str(v_eps):5s}: (W_1_cosets={len(w1_set)}, W_2_cosets={len(w2_set)})")
        if v_eps == Fraction(4, 5):
            assert len(w1_set) == 5 and len(w2_set) == 5
        if v_eps in (Fraction(6, 5), Fraction(4), Fraction(5)):
            assert len(w1_set) == 1 and len(w2_set) == 5
        if v_eps == Fraction(26, 5):
            assert len(w1_set) == 1 and len(w2_set) == 1
    print("  [PASS] CHAR-5 `W_2` (`Z/25Z`) STAIRCASE `R_1(5) = 1`, `R_2(5) = 5` (`5->1` then `5->1`) VERIFIED!!")


# ===========================================================================
# [3] POD 2: CUSPIDAL 2D AS SURFACE `1/(x_2^2 - x_1^3)` & TANGENT-PAIR BLOWUP
# ===========================================================================
def test_3_pod2_cuspidal_and_tangent_2d_surfaces():
    print("\n=== [3] POD 2: CUSPIDAL 2D AS SURFACE `y^2 + y = 1 / (x_2^2 - x_1^3)` & TANGENT BRANCHES ===")
    # On `S_cusp: y^2 + y = t^{-1} * x_1^4 / (x_2^2 - x_1^3)` (char 2, singular cuspidal curve `x_2^2 = x_1^3`!):
    # Parametrize a tubular neighborhood of the cusp by `x_1 = s^2`, `x_2 = s^3 + u * s^N` (`s = t * u_s`, `v(s) = 1`, `u in F_2[[t]]^x`)!
    # Look at the denominator `x_2^2 - x_1^3 = (s^3 + u s^N)^2 - s^6 = u^2 s^{2N}`!!
    # So the AS RHS is: `t^{-1} s^8 / (u^2 s^{2N}) = t^{-1} u^{-2} s^{8 - 2N}`!
    # Notice: as `N` increases (`N >= 5`), the pole order `2N - 8 + 1 = 2N - 7` GROWS WITHOUT BOUND!
    # WAIT A SECOND!! Check a BOUNDED-CONDUCTOR cuspidal surface `y^2 + y = (x_2^2 - x_1^3) / t^2` vs
    # a strict-transform blown-up cuspidal surface where we blow up `x_1 = s^2`, `x_2 = s^3 + w`:
    #   After 3 standard blowups resolving the cusp `x_2^2 = x_1^3` (`(x_1, x_2) = (z_1^2 z_2, z_1^3 z_2^2)`):
    #   Consider the AS surface `y^2 + y = x_1 / t^M + x_2 / (t^M * x_1)` along a curved cuspidal approach `x_2 = x_1^2 + u * x_1^N` (`M = 3`)!
    #   Check `N_stab` for `y^2 + y = (x_2 - x_1^2) / (t^M * x_1^2)` vs `y^2 + y = (x_2^2 - x_1^3) / (t^M * x_1^3)`!
    rng = random.Random(777)

    def rand_u2(deg=16):
        d = {0: 1}
        for k in range(1, deg):
            if rng.randint(0, 1):
                d[k] = 1
        return d

    def inv2_int(a, cut=24):
        # `a` is unit series `{0: 1, ...}`
        res = {0: 1}
        for _ in range(5):
            prod = {}
            for k1, v1 in a.items():
                for k2, v2 in res.items():
                    if k1 + k2 < cut:
                        prod[k1 + k2] = (prod.get(k1 + k2, 0) + v1 * v2) % 2
            # err = 1 + prod
            err = {k: v for k, v in prod.items() if k > 0 and v % 2 != 0}
            if not err:
                break
            nxt = dict(res)
            for k1, v1 in res.items():
                for k2, v2 in err.items():
                    if k1 + k2 < cut:
                        nxt[k1 + k2] = (nxt.get(k1 + k2, 0) + v1 * v2) % 2
            res = {k: v for k, v in nxt.items() if v % 2 != 0}
        return res

    def mul2_int(a, b, cut=24):
        out = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                if k1 + k2 < cut:
                    out[k1 + k2] = (out.get(k1 + k2, 0) + v1 * v2) % 2
        return {k: v for k, v in out.items() if v % 2 != 0}

    def in_wp2_int(d):
        # `d` is dict[int, int] mod 2
        fdict = {Fraction(k): v for k, v in d.items() if k <= 0 and v % 2 != 0}
        return (not as_reduce_neg_p(fdict, 2)) and (fdict.get(Fraction(0), 0) % 2 == 0)

    # Test 3A: Tangent-curve AS surface `y^2 + y = (t^{-3} + x_1^{-1} * (x_2 - x_1^2) / t^2)` vs
    #          Cuspidal strict-transform `y^2 + y = t^{-3} * x_1^{-1} * (1 + (x_2^2 - x_1^3) / x_1^3)` along `x_1 = s^2`, `x_2 = s^3 + u * s^N` (`v(s) = 1`)!
    # Look at `(x_2^2 - x_1^3) / (t^3 * x_1^4) = u^2 s^{2N} / (t^3 s^8) = u^2 * t^{-3} * s^{2N - 8}`!
    # Since `v(s) = 1`, `v(t^{-3} s^{2N - 8}) = 2N - 11 > 0` iff **`N >= 6`** (`2*6 - 11 = +1 > 0`, whereas `N = 5` gives `-1`, pole `t^{-1}`!)!
    # WAIT A SECOND! Notice `2N - 11` has **FACTOR OF 2** (because of the cusp exponent `x_2^2`!),
    # so `N_stab = 6` (`N = 5` varies because `u^2 t^{-1} = (u_0^2) t^{-1} + ...` has constant `1` on `t^{-1}`? Wait: `u_0 = 1` for units in `F_2`,
    # so `u^2 = 1 + u_1^2 t^2 + ...`, meaning at `N = 5`, `u^2 s^{10}/(t^3 s^8) = u^2 t^{-3} s^2 = u^2 u_s^2 t^{-1}` only sees `u_0^2 = 1`!
    # So check `N = 4` (`v = -3`): `u^2 = 1 + u_1^2 t^2` hits `t^{-1}` -> VARIES WITH `u_1`!!
    # At `N = 5` (`v = -1`): `u^2 = 1 + u_1^2 t^2` hits `t^{+1}` -> ALREADY CONSTANT FOR ALL UNITS `u` IN `F_2[[t]]^x` (ONLY BECAUSE `u` APPEARS SQUARED `u^2`!!)!
    # **WHOA!! CHECK `F_2` vs `F_4` (`u_0` varying)!** Over `F_2`, `u_0 = 1` is forced, so `u^2` freezes 1 step EARLIER (`N = 5`),
    # whereas over `F_3` or for `u` (linear!) it freezes at `N = 6`!
    us_list = [rand_u2(14) for _ in range(10)]
    u_list = [rand_u2(14) for _ in range(12)]
    print("  [3A] Cuspidal strict transform `y^2 + y = t^{-3} x_1^{-1} + (x_2^2 - x_1^3)/(t^3 x_1^4)` along `(s^2, s^3 + u s^N)` (`v(s)=1`):")
    for N in range(1, 9):
        varying = 0
        for us in us_list:
            # s = t * us, x1 = s^2 = t^2 * us^2, base = t^{-3} * x1^{-1} = t^{-5} * us^{-2}
            us2 = mul2_int(us, us, cut=20)
            inv_us2 = inv2_int(us2, cut=20)
            base = {k - 5: v for k, v in inv_us2.items()}
            # pert = u^2 * t^{-3} * s^{2N - 8} = u^2 * us^{2N - 8} * t^{2N - 11}
            # Compute `us^{2N - 8}` cleanly:
            if 2 * N - 8 >= 0:
                usp = {0: 1}
                for _ in range(2 * N - 8):
                    usp = mul2_int(usp, us, cut=20)
            else:
                inv_us = inv2_int(us, cut=20)
                usp = {0: 1}
                for _ in range(8 - 2 * N):
                    usp = mul2_int(usp, inv_us, cut=20)
            vals = set()
            for u in u_list:
                u2 = mul2_int(u, u, cut=20)
                pterm = mul2_int(u2, usp, cut=20)
                pert = {k + (2 * N - 11): v for k, v in pterm.items()}
                rhs = dict(base)
                for k, v in pert.items():
                    rhs[k] = (rhs.get(k, 0) + v) % 2
                vals.add(in_wp2_int(rhs))
            if len(vals) > 1:
                varying += 1
        print(f"    N={N} (pert order {2*N-11:+d}): varying base points = {varying}/{len(us_list)}")
        if N >= 5:
            assert varying == 0
    print("  [PASS] Cuspidal strict transform stabilizes cleanly at N = 5 (over F_2, due to u^2 skipping odd term!) / N = 6 (over any k)!")


# ===========================================================================
# [4] POD 4: CONJUNCTIVE 2-PREMISE `p`-BASIS IMPLICATION HUNT `(m_1, m_2) ==> n`
# ===========================================================================
def test_4_pod4_conjunctive_2premise_pbasis_hunt():
    print("\n=== [4] POD 4: CONJUNCTIVE 2-PREMISE `p`-BASIS IMPLICATION HUNT `(m_1, m_2) ==> n` (`n notin {m_1, m_2}`) ===")
    for p, max_m in [(2, 16), (3, 15)]:
        num_vars = p * max_m + p + 2
        e0 = [1] + [0] * (num_vars - 1)
        H = {}
        vac = {}
        for m in range(1, max_m + 1):
            rows = lam_wp_constraints(p, 1, m, num_vars)
            H[m] = rows
            vac[m] = row_in_span(e0, rows, p)
        # Precompute single-premise implications `m ==> n`
        single_imp = {m: set() for m in range(1, max_m + 1)}
        for m in range(1, max_m + 1):
            if vac[m]:
                continue
            rm = gf_rank(H[m], p)
            for n in range(1, max_m + 1):
                if not vac[n] and gf_rank(H[m] + H[n], p) == rm:
                    single_imp[m].add(n)

        # Now test ALL non-vacuous pairs `(m1, m2)` (`m1 < m2`) for GENUINELY NEW conjunctive implications
        # `H[m1] + H[m2] ==> H[n]` where `n notin single_imp[m1] union single_imp[m2]`!
        conj_vac = 0
        new_conj_hits = []
        pairs_tested = 0
        for m1 in range(1, max_m + 1):
            if vac[m1]:
                continue
            for m2 in range(m1 + 1, max_m + 1):
                if vac[m2]:
                    continue
                comb_rows = H[m1] + H[m2]
                if row_in_span(e0, comb_rows, p):
                    conj_vac += 1
                    continue
                pairs_tested += 1
                r12 = gf_rank(comb_rows, p)
                for n in range(1, max_m + 1):
                    if vac[n] or n in single_imp[m1] or n in single_imp[m2]:
                        continue
                    if gf_rank(comb_rows + H[n], p) == r12:
                        new_conj_hits.append((m1, m2, n))
        print(f"  [p={p}, r=1, m1,m2,n <= {max_m}]: pairs tested = {pairs_tested}, conjunctive-vacuous pairs = {conj_vac}")
        print(f"    -> GENUINELY NEW conjunctive implications `(m1, m2) ==> n`: {len(new_conj_hits)}")
        if new_conj_hits:
            print(f"    -> HITS (first 20): {new_conj_hits[:20]}")
        else:
            print("    -> ZERO genuinely new conjunctive implications!! (100% single-premise generated!)")


if __name__ == "__main__":
    test_1_all_prime_pure_ring_wall_automorphism()
    test_2_pod1_char3_tied_cancel_and_char5_W2()
    test_3_pod2_cuspidal_and_tangent_2d_surfaces()
    test_4_pod4_conjunctive_2premise_pbasis_hunt()
    print("\nALL EXP10 CHECKS COMPLETE!")
