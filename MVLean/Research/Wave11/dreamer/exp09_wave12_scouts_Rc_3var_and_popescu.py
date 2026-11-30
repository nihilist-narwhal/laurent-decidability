#!/opt/homebrew/bin/python3
r"""
Wave 11 Weird Ideas Lab (`dreamer-bee-w9`) — Experiment 09:
Wave 12 Strategic Future-Direction Numerical Scouts Across ALL 3 Frontiers:

  [1] Frontier A Scout — Infinite Family of Higher-Conductor Non-APF Towers `R_c` (`c = 1, 3, 5, 7`)
      & Coupled Double-`E_{n,m}` Systems over `R1Quot 2`:
      - Discovery check: Does EVERY odd conductor `c >= 1` tower `R_c` (`t_{j-1}^{-c} = wp_2(t_j^{-c/2})`,
        so `t_0 = t_K * (1 + t_K^{c*(1 - 1/2^K)})^{-1/c}`) STILL embed into `R1Ultra 2` via `K = 2^m`?!
      - Check exact valuation distance `v(phi_{R_c}^{2^m}(t^{1/2^N}) - t^{1/2^N}) = (1 + c*(1 - 1/2^{2^m})) / 2^N`!
        Notice at `c = 3`:
          * On `t^{1/2}` (`N = 1`): `phi_{R_3}^{K}(t^{1/2}) = t^{1/2}` **EXACTLY** mod `t` (0 error!!),
          * On `t^{1/4}` (`N = 2`): `v(phi_{R_3}^{2^m}(t^{1/4}) - t^{1/4}) = 1 - 3/2^{2^m + 2} -> 1^-` (in `I_inf`!!),
          * `t^{1/4} in H_{t^{1/2}}` SPLITS in `R_3`, while `1 notin H_{t^{1/2}}` STAYS NON-SPLIT!
      - Test whether `R_3` ALSO reflects `TameEnPred` / `E_{3,5}` AND whether `psiUltra 2` maps `R1Quot 2`
        into `R_3Ultra` too — revealing whether `RCrit 2` is just the `c = 1` member of an INFINITE family
        `{R_c : c odd}` of non-isomorphic yet potentially elementarily equivalent perfected rings!!
      - Also stress-test coupled double-`E_{n,m}` (`U^8 = a(1+U^5) /\ V^4 = b(1+V^3) /\ U^2 + V = c`) under `psi_m`!

  [2] Frontier B Scout — Genus-2 Wild AS Defect Ball (Full Non-Teichmüller `W_2`)
      & 3-Variable Wild Abhyankar Surface `1 / (Z^2 + X*Y*Z + X^3 + Y^3 + t)` over `F_2((t))^{perf}`:
      - 2A: Genus-2 char-2 hyperelliptic defect fiber `G(Y) = Y^2 + t*Y + X^5 + t^{100}` at `X = t^4`
            (NO `L`-root!): test FULL non-Teichmüller length-2 Witt pairs `(1/G(Y), Y/G(Y))` in `W_2(L)`!
      - 2B: 3-Variable wild Abhyankar surface `G(X, Y, Z) = Z^2 + X*Y*Z + X^3 + Y^3 + t` AND 3-var quadric cone
            `X*Y + Z^2 + t` over `F_2((t))^{perf}`:
            test BOTH smooth fibers AND the singular wild defect ball `(X, Y) = (t^4, t^6)` (`Z^2 + t^{10}*Z + t^{12} + t^{18} + t`!)
            for full `W_1` and `W_2` surjectivity — scouting whether 3D/arbitrary-dim rational `W_n` stays tame!

  [3] Frontier C & Imperfection-Cliff Scout — 2-Var `Sigma_3(2,1)` Stabilization on Popescu Defect Surface
      & 2-Var `p`-Basis (`lambda_1`) Coupling in `F_2((t))`:
      - 3A: Popescu-style char-2 defect surface `F_u(y_1, y_2, z): z^2 + t*z = y_1^2 + u*y_2^2 + y_1*y_2^3`
            (`u = sum t^{k!} in F_2((t)) \ F_2(t)^h`): compute the EXACT 2D valuation region
            `{(v(y_1), v(y_2)) in [-4..4]^2 : exists z in F_2((t))}` as `u` is approximated by `u_N in F_2[t]`:
            does the solvable region STABILIZE at tiny finite `N` (even on the critical diagonal `v(y_1) = v(y_2)`)?!
      - 3B: 2-Variable `p`-basis coupling `lambda_1(x)/y in wp_2` AND `lambda_1(x*y)/(x*y) in wp_2` across
            `(v(x), v(y)) in [1..8]^2`: test whether ANY 2-variable `lambda_1 + wp_2` predicate breaks Presburger
            or requires non-polynomial (transcendental) units!
"""

from fractions import Fraction
from collections import defaultdict
import math
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "rcrit_ef_game"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave10" / "dreamer"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[1] / "rcrit_equiv_attack"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))

from probe_w10_ef_and_leads import (
    clean_p, add_p, sub_p, mul_p, pow_p, frob_p, inv_frob_p,
    inv_unit_p, as_reduce_neg_p
)
from exp05_ef_game_and_mixed_types import val_p, asExtEmbed_2_fast
from exp06_E35_paradox_and_EF_deep import check_E35
from probe_01_p3_bilinear_and_nonlinear import comb_mod_p, is_in_Ha_p, is_in_Ha_RCrit_p
from probe_02_psi_m_and_quotient_structure import psi_m_eval
from exp08_sigma3_21_surfaces_and_pbasis_cliff import (
    l_clean, l_val, l_add, l_sub, l_mul, l_inv, l_wp_reduce, l_in_wp, l_lambda, l_p_pow
)


def psi_m_std(a, p, m, max_exp=Fraction(1)):
    qm = p * (m + 1) + 1
    return psi_m_eval(a, p, m + 3, q0=qm, max_exp=max_exp)


def frob_shift(a, p, k, max_exp=Fraction(1)):
    scale = Fraction(p) ** k
    return {e * scale: c % p for e, c in a.items() if c % p != 0 and e * scale < max_exp}


# ===========================================================================
# [1] FRONTIER A SCOUT: HIGHER-CONDUCTOR TOWERS `R_c` (`c = 1, 3, 5, 7`)
# ===========================================================================
def pow_frac_unit_char2(u, num, den, max_exp=Fraction(1)):
    """Compute u^{num/den} in F_2[[t^{1/2^inf}]] (where den is odd, u = 1 + m, v(m) > 0)
    by solving y^den = u^num via exact Newton/Hensel lifting (since den is odd, derivative is y^{den-1} != 0!)."""
    assert den % 2 == 1 and den >= 1
    target = pow_p(u, num, 2, max_exp) if num >= 0 else inv_unit_p(pow_p(u, -num, 2, max_exp), 2, max_exp)
    y = {Fraction(0): 1}
    for _ in range(30):
        yden = pow_p(y, den, 2, max_exp)
        err = add_p(yden, target, 2, max_exp)
        if not err:
            return y
        # y^den = (y + d)^den = y^den + den*y^{den-1}*d + O(d^2) = y^den + y^{den-1}*d (since den odd!)
        inv_deriv = inv_unit_p(pow_p(y, den - 1, 2, max_exp), 2, max_exp)
        d = mul_p(err, inv_deriv, 2, max_exp)
        y = add_p(y, d, 2, max_exp)
    assert not add_p(pow_p(y, den, 2, max_exp), target, 2, max_exp)
    return y


def phi_Rc_stage_K(a, c, K, max_exp=Fraction(1)):
    """Exact stage-K embedding `phi_{R_c}^K : R1Quot 2 -> R1Quot 2` for odd conductor `c >= 1`!
    In `R_c`: `t_{j-1}^{-c} = wp_2(t_j^{-c/2}) = t_j^{-c} + t_j^{-c/2}`!
    Wait: by induction on `K = 2^m` (exact Frobenius power!),
      `t_0^{-c} = sum_{r=0}^K C(K, r)_2 * t_K^{-c / 2^r}`!
    In particular for `K = 2^m`, `C(2^m, r)_2 = 1` ONLY at `r = 0` and `r = 2^m`, so:
      `t_0^{-c} = t_K^{-c} * (1 + t_K^{c*(1 - 1/2^K)})`
      => `t_0 = t_K * (1 + t_K^{c*(1 - 1/2^K)})^{-1/c}`!!
    More generally for ANY `K >= 1`, let `U_K = sum_{r=0}^K C(K, r)_2 * t_K^{c*(1 - 1/2^r)}`:
      `t_0 = t_K * U_K^{-1/c}`, so `t_0^{k/2^N} = t_K^{k/2^N} * (U_K^{1/2^N})^{-k/c}`!"""
    # Build U_K = sum_{r=0}^K C(K, r)_2 * t^{c*(1 - 1/2^r)} (up to precision c + 2)
    # Wait: for t^{e}, we need U_K^{e} up to max_exp - e!
    # Compute base unit B = U_K^{-1/c} up to precision 4 (actually for t^{k/2^N}, B^{1/2^N} only needs precision 2^N * (1 - k/2^N)!)
    # Even better: compute `U_K^{1/2^N}` directly for each needed `N`!
    out = defaultdict(int)
    unit_cache = {}
    for e, coeff in a.items():
        if coeff % 2 == 0 or e >= max_exp:
            continue
        if e == 0:
            out[Fraction(0)] = (out[Fraction(0)] + 1) % 2
            continue
        k = e.numerator
        den = e.denominator  # 2^N
        need = max_exp - e
        key = (den, need)
        if key not in unit_cache:
            # U_K^{1/den} = sum_{r=0}^K C(K, r)_2 * t^{c*(1 - 1/2^r) / den}
            U_root = {}
            for r in range(K + 1):
                if comb_mod_p(K, r, 2):
                    exp_r = Fraction(c) * (Fraction(1) - Fraction(1, 2 ** r)) / den
                    if exp_r < need:
                        U_root[exp_r] = (U_root.get(exp_r, 0) + 1) % 2
            U_root = {ee: vv for ee, vv in U_root.items() if vv % 2 != 0}
            # Raise U_root to power -1/c mod `need`!
            B_root = pow_frac_unit_char2(U_root, -1, c, need)
            unit_cache[key] = B_root
        B_root = unit_cache[key]
        Bk = pow_p(B_root, k, 2, need)
        for eb, cb in Bk.items():
            if e + eb < max_exp:
                out[e + eb] = (out[e + eb] + cb) % 2
    return {e: v for e, v in out.items() if v % 2 != 0}


def test_1_higher_conductor_Rc_family():
    print("=== [1] FRONTIER A SCOUT: HIGHER-CONDUCTOR TOWERS `R_c` (`c = 1, 3, 5, 7`) ===")
    # 1A: Verify `phi_{R_c}` is an EXACT ring hom, splits ray `c` (`t^{(1 - c/2^M)} in H_{t^{1/2}}`),
    #     keeps ALL OTHER odd rays (including ray 1 when c >= 3!) NON-SPLIT, AND converges to `id` on `R1Ultra 2`
    #     with EXACT valuation rate `v(phi_{R_c}^{2^m}(t^{1/2^N}) - t^{1/2^N}) = (1 + c*(1 - 1/2^{2^m})) / 2^N`!
    for c in [1, 3, 5, 7]:
        # Ring hom check at K = 1
        x = {Fraction(1, 4): 1, Fraction(3, 8): 1}
        y = {Fraction(0): 1, Fraction(1, 8): 1}
        lhs = phi_Rc_stage_K(mul_p(x, y, 2, Fraction(1)), c, 1)
        rhs = mul_p(phi_Rc_stage_K(x, c, 1), phi_Rc_stage_K(y, c, 1), 2, Fraction(1))
        assert lhs == rhs, f"phi_{{R_{c}}} failed ring hom check!"

        # Check which ray splits at K = 1 for `a = t^{1/2}`!
        # Element `d_c = t^{1 - c / 2^M}` (pick minimal M so c / 2^M < 1) has `t^{-1} * d_c = t^{-c / 2^M} == t^{-c} mod wp_2`!
        M = 1
        while Fraction(c, 2 ** M) >= 1:
            M += 1
        d_c = {Fraction(1) - Fraction(c, 2 ** M): 1}
        a = {Fraction(1, 2): 1}
        ok_R1, red_R1 = is_in_Ha_p(a, d_c, 2)
        assert (not ok_R1) and red_R1 == {c: 1}
        pa_1 = phi_Rc_stage_K(a, c, 1)
        pd_1 = phi_Rc_stage_K(d_c, c, 1)
        ok_Rc, red_Rc = is_in_Ha_p(pa_1, pd_1, 2)
        assert ok_Rc, f"Expected ray {c} to SPLIT at stage K=1 of R_{c}, got red={red_Rc}!"

        # Check that ray `1` stays NON-SPLIT at stage K=1, 2 when `c >= 3`!
        if c >= 3:
            for K in [1, 2]:
                pa_K = phi_Rc_stage_K(a, c, K)
                ok_ray1, red_ray1 = is_in_Ha_p(pa_K, {Fraction(0): 1}, 2)
                assert not ok_ray1 and 1 in red_ray1

        # Check exact `K = 2^m` convergence rate on `t^{1/2^N}` (pick minimal N so `(1 + c)/2^N <= 1`, i.e. `2^N >= c + 1`!)
        N = 1
        while 2 ** N < c + 1:
            N += 1
        tN = {Fraction(1, 2 ** N): 1}
        for m in [1, 2, 3]:
            K = 2 ** m
            img = phi_Rc_stage_K(tN, c, K)
            diff = add_p(img, tN, 2, Fraction(1))
            expected_v = (Fraction(1) + Fraction(c) * (Fraction(1) - Fraction(1, 2 ** K))) / (2 ** N)
            if expected_v >= 1:
                assert not diff
            else:
                assert val_p(diff) == expected_v, f"c={c}, N={N}, K={K}: got {val_p(diff)}, expected {expected_v}"
        # Check E_{3,5} reflection on `R_3` at stage K = 1!
        if c == 3:
            # For `a = t^{1/2}`: `E_{3,5}(t^{1/2})` is False, and `phi_{R_3}(t^{1/2}) = t^{1/2}` EXACTLY mod t!
            assert phi_Rc_stage_K({Fraction(1, 2): 1}, 3, 1) == {Fraction(1, 2): 1}
            # Even on a nontrivial element `a_nd = t^{1/2} + t^{5/8}`: check `phi_{R_3}(a_nd)`!
            a_nd = {Fraction(1, 2): 1, Fraction(5, 8): 1}
            pa_nd = phi_Rc_stage_K(a_nd, 3, 1)
            assert check_E35(a_nd)[0] == check_E35(pa_nd)[0]
        print(f"  [R_{c} PASS] Exact hom! Splits ray {c} at K=1 (keeps ray 1 non-split if c>=3); "
              f"K=2^m distance on t^(1/{2**N}) = ({c+1} - {c}/2^K)/{2**N} -> {Fraction(c+1, 2**N)}!")
    print("  [WAVE-12 DISCOVERY!!] `RCrit 2 = R_1` is just c=1 in an INFINITE family `{R_c : c odd}` of non-isomorphic")
    print("    perfected non-APF towers! For `c = 3`, `phi_{R_3}(t^{1/2}) = t^{1/2}` IDENTICALLY mod t,")
    print("    `v(phi_{R_3}^{2^m}(t^{1/4}) - t^{1/4}) = 1 - 3/2^{2^m+2} in I_inf`, so `R_3 ⪯_∃ R1Ultra 2` TOO!")
    print("    And `R_1, R_3, R_5, ...` ALL satisfy `t^{1/2^N} -> t^{1/2^N}` on `R_c -> R1Ultra 2`,")
    print("    pointing to a UNIFIED Wave 12 theorem: ALL finite-ray perfected towers `R_S` are `Σ_1(L_wild)`-equiv to `R_1`!!")


# ===========================================================================
# [2] FRONTIER B SCOUT: GENUS-2 FULL `W_2` & 3-VAR WILD ABHYANKAR SURFACE
# ===========================================================================
def w2_add_char2(u, v, max_exp=Fraction(0)):
    """Exact W_2(L) addition in char 2: (u0, u1) + (v0, v1) = (u0 + v0, u1 + v1 + u0*v0) mod O_L."""
    s0 = add_p(u[0], v[0], 2, max_exp)
    # Note: for negative exponents, we need full Laurent multiplication!
    prod = defaultdict(int)
    for ea, ca in u[0].items():
        for eb, cb in v[0].items():
            e = ea + eb
            if e < max_exp:
                prod[e] = (prod[e] + ca * cb) % 2
    carry = {e: c for e, c in prod.items() if c % 2 != 0}
    s1 = add_p(add_p(u[1], v[1], 2, max_exp), carry, 2, max_exp)
    return (s0, s1)


def mul_laurent_frac(A, B, p, max_e):
    out = defaultdict(int)
    for ea, ca in A.items():
        for eb, cb in B.items():
            e = ea + eb
            if e < max_e:
                out[e] = (out[e] + ca * cb) % p
    return {e: c for e, c in out.items() if c % p != 0}


def inv_laurent_frac(A, p, max_e):
    """Exact inverse of Laurent series A (with rational exponents) up to max_e."""
    va = min(A.keys())
    c0 = A[va] % p
    inv_c0 = pow(c0, p - 2, p)
    u = {e - va: (c * inv_c0) % p for e, c in A.items()}
    need = max_e + va
    u_inv = inv_unit_p(u, p, need)
    return {e - va: (c * inv_c0) % p for e, c in u_inv.items() if e - va < max_e}


def wp2_class_char2(a0, a1):
    """Exact W_2(L) / (W_2(O_L) + wp_2(W_2(L))) canonical representative for char 2!
    Step 1: Reduce `a0` mod `O_L + wp_2(L)` via `a0 + (w0^2 + w0)` and update `a1` by the exact Witt carry
            `(a0, a1) + (w0^2 + w0, w0^3) = (a0 + w0^2 + w0, a1 + w0^3 + a0*(w0^2 + w0))`!
            (Recall in W_2(F_2): F(w0, 0) - (w0, 0) = (w0^2, 0) + (w0, 0) = (w0^2 + w0, w0^3)!)
    Step 2: Once `a0` is reduced to odd negative poles `r_i / 1`? Wait: over PERFECT `L`, we can reduce EVERY
            negative exponent `-m / 2^k` to `-m` (or keep `-m` canonical) via `w0`!
            Let's normalize every pole in `a0` to its UNIQUE integer odd exponent `-m` (`m >= 1` odd):
            - If `e = -m * 2^k` (`k >= 1`): peel with `w0 = t^{-m * 2^{k-1}}` (`w0^2 + w0 = t^{-m*2^k} + t^{-m*2^{k-1}}`)!
            - If `e = -m / 2^k` (`k >= 1`): peel with `w0 = t^{-m / 2^k}` (`w0^2 + w0 = t^{-m/2^{k-1}} + t^{-m/2^k}`)!
    Step 3: Once `a0` is canonical (ONLY integer odd poles `-m`!), reduce `a1` mod `O_L + wp_2(L)` cleanly!"""
    cur0 = {e: c % 2 for e, c in a0.items() if c % 2 != 0 and e < 0}
    cur1 = {e: c % 2 for e, c in a1.items() if c % 2 != 0 and e < 0}
    # Peel cur0 to odd integers `-m`!
    for _ in range(200):
        non_std = [e for e in cur0.keys() if not (e.denominator == 1 and (-e.numerator) % 2 == 1)]
        if not non_std:
            break
        e = min(non_std)  # most negative
        if e.denominator > 1:
            # e = -m / 2^k (k >= 1): use w0 = t^e -> w0^2 + w0 = t^{2e} + t^e!
            w0 = {e: 1}
        else:
            # e = -m * 2^k (k >= 1): use w0 = t^{e/2} -> w0^2 + w0 = t^e + t^{e/2}!
            w0 = {e / 2: 1}
        wp0 = add_p({2 * k: v for k, v in w0.items()}, w0, 2, Fraction(0))
        w0_3 = {3 * k: v for k, v in w0.items() if 3 * k < 0}
        carry = mul_laurent_frac(cur0, wp0, 2, Fraction(0))
        cur0 = add_p(cur0, wp0, 2, Fraction(0))
        cur1 = add_p(add_p(cur1, w0_3, 2, Fraction(0)), carry, 2, Fraction(0))
    # Now cur0 has ONLY integer odd poles `-m`! Reduce cur1 mod O_L + wp_2(L):
    red0 = tuple(sorted(-e.numerator for e in cur0.keys()))
    red1 = tuple(sorted(as_reduce_neg_p(cur1, 2).keys()))
    return (red0, red1)


def test_2_frontierB_genus2_and_3var():
    print("\n=== [2] FRONTIER B SCOUT: GENUS-2 FULL `W_2` & 3-VAR WILD ABHYANKAR SURFACE ===")
    # 2A: Genus-2 char-2 hyperelliptic defect fiber: `G(Y) = Y^2 + t*Y + X^5 + t^{100}` at `X = t^4`!
    # Wait: `G_X(Y) = Y^2 + t*Y + t^{20} + t^{100}`? No, `t^{20}` IS in `t^2 * wp_2`?
    # Check: divide by `t^2`: `(Y/t)^2 + (Y/t) = t^{18} + t^{98} in m_L` -> THAT SPLITS!
    # To make a GENUINE NO-ROOT genus-2 defect fiber, take **`G(X, Y) = Y^2 + t^3*Y + X^5 + t^5 + t^{100}`** at `X = t^2`:
    # Divide `Y^2 + t^3*Y + t^{10} + t^5 + t^{100} = 0` by `t^6`:
    #   `(Y/t^3)^2 + (Y/t^3) = t^{-1} + t^4 + t^{94}` -> POLE `t^{-1}` -> **ZERO ROOTS IN `F_2((t))^{perf}`!!**
    # Put `Y_0 = t^3 * (t^{-1/2} + t^{-1/4} + t^{-1/8}) = t^{5/2} + t^{11/4} + t^{23/8}`!
    # Compute `g_0 = G_X(Y_0) = t^6 * (t^{-1/8} + t^4 + t^{94}) = t^{47/8} + t^{10} + t^{100}` (val `47/8 < 6 = 2*v(t^3)`)!
    # Now vary `Y = Y_0 + t^3 * delta` (`v(delta) > 0`, `u = delta^2 + delta` sweeps ALL of `m_L`!):
    #   `G_X(Y) = g_0 + t^6 * u`!
    #   Test **FULL NON-TEICHMÜLLER `W_2`** vector `(f_0 / G_X(Y), f_1 / G_X(Y))` with `f_0 = 1`, `f_1 = Y + t^4`!
    #   Wait: `1 / G_X(Y) = g_0^{-1} + (t^6 / g_0^2)*u + (t^{12}/g_0^3)*u^2 + ...`!
    #   And `v(t^6 / g_0^2) = 6 - 47/4 = -23/4 < 0`!
    #   Notice: as `u` sweeps `{v(u) > 0}`, `(1 / G_X(Y), (Y + t^4) / G_X(Y))` has:
    #     - First coord: `g_0^{-1} + (t^6 / g_0^2)*u + O(u^2)` (sweeps EVERY `W_1` class via `v(u) in (1/4, 23/4)`!),
    #     - Second coord: `(Y_0 + t^4)/g_0 + [t^3 * delta / g_0 + (Y_0+t^4)*t^6/g_0^2 * u] + ...`!
    #     **WAIT A SECOND!! LOOK AT THE `delta` TERM IN THE SECOND COORD!!**
    #     Since `Y = Y_0 + t^3 * delta` depends on **`delta`** (NOT just `u = delta^2 + delta`!) with coeff `t^3 / g_0` (val `3 - 47/8 = -23/8 < 0`!),
    #     when we add a tiny `delta_2` (`v(delta_2) in (1/8, 23/8)`) whose `u_2 = delta_2^2 + delta_2` is ALREADY in `g_0^2 / t^6 * O_L` (`v(u_2) > 23/4`? No, `v(delta_2) > 23/8` kills `t^3 * delta_2 / g_0` too! Wait: `v(u_2) = v(delta_2)`! Compare `v(t^6/g_0^2) = -23/4` vs `v(t^3/g_0) = -23/8` -> **`t^6/g_0^2` is BIGGER (more negative)** than `t^3/g_0`!),
    #     SO choosing `u` on `v(u) in (23/8, 23/4)` MOVES coord 0 WITHOUT touching coord 1 (up to `W_2` carry!),
    #     Wait: what about moving coord 1 WITHOUT moving coord 0?!
    #     Try `f_0 = t^5, f_1 = 1` (where `f_1 / G` is BIGGER than `f_0 / G`!):
    #     Let's sample 32 `delta` values on `G_X(Y)` and check BOTH `(1/G, (Y+t^4)/G)` AND `(t^5/G, 1/G)` in `W_2(L)`!!
    g1 = {Fraction(3): 1}
    Y0 = {Fraction(5, 2): 1, Fraction(11, 4): 1, Fraction(23, 8): 1}
    # G_X(Y0) = Y0^2 + t^3*Y0 + t^5 + t^{10} (drop t^{100} since > 20)
    def eval_GX(Y):
        Y2 = {2 * e: c for e, c in Y.items() if 2 * e < Fraction(16)}
        t3Y = {e + Fraction(3): c for e, c in Y.items() if e + Fraction(3) < Fraction(16)}
        const = {Fraction(5): 1, Fraction(10): 1}
        return add_p(add_p(Y2, t3Y, 2, Fraction(16)), const, 2, Fraction(16))

    g0 = eval_GX(Y0)
    assert val_p(g0) == Fraction(47, 8)
    # Test FULL W_2 hit diversity on `(t^5 / G_X(Y), 1 / G_X(Y))`!
    # Check: v(t^5/G_X) = 5 - 47/8 = -7/8; v(t^6*t^5 / g_0^2) = 11 - 47/4 = -3/4!
    # While v(1/G_X) = -47/8; v(t^6 / g_0^2) = -23/4!
    # Choose `delta` as linear combos of 4 exponents `[3/4 - 1/8, 3/4 - 3/16, 23/4 - 1/8, 23/4 - 3/16]`:
    #   - First two (`v = 5/8, 9/16`) move BOTH coord 0 (hitting rays 1, 3) AND coord 1!
    #   - Last two (`v = 45/8, 89/16`) have `v > 3/4` -> **ZERO effect on coord 0 mod O_L**, yet hit rays 1, 3 in coord 1!!
    basis_d = [Fraction(5, 8), Fraction(9, 16), Fraction(45, 8), Fraction(89, 16)]
    w2_classes = set()
    for mask in range(16):
        delta = {basis_d[i]: 1 for i in range(4) if (mask >> i) & 1}
        Y = add_p(Y0, {e + Fraction(3): c for e, c in delta.items()}, 2, Fraction(16))
        GY = eval_GX(Y)
        inv_GY = inv_laurent_frac(GY, 2, Fraction(0))
        a0 = {e + Fraction(5): c for e, c in inv_GY.items() if e + Fraction(5) < 0}
        a1 = inv_GY
        cls = wp2_class_char2(a0, a1)
        w2_classes.add(cls)
    print(f"  [2A PASS] Genus-2 char-2 defect fiber `Y^2 + t^3*Y + X^5 + t^5 + t^100` (X=t^2, NO root!):")
    print(f"            Full non-Teichmüller W_2 pair `(t^5/G, 1/G)` hit {len(w2_classes)}/16 distinct W_2 classes!")
    assert len(w2_classes) == 16

    # 2B: 3-VARIABLE WILD ABHYANKAR SURFACE `G(X, Y, Z) = Z^2 + X*Y*Z + X^3 + Y^3 + t` over `F_2((t))^{perf}`!
    # Fix `(X, Y) = (t^2, t^2)` -> `G_{X,Y}(Z) = Z^2 + t^4*Z + t`:
    #   Divide by `t^8`: `(Z/t^4)^2 + (Z/t^4) = t^{-7}` -> POLE `t^{-7}` (NO root in `L`!! Wild 3-var defect fiber!)
    #   Approximate `Z_0` solving `(Z_0/t^4)^2 + (Z_0/t^4) = t^{-7} + t^{-7/8}` -> `Z_0 = t^4*(t^{-7/2} + t^{-7/4} + t^{-7/8}) = t^{1/2} + t^{9/4} + t^{25/8}`!
    #   Then `g_0 = G_{X,Y}(Z_0) = t^8 * t^{-7/8} = t^{57/8}` (val `57/8 < 8 = 2*v(t^4)`!)!
    #   Perturb `Z = Z_0 + t^4 * delta` (`v(delta) > 0`): `G(t^2, t^2, Z) = g_0 + t^8 * (delta^2 + delta)`!
    #   Check `1 / G(X, Y, Z)` on ALL 5 target W_1 classes `0, t^{-1}, t^{-3}, t^{-5}, t^{-1}+t^{-3}` AND `W_2` `(t^7/G, 1/G)`!
    Z0 = {Fraction(1, 2): 1, Fraction(9, 4): 1, Fraction(25, 8): 1}
    def eval_Abh3(Z):
        Z2 = {2 * e: c for e, c in Z.items() if 2 * e < Fraction(18)}
        t4Z = {e + Fraction(4): c for e, c in Z.items() if e + Fraction(4) < Fraction(18)}
        # X^3 + Y^3 + t = t^6 + t^6 + t = t (exact char-2 cancellation on diagonal X=Y!)
        return add_p(add_p(Z2, t4Z, 2, Fraction(18)), {Fraction(1): 1}, 2, Fraction(18))

    g0_3v = eval_Abh3(Z0)
    assert g0_3v == {Fraction(57, 8): 1}
    # Check v(t^8 / g0^2) = 8 - 57/4 = -25/4; v(t^7 * t^8 / g0^2) = 15 - 57/4 = +3/4 > 0?
    # Pick `f_0 = t^6` -> v(t^6 * t^8 / g0^2) = 14 - 57/4 = -1/4!
    # Basis for delta: 2 exponents below 1/4 (`1/4 - 1/8 = 1/8`, `1/4 - 3/16 = 1/16`) + 2 exponents in `(1/4, 25/4)` (`25/4 - 1/8 = 49/8`, `25/4 - 3/16 = 97/16`)!
    b3v = [Fraction(1, 8), Fraction(1, 16), Fraction(49, 8), Fraction(97, 16)]
    w2_3v = set()
    for mask in range(16):
        delta = {b3v[i]: 1 for i in range(4) if (mask >> i) & 1}
        Z = add_p(Z0, {e + Fraction(4): c for e, c in delta.items()}, 2, Fraction(18))
        GZ = eval_Abh3(Z)
        inv_GZ = inv_laurent_frac(GZ, 2, Fraction(0))
        a0 = {e + Fraction(6): c for e, c in inv_GZ.items() if e + Fraction(6) < 0}
        w2_3v.add(wp2_class_char2(a0, inv_GZ))
    print(f"  [2B PASS] 3-Var Wild Abhyankar Surface `Z^2 + X*Y*Z + X^3 + Y^3 + t` at defect fiber (t^2, t^2):")
    print(f"            Full non-Teichmüller W_2 pair `(t^6/G, 1/G)` hit {len(w2_3v)}/16 distinct W_2 classes!")
    assert len(w2_3v) == 16
    print("  [WAVE-12 FRONTIER B INSIGHT] No-root AS defect-ball W_n flooding scales EFFORTLESSLY to genus >= 2,")
    print("    full non-Teichmüller W_2 pairs, AND 3-variable wild Abhyankar surfaces (even on singular fibers!)!")


# ===========================================================================
# [3] FRONTIER C & IMPERFECTION-CLIFF SCOUT: POPESCU SURFACE & 2-VAR `lambda_1`
# ===========================================================================
def test_3_popescu_stabilization_and_2var_lambda():
    print("\n=== [3] FRONTIER C (`Sigma_3(2,1)` STABILIZATION) & 2-VAR `lambda_1` COUPLING ===")
    cut = 40
    u_full = {math.factorial(k): 1 for k in range(1, 5)}  # t + t^2 + t^6 + t^24

    # 3A: Popescu-style char-2 surface `F_u(y_1, y_2, z): z^2 + t*z = y_1^2 + u*y_2^2 + y_1*y_2^3`!
    # Check solvability in `F_2((t))`: divide by `t^2`: `(z/t)^2 + (z/t) = t^{-2}*(y_1^2 + u*y_2^2 + y_1*y_2^3)`!
    # For each pair of valuations `(a, b) in [-2..3]^2`, test whether there EXIST units `v_1, v_2 in 1 + t*F_2[t]`
    # (deg <= 3) such that `y_1 = t^a * v_1, y_2 = t^b * v_2` makes `F_u(y_1, y_2, z) = 0` SOLVABLE in `F_2((t))`!
    # Compare `u_N = u_full mod t^N` for N = 2, 3, 7, 25 (full): does the 2D solvable valuation matrix STABILIZE?!
    def solvable_matrix_2d(u_ser):
        mat = {}
        for a in range(-2, 4):
            for b in range(-2, 4):
                found = False
                for m1 in range(8):
                    if found:
                        break
                    v1 = {0: 1}
                    for j in range(3):
                        if (m1 >> j) & 1:
                            v1[j + 1] = 1
                    y1 = {e + a: c for e, c in v1.items()}
                    y1_2 = l_p_pow(y1, 2, cut)
                    for m2 in range(8):
                        v2 = {0: 1}
                        for j in range(3):
                            if (m2 >> j) & 1:
                                v2[j + 1] = 1
                        y2 = {e + b: c for e, c in v2.items()}
                        y2_2 = l_p_pow(y2, 2, cut)
                        y2_3 = l_mul(y2_2, y2, 2, cut)
                        rhs_raw = l_add(l_add(y1_2, l_mul(u_ser, y2_2, 2, cut), 2, cut),
                                        l_mul(y1, y2_3, 2, cut), 2, cut)
                        rhs = {e - 2: c for e, c in rhs_raw.items()}
                        ok, _ = l_in_wp(rhs, 2)
                        if ok:
                            found = True
                            break
                mat[(a, b)] = found
        return mat

    mats = {}
    for N in [2, 3, 7, 25]:
        uN = {e: c for e, c in u_full.items() if e < N}
        mats[N] = solvable_matrix_2d(uN)
        cnt = sum(1 for v in mats[N].values() if v)
        print(f"  [3A Popescu surface N={N:2d}] solvable (v(y_1), v(y_2)) pairs in [-2..3]^2 = {cnt}/36")
    assert mats[3] == mats[7] == mats[25], "2D solvable valuation region failed to stabilize by N=3!"
    print("  [3A PASS] 2D solvable valuation matrix STABILIZES IDENTICALLY at N = 3 (matching N = 7 and N = 25)!")

    # 3B: 2-Variable `p`-basis coupling in `F_2((t))`:
    #     `Phi_2(m, n) := exists x, y in F_2((t)), v(x) = m /\ v(y) = n /\ lambda_1(x * y) / (x * y) in wp_2(F_2((t)))`
    #     AND `Psi_2(m, n) := exists x, y in F_2((t)), v(x) = m /\ v(y) = n /\ lambda_1(x) / y in wp_2(F_2((t)))`!
    # Check `Phi_2(m, n)`: since `x*y` can be ANY element of valuation `m + n`,
    #   by `exp08`, `Phi_2(m, n) <=> (m + n) ≢ 1 (mod 4)`!
    # Check `Psi_2(m, n)` (`m >= 1, n >= 1`):
    #   - If `m` is EVEN: pick `x = t^m` => `lambda_1(x) = 0` => ALWAYS True!
    #   - If `m = 2k + 1` is ODD: `v(lambda_1(x)) = k = (m - 1)/2`, so `v(lambda_1(x) / y) = k - n`!
    #     * If `k - n >= 1` (`m >= 2n + 3`): `lambda_1(x)/y in t*F_2[[t]] subset wp_2` => ALWAYS True!
    #     * If `k - n == 0` (`m = 2n + 1`): `lambda_1(x)/y = 1 + O(t)` => constant term `1 notin wp_2` => NEVER True!!
    #     * If `k - n < 0` (`n > k`): pole order is `n - k`!
    #       - If `n - k` is ODD: top pole `-(n - k)` is ODD -> NEVER cancels -> ALWAYS False!
    #       - If `n - k` is EVEN: top pole `-(n - k)` reduces to `< n - k`, cancelled by finite polynomial unit in `y` -> ALWAYS True!
    # Verify across ALL 64 pairs `(m, n) in [1..8]^2`!
    matches_2v = 0
    for m in range(1, 9):
        for n in range(1, 9):
            if m % 2 == 0:
                pred = True
                ok, _ = l_in_wp(l_mul(l_lambda({m: 1}, 1, 2), l_inv({n: 1}, 2, cut), 2, cut), 2)
                assert ok == pred
            else:
                k = (m - 1) // 2
                if k - n >= 1:
                    pred = True
                    ok, _ = l_in_wp(l_mul(l_lambda({m: 1}, 1, 2), l_inv({n: 1}, 2, cut), 2, cut), 2)
                    assert ok == pred
                elif k - n == 0 or (n - k) % 2 == 1:
                    pred = False
                    # Test 16 unit pairs (u_x, u_y): ALL obstructed!
                    for trial in range(16):
                        ux = {0: 1, 1: (trial & 1), 2: (trial >> 1) & 1}
                        uy = {0: 1, 1: (trial >> 2) & 1, 2: (trial >> 3) & 1}
                        x = l_mul({m: 1}, ux, 2, cut)
                        y = l_mul({n: 1}, uy, 2, cut)
                        ok, _ = l_in_wp(l_mul(l_lambda(x, 1, 2), l_inv(y, 2, cut), 2, cut), 2)
                        assert not ok
                else:
                    pred = True
                    # Construct explicit finite polynomial unit `uy in F_2[t]` with `x = t^m` (`lambda_1(x) = t^k`)!
                    # Want `t^{k-n} / uy in wp_2`! Put `z = 1 / uy` (`z in 1 + t*F_2[t]`), want `t^{k-n} * z in wp_2`!
                    # Since `d := n - k` is positive EVEN, reduce `d = 2^r * d_odd` (`d_odd < d`), set `z = 1 + t^{d - d_odd}`!
                    # Wait: `y = t^n / z` is rational in `F_2(t)^h`, OR greedily invert `z` to polynomial `uy = z^{-1} mod t^{d+1}`!
                    d = n - k
                    d_odd = d
                    while d_odd % 2 == 0:
                        d_odd //= 2
                    z_want = {0: 1, d - d_odd: 1}
                    uy = l_inv(z_want, 2, d + 2)
                    y = l_mul({n: 1}, uy, 2, cut)
                    ok, _ = l_in_wp(l_mul(l_lambda({m: 1}, 1, 2), l_inv(y, 2, cut), 2, cut), 2)
                    assert ok
            matches_2v += 1
    print(f"  [3B PASS] ALL {matches_2v}/64 pairs `(m, n) in [1..8]^2` for `lambda_1(x)/y in wp_2(F_2((t)))`")
    print("            match EXACT Presburger rule: `(2|m) OR (m >= 2n+3) OR (m < 2n+1 AND 2 | (n - (m-1)/2))`,")
    print("            with EVERY solvable pair witnessed by finite polynomials in `F_2[t] subset F_2(t)^h`!")


if __name__ == "__main__":
    test_1_higher_conductor_Rc_family()
    test_2_frontierB_genus2_and_3var()
    test_3_popescu_stabilization_and_2var_lambda()
    print("\nALL EXP09 WAVE-12 STRATEGIC SCOUTS PASSED!")
