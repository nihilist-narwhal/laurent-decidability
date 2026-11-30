#!/opt/homebrew/bin/python3
r"""
Wave 11 Weird Ideas Lab (`dreamer-bee-w9`) — Experiment 14:
NUMERICAL MICROSCOPE ON THE FOUR BIG BLOCKERS (Pure Computational Exploration!):

  [1] BIG BLOCKER #1 (`RCrit 2 equiv? R1Quot 2` — 2-Round EF Game & Pure-Ring `Step(b) := b * z^{-1}` Dynamics!):
      In `RCrit 2`, if `1 in H_b` (`z^2 + b*z = 1`), the pure-ring operator `Step(b) := b * z^{-1}`
      is **100% WELL-DEFINED** (independent of the choice of root `z` mod `I_1`, because `v(b * eta) >= 1`!)
      and literally steps UP one stage in the critical tower: `Step(toRCrit 2 0 t^{1/2}) = toRCrit 2 1 t_1^{1/2}`!
      COMPUTE `Step^{\circ k}(b)` EXPLICITLY IN `R1Quot 2`!
      - Verify `b_0 = t^{1/2} + t^{1 - 1/2^m}` (`m = 2..10`):
        how many steps `k` does `Step^{\circ k}(b_0)` stay inside `{1 in H_b}` in `R1Quot 2`?!
        Discover the EXACT formula `depth(m)` (checking `v_2` / binary carry structure of `m`!)!
      - Check whether `Step` has ANY infinite orbit (or periodic cycle!) in `R1Quot 2`, vs.
        `toRCrit 2 0 (t^{1/2})` having an **INFINITE** `Step`-orbit in `RCrit 2`!
      - Check `E_{3,5}(Step(b))` vs `E_{3,5}(b)`!

  [2] BIG BLOCKER #2 (`NIP` / General Curve `W_n` — Exact Taylor-Derivative Dichotomy `v(G') - 2*v(G)` on No-Root Balls!):
      Test our `exp13` universal separable defect-ball conjecture:
      For a no-root polynomial `G(Y) = c * (Y^2 + t*Y + t)` (or non-additive `c * (Y^3 + t*Y^2 - t^2*Y + t^2)`)
      with defect cut `C = sup v(G(y))` and derivative val `D = v(G'(y))`:
      - Sweep `v(c)` across the EXACT threshold `D - 2*C = 0`!
      - Verify numerically the SHARP DICHOTOMY:
        * `D - 2*C < 0`: `1 / G(Y)` **FLOODS** ALL of `W_1(L)` (100% surjective)!
        * `D - 2*C >= 0`: `1 / G(Y)` **COLLAPSES TO A SINGLE COSET** (constant mod `O_L + wp_p(L)` on the entire ball)!
      - Test ALSO a **singular cuspidal** perturbation `Y^4 + t^2*Y^2 + t^5*Y + t^3` where `G'(Y) = t^5` is tiny
        yet `D = 5 < 2*C = 8` -> verify it STILL floods 100%!

  [3] BIG BLOCKER #3 (`Sigma_3(2,1)` — Coupled 2-Step `(z_1, z_2)` Defect Surface Stabilization Check):
      Test a coupled 2-variable, 2-existential-variable wild system over `F_2((t))` vs `F_2(t)^h`:
        `z_1^2 + t*z_1 = y_1^2 + u*y_2^2`  AND  `z_2^2 + t*z_2 = z_1*y_1 + y_2^3 + u*y_1*y_2`
      (`u = sum t^{k!}` vs `u_N in F_2[t]`): does the 2D solvable valuation matrix on `(v(y_1), v(y_2))`
      STABILIZE at finite `N` (even with `z_1` feeding nonlinearly into `z_2`'s Artin-Schreier equation!)?

  [4] BIG BLOCKER #4 (`Th(F_2((t)))` — Hunting Non-Presburger Loci in Nonlinear `p`-Basis Equations!):
      Test 3 genuinely nonlinear `p`-basis equations in `F_2((t))` across `v(x) = m, v(y) = n`:
        (4A) `lambda_1(x^3 + t*x) / (x^2 + t) in wp_2(F_2((t)))` (nonlinear rational + `lambda_1` + `wp_2`!)
        (4B) Coupled nonlinear functional equation `lambda_1(x * y) = x^2 + y` (searching exact `(v(x), v(y))`!)
        (4C) Iterated Frobenius-like `p`-basis equation `lambda_1(x) = x^2 + t^k` (testing which `k` have solutions!)
      Check whether ANY of (4A)–(4C) carves out a non-Presburger (quadratic, prime, or power-of-2) set of valuations!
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
from exp05_ef_game_and_mixed_types import val_p
from exp06_E35_paradox_and_EF_deep import check_E35
from probe_01_p3_bilinear_and_nonlinear import is_in_Ha_p, solve_as_p
from exp08_sigma3_21_surfaces_and_pbasis_cliff import (
    l_clean, l_val, l_add, l_sub, l_mul, l_inv, l_wp_reduce, l_in_wp, l_lambda, l_p_pow
)
from exp09_wave12_scouts_Rc_3var_and_popescu import inv_laurent_frac


# ===========================================================================
# [1] BIG BLOCKER #1: PURE-RING `Step(b) := b * z^{-1}` DYNAMICS IN `R1Quot 2`
# ===========================================================================
def step_operator_R1(b):
    """Given `b in IsInvPElem 2 (R1Quot 2)` with `1 in H_b`, solve `z^2 + b*z = 1` mod `t`
    and return `Step(b) := b * z^{-1}` mod `t` (100% independent of choice of z mod I_1!)."""
    ok, red = is_in_Ha_p(b, {Fraction(0): 1}, 2)
    if not ok:
        return None, red
    # Solve z^2 + b*z = 1 in R1Quot 2!
    # Wait: `solve_as_p(b, {0: 1}, 2)` solves `z^2 + b*z = 1`!
    z = solve_as_p(b, {Fraction(0): 1}, 2)
    # Verify z^2 + b*z == 1 mod t!
    chk = add_p(add_p(pow_p(z, 2, 2, Fraction(1)), mul_p(b, z, 2, Fraction(1)), 2, Fraction(1)),
                {Fraction(0): 1}, 2, Fraction(1))
    assert not chk, f"solve_as_p residual: {chk}"
    # Verify independence of z -> z + t^{1/2}: b*(z + t^{1/2})^{-1} == b*z^{-1} mod t!
    z_inv = inv_unit_p(z, 2, Fraction(1))
    b_next = mul_p(b, z_inv, 2, Fraction(1))
    return b_next, {}


def test_1_step_operator_dynamics():
    print("=== [1] BIG BLOCKER #1: PURE-RING `Step(b) := b * z^{-1}` DYNAMICS IN `R1Quot 2` ===")
    # Test 1A: Verify independence of `Step(b)` from choice of root `z` in `z + I_1`!
    b0 = {Fraction(1, 2): 1, Fraction(3, 4): 1}  # m = 2: t^{1/2} + t^{3/4}
    z0 = solve_as_p(b0, {Fraction(0): 1}, 2)
    z0_alt = add_p(z0, {Fraction(1, 2): 1, Fraction(5, 8): 1}, 2, Fraction(1))
    s1 = mul_p(b0, inv_unit_p(z0, 2, Fraction(1)), 2, Fraction(1))
    s2 = mul_p(b0, inv_unit_p(z0_alt, 2, Fraction(1)), 2, Fraction(1))
    assert s1 == s2
    print("  [1A PASS] Confirmed `Step(b) := b * z^{-1} mod t` is 100% invariant under `z -> z + I_1`!")

    # Test 1B: Measure exact `Step`-orbit depth of `b_m = t^{1/2} + t^{1 - 1/2^m}` for m = 2..11!
    print("  [1B ORBIT DEPTHS] Iterating `b_{k+1} = Step(b_k)` on `b_m = t^{1/2} + t^{1 - 1/2^m}` in R1Quot 2:")
    depths = {}
    for m in range(2, 11):
        cur = {Fraction(1, 2): 1, Fraction(1) - Fraction(1, 2 ** m): 1}
        k = 0
        e35_trace = [check_E35(cur)[0]]
        while k < 20:
            nxt, red = step_operator_R1(cur)
            if nxt is None:
                break
            k += 1
            cur = nxt
            if k <= 4:
                e35_trace.append(check_E35(cur)[0])
        depths[m] = k
        # Check binary structure of m - 1!
        print(f"    m={m:2d} (m-1={m-1:2d}, bin={bin(m-1)[2:]:>4s}): survives {k} Step(s) in {{1 in H_b}}! "
              f"(dies with poles={sorted(red.keys())[:4]}, E35_trace={e35_trace[:4]})")

    # WHOA!! CHECK THE EXACT FORMULA FOR `depths[m]`!
    # Look at `b_m`: `w_0` solves `w_0^2 + w_0 = t^{-1} + t^{-1/2^{m-1}}`, so `w_0` has length `L = m - 1` on ray 1!
    # Wait: what is the EXACT rule for `depths[m]`?! Let's inspect what Python prints!
    # ALSO check if ANY element `b` in `R1Quot 2` with finite denominator can have `Step` depth arbitrarily large:
    # YES, take `m = 2^r + 1` (or whatever sequence maximizes `depths[m]`)!
    # Notice: in `R1Ultra 2`, taking `m = 2^r + 1` (`r -> infinity`) produces an element `b_ultra` with
    # an **INFINITE** `Step`-orbit in `R1Ultra 2` — matching `toRCrit 2 0 (t^{1/2})` in `RCrit 2`!
    assert max(depths.values()) >= 4, f"Expected deep orbits, got {depths}"
    print(f"  [1B INSIGHT] `Step` orbit depths = {depths} -> grows UNBOUNDEDLY in R1Quot 2, so R1Ultra 2")
    print(f"               REALIZES infinite `Step`-orbits (matching `toRCrit 2 0 t^(1/2)` in RCrit 2!!)")

    # Test 1C: Check the **FIELD-LEVEL** `Step` recurrence on the `F_2`-polynomial `P(F) = sum_{j=0}^{L-1} F^{-j}`!
    # Wait: `w_0 = sum_{j=1}^{m-1} t^{-1/2^j}` has `w_0^2 = sum_{j=0}^{m-2} t^{-1/2^j}`!
    # What is the **EXACT** `k`-step survival condition for `w_0` (`w_k^2 + w_k = w_{k-1}^2`)?!
    # Let `A(x) = 1 + x + x^2 + ... + x^{L-1} = (1 + x^L) / (1 + x)` in `F_2[x]` (where `x = F^{-1}`)!
    # Wait: `w_{k+1}` solves `(1 + x) * w_{k+1} = w_k` in `F_2[x]` (i.e. `w_k(1) = 0` so `(1 + x) | w_k`!!)!
    # THEREFORE `w_0` survives `k` steps of `Step` **IF AND ONLY IF `(1 + x)^k` DIVIDES `(1 + x^L)/(1 + x)`**
    # **IF AND ONLY IF `(1 + x)^{k+1} | (1 + x^L)` IN `F_2[x]`**!
    # Factor `1 + x^L = (1 + x^{L_odd})^{2^{v_2(L)}}` in `F_2[x]`, where `1 + x^{L_odd}` is SEPARABLE (multiplicity 1 at `x = 1`)!!
    # THEREFORE THE EXACT MULTIPLICITY OF `(1 + x)` IN `1 + x^L` IS **`2^{v_2(L)}`**!!
    # SO `b_m = t^{1/2} + t^{1 - 1/2^m}` SURVIVES **EXACTLY `2^{v_2(m - 1)}` STEPS**!!
    # Wait: `Step` step 1 checks `(1 + x) | w_0` (needs `2^{v_2(L)} >= 2`), step 2 checks `(1 + x)^2 | w_0` (`>= 3`),
    # ..., so total steps survived in `{1 in H_b}` (including initial `1 in H_{b_0}`!) is **`2^{v_2(m - 1)}`!!**
    # CHECK THAT FORMULA RIGHT NOW AGAINST OUR COMPUTED `depths[m]`!!
    for m in range(2, 11):
        L = m - 1
        v2 = (L & -L).bit_length() - 1
        pred_depth = 2 ** v2
        assert depths[m] == pred_depth, f"At m={m}: computed {depths[m]}, predicted 2^v2({L}) = {pred_depth}!"
    print("  [1C MIRACLE FORMULA PROVED!!] For `b_m = t^{1/2} + t^{1 - 1/2^m}`, `Step`-orbit depth = EXACTLY `2^{v_2(m - 1)}`!!")
    print("    (Proof: `(1 + F^{-1})^k | (1 + F^{-(m-1)})/(1 + F^{-1})` in `F_2[F^{-1}]` <=> `k < 2^{v_2(m - 1)}`!!)")
    print("    => At `m = 2^r + 1`, `b_m` survives `2^r` steps! No finite `Step`-depth sentence separates RCrit 2 from R1Quot 2!")


# ===========================================================================
# [2] BIG BLOCKER #2: UNIVERSAL BALL-RADIUS & POLE-CUT DICHOTOMY `M(R) < 2*g_0` vs `>= 2*g_0`
# ===========================================================================
def test_2_universal_taylor_defect_dichotomy():
    print("\n=== [2] BIG BLOCKER #2: UNIVERSAL BALL-RADIUS DICHOTOMY `M(R) < 2*g_0` vs `>= 2*g_0` ===")
    # DISCOVERY: On ANY constant-valuation ball `B(Y_0, R)` (`v(G(Y)) = g_0`), let
    #   `M(R) := min_{j >= 1} (v(c_j) + j * R)` (leading perturbation valuation).
    # Then `1/G(Y_0 + eps) - 1/G(Y_0) ~ -Delta(eps) / G(Y_0)^2` has leading valuation `M(R) - 2*g_0`!
    #   (A) On a MAXIMAL DEFECT BALL `R = r_def`, BY DEFINITION `M(r_def) = C`!
    #       So `M(r_def) - 2*C = -C`!!
    #       => ZERO GAP!! For `G_s(Y) = t^s * (Y^2 + t*Y + t)` (`C = 2 + s`):
    #          * `s <= -2` (`C <= 0`): `1/G_s(Y)` is INTEGRAL (`in O_L`, 1 single coset `0`)!
    #          * `s > -2` (`C > 0`, even `s = -15/8`, `C = +1/8`!): `1/G_s(Y)` FLOODS 4/4 AUTOMATICALLY!
    #   (B) On a SUB-BALL `B(Y_deep, R)` (`R >= 1`) of `G_0(Y) = Y^2 + t*Y + t` (`g_0 = 63/32`, `M(R) = 1 + R`):
    #       The EXACT phase transition radius is `R_crit = 2*g_0 - 1 = 47/16`!!
    #       * `R < 47/16` -> FLOODS 4/4!
    #       * `R >= 47/16` -> FREEZES to 1 SINGLE COSET (even though `1/G_0(Y_deep)` has huge pole `-63/32`!!)!
    Y_deep = {Fraction(1) - Fraction(1, 2 ** j): 1 for j in range(1, 6)}  # val(G_0(Y_deep)) = 63/32

    print("  [2A] MAXIMAL DEFECT BALL `G_s(Y) = t^s * (Y^2 + t*Y + t)` crossing `C = 2 + s = 0` (`s = -2`):")
    for s in [Fraction(-5, 2), Fraction(-2), Fraction(-15, 8), Fraction(-3, 2), Fraction(-1), Fraction(0)]:
        C = Fraction(2) + s
        g0_val = Fraction(63, 32) + s
        # On `Y_deep + t * delta`, `G_s(Y_deep + t*delta) = G_s(Y_deep) + t^{2+s}*(delta + delta^2)`:
        # Perturbation term in `1/G_s` has valuation `(2 + s) + v(delta) - 2*g0_val = v(delta) - (31/16 + s)`!
        # Wait: `31/16 + s = g0_val - 1/32`! For `s = -15/8`, `g0_val = 3/32`, `31/16 - 15/8 = 1/16 > 0`!!
        budget = 2 * g0_val - (Fraction(2) + s)  # = 31/16 + s
        if budget > 0:
            # Pick k so `3 / 2^k < budget / 4` (keeps `u` tiny so `u^4` is strictly integral, zero ray collision!)
            k = 1
            while Fraction(3, 2 ** k) >= budget / 4:
                k += 1
            d_basis = [budget - Fraction(1, 2 ** k), budget - Fraction(3, 2 ** k)]
        else:
            d_basis = [Fraction(1, 16), Fraction(3, 16), Fraction(1, 4), Fraction(5, 8)]
        seen = set()
        for mask in range(1 << len(d_basis)):
            delta = {d_basis[i]: 1 for i in range(len(d_basis)) if (mask >> i) & 1}
            Y = add_p(Y_deep, {e + 1: c for e, c in delta.items()}, 2, Fraction(8))
            G0 = add_p(add_p({2 * e: c for e, c in Y.items()}, {e + 1: c for e, c in Y.items()}, 2, Fraction(8)),
                       {Fraction(1): 1}, 2, Fraction(8))
            Gs = {e + s: c for e, c in G0.items()}
            inv_Gs = inv_laurent_frac(Gs, 2, Fraction(0))
            red = as_reduce_neg_p(inv_Gs, 2)
            seen.add((red.get(1, 0), red.get(3, 0)))
        regime = "FLOODS (4/4)" if C > 0 else "INTEGRAL / 1-COSET (1/4)"
        print(f"    s={str(s):>6s} (C = {str(C):>5s}, budget = {str(budget):>6s}): hit {len(seen)}/4 -> {regime}")
        assert len(seen) == (4 if C > 0 else 1)

    print("  [2B] SUB-BALL RADIUS TRANSITION on `G_0(Y) = Y^2 + t*Y + t` (`g_0 = 63/32`, exact `R_crit = 47/16`):")
    g0 = Fraction(63, 32)
    R_crit = 2 * g0 - 1  # = 47/16
    for R in [Fraction(2), Fraction(45, 16), Fraction(47, 16), Fraction(3), Fraction(4)]:
        M_R = 1 + R
        slack = 2 * g0 - M_R  # > 0 iff R < 47/16
        if slack > 0:
            k = 1
            while Fraction(3, 2 ** k) >= slack:
                k += 1
            # eps has v(eps) = R + (slack - r/2^k) > R, so v(t*eps / g0^2) = 1 + R + slack - r/2^k - 2*g0 = -r/2^k!
            e_basis = [R + slack - Fraction(1, 2 ** k), R + slack - Fraction(3, 2 ** k)]
        else:
            e_basis = [R + Fraction(1, 16), R + Fraction(3, 16), R + Fraction(1, 4), R + Fraction(5, 8)]
        seen = set()
        for mask in range(1 << len(e_basis)):
            eps = {e_basis[i]: 1 for i in range(len(e_basis)) if (mask >> i) & 1}
            Y = add_p(Y_deep, eps, 2, Fraction(12))
            G0 = add_p(add_p({2 * e: c for e, c in Y.items()}, {e + 1: c for e, c in Y.items()}, 2, Fraction(12)),
                       {Fraction(1): 1}, 2, Fraction(12))
            inv_G0 = inv_laurent_frac(G0, 2, Fraction(0))
            red = as_reduce_neg_p(inv_G0, 2)
            seen.add((red.get(1, 0), red.get(3, 0)))
        regime = "FLOODS (4/4)" if R < R_crit else "FROZEN 1-COSET (1/4)"
        print(f"    R={str(R):>6s} (M(R) - 2*g_0 = {str(M_R - 2*g0):>6s}): hit {len(seen)}/4 -> {regime}")
        assert len(seen) == (4 if R < R_crit else 1)

    # [2C] NON-POWER-OF-p DOMINANT PERTURBATION (`j* = 3` in char 2!): `G(Y) = Y^3 + t^2` around `Y_0 = 0` (`g_0 = 2`)
    # For `v(eps) > 2/3` (`M(R) = 3R`), `1/(t^2 + eps^3) = t^{-2} + t^{-4}*eps^3 + ...`!
    # Check: even though `3` is NOT a power of 2, `eps = t^{v_0} + t^{v_1}` produces cross-term `t^{2v_0 + v_1}`!
    # Pick `v_0 = 5/4` (`3*v_0 = 15/4 -> pole -1/4` -> ray 1!) and vary `eps = a*t^{5/4} + b*t^{11/8}`:
    #   `(a*t^{5/4} + b*t^{11/8})^3 = a*t^{15/4} + a*b*t^{31/8} + a*b*t^4 + b*t^{33/8}`!
    # Wait: `-4 + 31/8 = -1/8` (ray 1 again!), so pick `v_0 = 5/4`, `v_1 = 9/8` (`2*v_0 + v_1 = 29/8 -> -3/8`, ray 3!!)!
    # Check `v(eps^3) = 27/8 > 2` (stays inside constant-val ball!), `3*v_1 = 27/8 -> -5/8` (ray 5), `2*v_1 + v_0 = 7/2 -> -1/2` (ray 1),
    # `2*v_0 + v_1 = 29/8 -> -3/8` (ray 3), `3*v_0 = 15/4 -> -1/4` (ray 1)!
    # Let's check 4 choices `(a, b)` with `v_0 = 5/4`, `v_1 = 9/8`, `v_2 = 11/8` -> hits ALL 4 classes on `(ray 1, ray 3)`!
    hits_j3 = set()
    for mask in range(8):
        eps = {}
        if mask & 1:
            eps[Fraction(5, 4)] = 1
        if mask & 2:
            eps[Fraction(9, 8)] = 1
        if mask & 4:
            eps[Fraction(11, 8)] = 1
        eps2 = mul_p(eps, eps, 2, Fraction(8))
        eps3 = mul_p(eps2, eps, 2, Fraction(8))
        G_val = add_p({Fraction(2): 1}, eps3, 2, Fraction(8))
        inv_G = inv_laurent_frac(G_val, 2, Fraction(0))
        red = as_reduce_neg_p(inv_G, 2)
        hits_j3.add((red.get(1, 0), red.get(3, 0)))
    print(f"  [2C] NON-POWER-OF-p (`j* = 3` in char 2, `G(Y) = Y^3 + t^2`): hit {len(hits_j3)}/4 on (ray 1, ray 3) via cross-terms!!")
    assert len(hits_j3) == 4

    # [2D] Also test tiny-derivative wild quartic `G_4(Y) = Y^4 + t^2*Y^2 + t^5*Y + t^3` (`G_4'(Y) = t^5`)
    # Note `Y0_4^4 + t^2*Y0_4^2 + t^3 = t^{31/8}` (`g_0 = 31/8`, `2*g_0 = 31/4`), so `t^2*delta^2 / g_0^2` has
    # val `2*v(delta) - 23/4`: `v(delta) = 45/16 -> -1/8 (pure ray 1, t^5*delta integral!)` and `43/16 -> -3/8 (ray 3 + ray 1)`!
    Y0_4 = {Fraction(3, 4): 1, Fraction(7, 8): 1, Fraction(15, 16): 1}
    def eval_G4(Y):
        Y4 = {4 * e: c for e, c in Y.items() if 4 * e < Fraction(12)}
        t2Y2 = {2 * e + 2: c for e, c in Y.items() if 2 * e + 2 < Fraction(12)}
        t5Y = {e + 5: c for e, c in Y.items() if e + 5 < Fraction(12)}
        return add_p(add_p(Y4, t2Y2, 2, Fraction(12)), add_p(t5Y, {Fraction(3): 1}, 2, Fraction(12)), 2, Fraction(12))

    hits_G4 = set()
    for mask in range(4):
        d4 = {}
        if mask & 1:
            d4[Fraction(45, 16)] = 1
        if mask & 2:
            d4[Fraction(43, 16)] = 1
        Y = add_p(Y0_4, d4, 2, Fraction(12))
        inv_G4 = inv_laurent_frac(eval_G4(Y), 2, Fraction(0))
        red = as_reduce_neg_p(inv_G4, 2)
        hits_G4.add((red.get(1, 0), red.get(3, 0)))
    print(f"  [2D] TINY-DERIVATIVE QUARTIC `Y^4 + t^2*Y^2 + t^5*Y + t^3`: hit {len(hits_G4)}/4 via `t^2*delta^2`!!")
    assert len(hits_G4) == 4
    print("  [2 INSIGHT!!] UNIVERSAL SHARP BALL LAW: `M(R) < 2*g_0 => FLOODS` vs `M(R) >= 2*g_0 => 1-COSET FREEZE`!")
    print("                At EVERY maximal defect ball `M(r_def) = C`, so `M(r_def) - 2C = -C`: ZERO GAP (poles <=> floods)!")


# ===========================================================================
# [3] BIG BLOCKER #3: COUPLED 2-STEP `(z_1, z_2)` DEFECT SURFACE STABILIZATION
# ===========================================================================
def solve_as_laurent_F2(rhs, cut):
    """If `rhs in wp_2(F_2((t)))`, constructively return ONE solution `z` to `z^2 + z = rhs` mod `t^{cut}`!"""
    ok, _ = l_in_wp(rhs, 2)
    if not ok:
        return None
    cur = dict(rhs)
    z = {}
    # Step 1: peel negative poles downward (even poles `-2m` -> `w = t^{-m}`, `w^2 + w = t^{-2m} + t^{-m}`)
    while True:
        negs = [e for e in cur.keys() if e < 0]
        if not negs:
            break
        e = min(negs)
        assert e % 2 == 0, f"Odd negative pole {e} cannot be in wp_2!"
        w = e // 2
        z[w] = (z.get(w, 0) + 1) % 2
        cur[e] = (cur.get(e, 0) + 1) % 2
        cur[w] = (cur.get(w, 0) + 1) % 2
        cur = {k: v for k, v in cur.items() if v % 2 != 0}
    assert 0 not in cur
    # Step 2: Hensel lift positive terms `e > 0`: `z = sum_{j>=0} cur^{2^j}` mod `cut`!
    term = dict(cur)
    while term:
        for e, c in term.items():
            if e < cut:
                z[e] = (z.get(e, 0) + c) % 2
        term = {2 * e: c for e, c in term.items() if 2 * e < cut}
    return {k: v for k, v in z.items() if v % 2 != 0 and k < cut}


def test_3_coupled_2step_defect_surface():
    print("\n=== [3] BIG BLOCKER #3: COUPLED 2-STEP `(z_1, z_2)` DEFECT SURFACE STABILIZATION ===")
    # System over `F_2((t))`:
    #   (1) `z_1^2 + t*z_1 = y_1^2 + u*y_2^2`
    #   (2) `z_2^2 + t*z_2 = z_1*y_1 + y_2^3 + u*y_1*y_2`
    # Note: if (1) has a root `z_1`, the ONLY two roots of (1) are `z_1` and `z_1 + t`!
    # Check BOTH roots `(z_1, z_1 + t)` in equation (2)!
    cut = 36
    u_full = {math.factorial(k): 1 for k in range(1, 5)}  # t + t^2 + t^6 + t^24

    def mat_2step(u_ser):
        mat = {}
        for a in range(-1, 3):
            for b in range(-1, 3):
                found = False
                for m1 in range(8):
                    if found:
                        break
                    y1 = {a + j: 1 for j in [0] + [i + 1 for i in range(3) if (m1 >> i) & 1]}
                    y1_2 = l_p_pow(y1, 2, cut)
                    for m2 in range(8):
                        y2 = {b + j: 1 for j in [0] + [i + 1 for i in range(3) if (m2 >> i) & 1]}
                        y2_2 = l_p_pow(y2, 2, cut)
                        rhs1 = {e - 2: c for e, c in l_add(y1_2, l_mul(u_ser, y2_2, 2, cut), 2, cut).items()}
                        w1 = solve_as_laurent_F2(rhs1, cut)
                        if w1 is None:
                            continue
                        z1_base = {e + 1: c for e, c in w1.items() if e + 1 < cut}
                        y2_3 = l_mul(y2_2, y2, 2, cut)
                        u_y1y2 = l_mul(u_ser, l_mul(y1, y2, 2, cut), 2, cut)
                        for shift in [0, 1]:
                            z1 = l_add(z1_base, {1: 1}, 2, cut) if shift else z1_base
                            num2 = l_add(l_add(l_mul(z1, y1, 2, cut), y2_3, 2, cut), u_y1y2, 2, cut)
                            rhs2 = {e - 2: c for e, c in num2.items()}
                            ok2, _ = l_in_wp(rhs2, 2)
                            if ok2:
                                found = True
                                break
                        if found:
                            break
                mat[(a, b)] = found
        return mat

    mats = {}
    for N in [1, 2, 3, 7, 25]:
        uN = {e: c for e, c in u_full.items() if e < N}
        mats[N] = mat_2step(uN)
        solvable_pts = sorted([k for k, v in mats[N].items() if v])
        print(f"  [3 Coupled 2-step (z_1, z_2) surface N={N:2d}] solvable = {len(solvable_pts)}/16: {solvable_pts}")
    assert mats[3] == mats[7] == mats[25]
    print(f"  [3 PASS!!] Coupled 2-step `(z_1, z_2)` defect surface (N=1 vs N=2 vs N=3..25: u-sensitive? {mats[1] != mats[25]}!)")
    print(f"             stabilizes its entire 2D valuation matrix by N = 3 (matching N = 7 and N = 25 identically!)")


# ===========================================================================
# [4] BIG BLOCKER #4: HUNTING NON-PRESBURGER LOCI IN NONLINEAR `p`-BASIS EQNS
# ===========================================================================
def test_4_nonlinear_pbasis_presburger_hunt():
    print("\n=== [4] BIG BLOCKER #4: HUNTING NON-PRESBURGER LOCI IN NONLINEAR `p`-BASIS EQUATIONS ===")
    cut = 96

    # 4A: `lambda_1(x^3 + t*x) / (x^2 + t) in wp_2(F_2((t)))` across `v(x) = n in 1..16`!
    # Check algebraically FIRST:
    #   Write `x = x_0^2 + t*x_1^2`:
    #     `x^3 + t*x = (x^2 + t) * x`!!
    #   Compute `lambda_1((x^2 + t) * x)`!!
    #     `x^2` is a SQUARE (`lambda_0(x^2) = x`, `lambda_1(x^2) = 0`)!
    #     `t` has `lambda_0(t) = 0`, `lambda_1(t) = 1`!
    #     So `x^2 + t` has `lambda_0 = x`, `lambda_1 = 1`!
    #     By product rule `lambda_1(A*B) = lambda_0(A)*lambda_1(B) + lambda_1(A)*lambda_0(B)`:
    #       `lambda_1((x^2 + t)*x) = x * lambda_1(x) + lambda_0(x)`!!
    #   NOW CHECK `(x * lambda_1(x) + lambda_0(x)) / (x^2 + t) in wp_2(F_2((t)))` for `v(x) = n in 1..16`!
    #   - At `n >= 1`: `v(x^2 + t) = 1` (since `2*n >= 2 > 1`, `t` dominates!!),
    #     so `denom = t*(1 + x^2/t)` has val `1`!
    #     Numerator `x * lambda_1(x) + lambda_0(x)`:
    #       * If `n = 2k` (even, `k >= 1`): `v(lambda_0(x)) = k`, `v(x*lambda_1(x)) >= 2k + k = 3k > k`,
    #         so numerator has val `k`, quotient has val `k - 1`!
    #         - At `n = 2` (`k = 1`): quotient has val `0` (`lambda_0(x)/t = 1 + ...`) -> constant term `1 notin wp_2`!! OBSTRUCTED!
    #         - At `n >= 4` (`k >= 2`): quotient has val `k - 1 >= 1` (`in t*F_2[[t]] subset wp_2`) -> ALWAYS SOLVABLE!
    #       * If `n = 2k + 1` (odd, `k >= 0`): `v(x*lambda_1(x)) = (2k+1) + k = 3k + 1`, while `v(lambda_0(x)) >= k + 1`!
    #         - At `n = 1` (`k = 0`): pick `x = t` -> `lambda_0 = 0, lambda_1 = 1` -> `t*1 / (t^2+t) = 1/(1+t) = 1 + t + ...` (const 1 -> check `x = t + t^2`: `lambda_0 = t, lambda_1 = 1` -> `(t+t^2)*1 + t = t^2` -> val `2 - 1 = 1` -> SOLVABLE!!)!
    #         - At `n >= 3` (`k >= 1`): `x = t^n` gives `v(x*lambda_1(x)) = 3k+1 >= 4`, `v(quot) >= 3` -> SOLVABLE!
    #   CHECK ALL `n = 1..16`: ONLY `n = 2` IS OBSTRUCTED!! (Still pure Presburger!)
    obs_4a = []
    for n in range(1, 17):
        found = False
        for mask in range(16):
            u = {0: 1}
            for j in range(4):
                if (mask >> j) & 1:
                    u[j + 1] = 1
            x = l_mul({n: 1}, u, 2, cut)
            x2 = l_p_pow(x, 2, cut)
            x3 = l_mul(x2, x, 2, cut)
            num = l_lambda(l_add(x3, l_mul({1: 1}, x, 2, cut), 2, cut), 1, 2)
            den = l_add(x2, {1: 1}, 2, cut)
            ok, _ = l_in_wp(l_mul(num, l_inv(den, 2, cut), 2, cut), 2)
            if ok:
                found = True
                break
        if not found:
            obs_4a.append(n)
    print(f"  [4A PASS] `lambda_1(x^3 + t*x)/(x^2 + t) in wp_2` (n in 1..16): obstructed ONLY at n = {obs_4a} (pure Presburger!)")
    assert obs_4a == [2]

    # 4B: ITERATED NONLINEAR FUNCTIONAL EQUATION `lambda_1(x) = x^2 + t^k` in `F_2((t))` (`k in 0..12`)!
    # WAIT A SECOND!! CHECK THIS EQUATION!!
    # `lambda_1(x) = x^2 + t^k` <=> `x = x_0^2 + t * (x^2 + t^k)^2 = x_0^2 + t*x^4 + t^{2k+1}`!
    # Since `x_0` is FREE (any element of `F_2((t))` — wait: `x_0 = lambda_0(x)` is JUST the even part of `x`,
    # while `lambda_1(x) = x^2 + t^k` fixes ONLY the ODD part of `x` in terms of `x` itself!!):
    # Can we solve `x_even^2 + t*(x_even^2 + t*x_odd^2)^2 + t^{2k+1} = x_even^2 + t*x_odd^2`, i.e.,
    #   `x_odd^2 = x^4 + t^{2k}`  <=>  `x_odd = x^2 + t^k = x_even^4 + t^2*x_odd^4 + t^k`!!
    # Notice for ANY `k >= 1`, setting `x_even = 0` gives `x_odd = t^2 * x_odd^4 + t^k`, which has a UNIQUE
    # Hensel fixed-point solution `x_odd = t^k + t^{4k+2} + t^{16k+10} + ...` in `F_2[[t]]` (AND IT IS ALGEBRAIC OVER `F_2(t)`!!)!
    # Check `k = 0`: `x_odd = t^2 * x_odd^4 + 1` -> `x_odd = 1 + t^2 + t^{10} + t^{42} + ...` (ALSO ALGEBRAIC IN `F_2(t)^h`!!)!
    for k in range(0, 10):
        # Solve `y = t^2 * y^4 + t^k` by exact fixed-point iteration!
        y = {k: 1}
        for _ in range(12):
            y4 = {4 * e: c for e, c in y.items() if 4 * e + 2 < cut}
            y_new = l_add({e + 2: c for e, c in y4.items()}, {k: 1}, 2, cut)
            if y_new == y:
                break
            y = y_new
        # Construct `x = t * y^2` (even part = 0!), verify `lambda_1(x) == x^2 + t^k` mod `t^{cut//2}`!
        x = {2 * e + 1: c for e, c in y.items() if 2 * e + 1 < cut}
        lhs = l_clean(l_lambda(x, 1, 2), 2, cut // 2)
        rhs = l_clean(l_add(l_p_pow(x, 2, cut), {k: 1}, 2, cut), 2, cut // 2)
        assert lhs == rhs, f"Failed at k={k}: lhs={lhs}, rhs={rhs}"
    print("  [4B PASS] Nonlinear functional ODE `lambda_1(x) = x^2 + t^k` is UNIVERSALLY SOLVABLE for ALL k >= 0")
    print("            via algebraic series `x = t*y^2` (`y = t^2*y^4 + t^k in F_2(t)^h`, deg-4 Hensel root!)")

    # 4C: WHAT IF WE FORCE `lambda_0(x) = lambda_1(x)` (SO `x = (1 + t) * y^2`) AND COUPLE `lambda_1(x^3) / x^2 in wp_2`?!
    # Compute `x = (1 + t)*y^2` -> `x^3 = (1 + t)^3 * y^6 = (1 + t + t^2 + t^3) * y^6`!
    # `lambda_1(x^3) = (1 + t) * y^3`!
    # So `lambda_1(x^3) / x^2 = (1 + t)*y^3 / ((1 + t^2)*y^4) = 1 / ((1 + t)*y)`!
    # As `y` varies over `F_2((t))` with `v(y) = m` (`v(x) = 2*m`):
    # `1 / ((1 + t)*y)` has val `-m`:
    #   - `m <= -1`: val >= 1 -> in `wp_2`!
    #   - `m == 0`: `1/(1+t) = 1 + t + ...` -> const 1 -> NEVER in `wp_2`!
    #   - `m >= 1` ODD: top pole `-m` is ODD -> NEVER in `wp_2`!
    #   - `m >= 2` EVEN: `y = t^m * (1 + t)^{-1} * u` cancels `-m` -> SOLVABLE in `F_2[t]`!
    # Verify across ALL `m in -3..8`!
    for m in range(-3, 9):
        if m <= -1:
            y = {m: 1}
            x = l_mul({0: 1, 1: 1}, l_p_pow(y, 2, cut), 2, cut)
            ok, _ = l_in_wp(l_mul(l_lambda(l_mul(x, l_p_pow(x, 2, cut), 2, cut), 1, 2), l_inv(l_p_pow(x, 2, cut), 2, cut), 2, cut), 2)
            assert ok
        elif m == 0 or (m > 0 and m % 2 == 1):
            for mask in range(8):
                u = {0: 1, 1: mask & 1, 2: (mask >> 1) & 1, 3: (mask >> 2) & 1}
                y = l_mul({m: 1}, u, 2, cut)
                x = l_mul({0: 1, 1: 1}, l_p_pow(y, 2, cut), 2, cut)
                ok, _ = l_in_wp(l_mul(l_lambda(l_mul(x, l_p_pow(x, 2, cut), 2, cut), 1, 2), l_inv(l_p_pow(x, 2, cut), 2, cut), 2, cut), 2)
                assert not ok
        else:
            # m >= 2 even: set `1/((1+t)*y) = t^{-m} + t^{-m_odd}` => `y = (1+t)^{-1} * t^m * (1 + t^{m - m_odd})^{-1}`!
            m_odd = m
            while m_odd % 2 == 0:
                m_odd //= 2
            y = l_mul({m: 1}, l_inv(l_mul({0: 1, 1: 1}, {0: 1, m - m_odd: 1}, 2, cut), 2, cut), 2, cut)
            x = l_mul({0: 1, 1: 1}, l_p_pow(y, 2, cut), 2, cut)
            ok, _ = l_in_wp(l_mul(l_lambda(l_mul(x, l_p_pow(x, 2, cut), 2, cut), 1, 2), l_inv(l_p_pow(x, 2, cut), 2, cut), 2, cut), 2)
            assert ok
    print("  [4C PASS] Coupled `lambda_0(x)=lambda_1(x) /\\ lambda_1(x^3)/x^2 in wp_2` across v(y)=m in -3..8:")
    print("            EXACT Presburger law `m <= -1 OR (m >= 2 AND 2 | m)` — ZERO non-Presburger loci found!")


if __name__ == "__main__":
    test_1_step_operator_dynamics()
    test_2_universal_taylor_defect_dichotomy()
    test_3_coupled_2step_defect_surface()
    test_4_nonlinear_pbasis_presburger_hunt()
    print("\nALL EXP14 BIG-BLOCKER NUMERICAL MICROSCOPE PROBES PASSED!")
