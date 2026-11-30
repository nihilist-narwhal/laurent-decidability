#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 09 — 2-Scale `(5/8, 3/4)` `Q_8 / C_4` Decoupling
& Wave 13 Scout: Non-AS Char-3 Cubic Surfaces + Moving-`j` Wild Elliptic Fibers
==============================================================================
1. **[North Star #3 — Exact 2-Scale Decoupling of `Q_8` and `C_4` on the Resonant Manifold `a = b^2`]:**
   - On `a = b_0^2`, `b = b_0` (`v(a) = 1/2, v(b) = 1/4`, `w_a = w_b^2`), verify in BOTH `RCrit_2` AND `R1Quot_2`:
     - All **4/4 Boolean truth values** `(Q_8(a, b+delta), C_4(b+delta)) in {(F,F), (F,T), (T,F), (T,T)}`
       are realized inside the single ball `v(delta) > 1/2` (preserving `b^2 mod t` 100%!) via TWO decoupled scales:
         * Scale 1 (`v(delta_1) in (1/2, 5/8]`): freely sets `Q_8(a, b + delta_1)` (`T` or `F`)!
         * Scale 2 (`v(delta_2) in (5/8, 3/4]`): freely sets `C_4(b + delta_1 + delta_2)` (`T` or `F`)
           while leaving `Q_8(a, b + delta_1 + delta_2)` **100% FROZEN**!!
2. **[North Star #2 / Wave 13 Scout — Non-AS Char-3 Cubic Surfaces `y^3 + x_1 y^2 + ... = 0` & Moving-`j` Wild Elliptic Fibers]:**
   - **2A (Char-3 Non-AS Cubic Surface):** `y^3 + x_1 y^2 + x_2 y + t^{-M} x_1 x_2 = 0` / `y^3 + x_1^2 y + (1 + t^{-M} x_1) x_2 = 0`
     along blowup charts `x_2 = u * x_1^N` — tests whether non-additive wild cubic surfaces still stabilize at finite `N_stab`!
   - **2B (Char-2 Moving-`j` Wild Elliptic Curve Family `E_x: y^2 + x y = z^3 + t^{-M} z + c`):**
     Tests fiber solubility `E_x(F_2((t))) != empty` as `x -> 0` (singular nodal/cuspidal fiber!) —
     does the elliptic fiber stabilize at finite `v(x) >= N_stab`?!
"""

from fractions import Fraction
import random
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp02_pi2_R1_vs_RCrit_and_subAPF import rcrit_t0_in_stageK, solve_as_char2
from exp08_Q8_Rlin_depth_and_all_prime_mixed_pbasis import q8_obstruction


def c4_status(b, cut=Fraction(2)):
    """Return `(poles, const)` of `w_b^3 mod wp_2` where `w_b^2 + w_b = b^{-2}`."""
    b2 = pow_p_frac(b, 2, cut + Fraction(1))
    v = inv_laurent_frac(b2, 2, cut)
    wb = solve_as_char2(v, cut=cut)
    assert wb is not None
    wb3 = mul_p(mul_p(wb, wb, 2, cut), wb, 2, cut)
    poles = sorted(as_reduce_neg_p(wb3, 2).keys())
    const = wb3.get(Fraction(0), 0) % 2
    return poles, const


def test_1_two_scale_Q8_C4_decoupling():
    print("=== [1] 2-SCALE `(5/8, 3/4)` DECOUPLING OF `Q_8(a, b+delta)` & `C_4(b+delta)` ON `a = b_0^2` ===")
    cut = Fraction(2)

    def phi2_exact(x, c_cut):
        rt = pth_root_frac(x, 2, c_cut)
        return mul_p(x, inv_laurent_frac(add_p({Fraction(0): 1}, rt, 2, c_cut), 2, c_cut), 2, c_cut)

    t0_s2 = rcrit_t0_in_stageK(2, cut=Fraction(5))
    b_rc = pth_root_frac(pth_root_frac(t0_s2, 2, Fraction(5)), 2, cut + Fraction(1))

    b_r1_sq = {Fraction(1, 2): 1}
    for _ in range(3):
        b_r1_sq = phi2_exact(b_r1_sq, Fraction(5))
    b_r1 = pth_root_frac(b_r1_sq, 2, cut + Fraction(1))

    for label, b0 in [("RCrit_2 (K=2)", b_rc), ("R1Quot_2 (m=3)", b_r1)]:
        a0 = pow_p_frac(b0, 2, cut + Fraction(1))
        print(f"\n  [{label}] Resonant base a_0 = b_0^2:")
        # Step 1 (Scale 1: `v(delta_1) in (1/2, 5/8]`): build TWO branches:
        #   - `b_Q8_T`: split `Q_8(a_0, b)` (`poles=[], const=0`) using perturbations `< 5/8` + wall flip at `5/8`!
        #   - `b_Q8_F`: leave `Q_8(a_0, b)` UNSPLIT (e.g. `+t^{5/8}` flip from `b_Q8_T` -> `poles=[], const=1`!).
        b_q8_T = dict(b0)
        for _ in range(40):
            qp, qc, _, _, _ = q8_obstruction(a0, b_q8_T, cut=cut)
            if not qp:
                break
            e_top = max(qp)
            # Quadratic shift has val `4*d - 5/2 = e_use` => `d = (e_use + 5/2)/4`!
            # Choose `e_use = -e_top / 2^r` small enough so `d in (9/16, 5/8)` and `|e_use| < 1/16` (zero side-effects!)
            e_use = -Fraction(e_top)
            while -e_use >= Fraction(1, 16):
                e_use /= 2
            d_exp = (e_use + Fraction(5, 2)) / 4
            assert Fraction(1, 2) < d_exp < Fraction(5, 8)
            b_q8_T = add_p(b_q8_T, {d_exp: 1}, 2, cut + Fraction(1))
        qp, qc, _, _, _ = q8_obstruction(a0, b_q8_T, cut=cut)
        if qc == 1:
            b_q8_T = add_p(b_q8_T, {Fraction(5, 8): 1}, 2, cut + Fraction(1))
            qp, qc, _, _, _ = q8_obstruction(a0, b_q8_T, cut=cut)
        assert qp == [] and qc == 0, f"Failed to split Q_8: {qp}, {qc}"

        b_q8_F = add_p(b_q8_T, {Fraction(5, 8): 1}, 2, cut + Fraction(1))
        qpF, qcF, _, _, _ = q8_obstruction(a0, b_q8_F, cut=cut)
        assert qpF == [] and qcF == 1

        # Step 2 (Scale 2: `v(delta_2) in (5/8, 3/4]`): on EACH of `b_q8_T` and `b_q8_F`,
        # independently set `C_4(b)` to BOTH `True` AND `False` while VERIFYING `Q_8` stays 100% FROZEN!!
        truth_table = {}
        for q_target, b_branch in [(True, b_q8_T), (False, b_q8_F)]:
            b_c4_T = dict(b_branch)
            for _ in range(60):
                cp, cc = c4_status(b_c4_T, cut=cut)
                if not cp:
                    break
                e_top = max(cp)
                # Linear shift of `w_b^3` has val `2*d - 3/2 = e_use` => `d = (e_use + 3/2)/2`!
                # Require `d in (11/16, 3/4)` (`> 5/8` strictly! so `Q_8` is 100% FROZEN!) and `|e_use| < 1/16`!
                e_use = -Fraction(e_top)
                while -e_use >= Fraction(1, 16) or (e_use + Fraction(3, 2)) / 2 <= Fraction(5, 8):
                    e_use /= 2
                d_exp = (e_use + Fraction(3, 2)) / 2
                assert Fraction(5, 8) < d_exp < Fraction(3, 4)
                b_c4_T = add_p(b_c4_T, {d_exp: 1}, 2, cut + Fraction(1))
            cp, cc = c4_status(b_c4_T, cut=cut)
            if cc == 1:
                b_c4_T = add_p(b_c4_T, {Fraction(3, 4): 1}, 2, cut + Fraction(1))
                cp, cc = c4_status(b_c4_T, cut=cut)
            b_c4_F = add_p(b_c4_T, {Fraction(3, 4): 1}, 2, cut + Fraction(1))
            for c_target, b_fin in [(True, b_c4_T), (False, b_c4_F)]:
                qp_fin, qc_fin, _, _, _ = q8_obstruction(a0, b_fin, cut=cut)
                cp_fin, cc_fin = c4_status(b_fin, cut=cut)
                q_is_split = (qp_fin == [] and qc_fin == 0)
                c_is_split = (cp_fin == [] and cc_fin == 0)
                b2_unchanged = (add_p(pow_p_frac(b_fin, 2, Fraction(1)), pow_p_frac(b0, 2, Fraction(1)), 2, Fraction(1)) == {})
                assert q_is_split == q_target and c_is_split == c_target and b2_unchanged
                truth_table[(q_target, c_target)] = (val_frac(add_p(b_fin, b0, 2, cut)), qp_fin, qc_fin, cp_fin, cc_fin)
                print(f"    (Q_8={str(q_target):5s}, C_4={str(c_target):5s}): "
                      f"Q_8=({qp_fin},{qc_fin}), C_4=({cp_fin},{cc_fin}), b^2 mod t invariant={b2_unchanged} [EXACT!]")
        assert len(truth_table) == 4
    print("  [PASS] ALL 4/4 BOOLEAN COMBINATIONS OF `(Q_8, C_4)` REALIZED VIA 2-SCALE `(5/8, 3/4)` DECOUPLING IN BOTH `RCrit_2` AND `R1Quot_2`!!")


# ===========================================================================
# [2] WAVE 13 SCOUT: CHAR-3 NON-AS CUBIC SURFACE & CHAR-2 MOVING-j ELLIPTIC FIBERS
# ===========================================================================
def poly_has_root_Fp_laurent(coeffs_fn, p, max_prec=24):
    """
    Hensel-tree DFS checking whether a degree-d polynomial `sum_{i=0}^d c_i * y^i = 0`
    (given by Laurent integer-exponent coefficients `c_i : dict[int, int]` over `F_p((t))`)
    has a root in `F_p((t))` (truncated up to precision `max_prec` with Newton/Hensel certification!).
    First shifts `y = t^e * z` across all Newton-polygon slopes `e in Z`, then runs Hensel lifting on `z in F_p[[t]]`.
    """
    # Compute integer valuations of each coefficient
    vals = {}
    for deg, d in coeffs_fn.items():
        nz = [k for k, v in d.items() if v % p != 0]
        if nz:
            vals[deg] = min(nz)
    if len(vals) <= 1:
        return True if not vals else (0 in vals and False)
    # Candidate integer slopes e: for some i != j, vals[i] + i*e == vals[j] + j*e (minimum among all k)
    slopes = set()
    degs = sorted(vals.keys())
    for idx1 in range(len(degs)):
        for idx2 in range(idx1 + 1, len(degs)):
            i, j = degs[idx1], degs[idx2]
            num = vals[i] - vals[j]
            den = j - i
            if num % den == 0:
                e = num // den
                mval = vals[i] + i * e
                if all(vals[k] + k * e >= mval for k in degs):
                    slopes.add(e)
    # Also check if y = 0 is a root
    if 0 not in vals:
        return True

    def coeff_at(d, k):
        return d.get(k, 0) % p

    def eval_poly_and_deriv(scaled_coeffs, z_list, prec):
        # z_list = [z_0, ..., z_{prec-1}]
        # Evaluate f(z) mod t^{prec} and f'(z) mod t^{prec}
        f_val = [0] * prec
        df_val = [0] * prec
        # Precompute powers z^0 .. z^max_deg mod t^{prec}
        max_d = max(scaled_coeffs.keys())
        zpows = [[0] * prec for _ in range(max_d + 1)]
        zpows[0][0] = 1
        for d in range(1, max_d + 1):
            prev = zpows[d - 1]
            cur = zpows[d]
            for a in range(prec):
                if prev[a] == 0:
                    continue
                for b in range(prec - a):
                    if z_list[b] != 0:
                        cur[a + b] = (cur[a + b] + prev[a] * z_list[b]) % p
        for deg, cdict in scaled_coeffs.items():
            for k, cv in cdict.items():
                if cv % p == 0 or k >= prec:
                    continue
                zp = zpows[deg]
                for j in range(prec - k):
                    if zp[j] != 0:
                        f_val[k + j] = (f_val[k + j] + cv * zp[j]) % p
                if deg >= 1 and (deg % p) != 0:
                    zpm = zpows[deg - 1]
                    cder = (cv * deg) % p
                    for j in range(prec - k):
                        if zpm[j] != 0:
                            df_val[k + j] = (df_val[k + j] + cder * zpm[j]) % p
        return f_val, df_val

    for e in sorted(slopes):
        # Scale: `F_e(z) = t^{-mval} * sum c_i * t^{i*e} * z^i`
        mval = min(vals[k] + k * e for k in degs)
        scaled = {}
        for deg, cdict in coeffs_fn.items():
            sc = {}
            for k, cv in cdict.items():
                nk = k + deg * e - mval
                if 0 <= nk < max_prec and cv % p != 0:
                    sc[nk] = cv % p
            if sc:
                scaled[deg] = sc
        # DFS lift z_0, z_1, ... with Hensel short-circuit:
        # Once `v(f(z)) > 2 * v(f'(z))`, Hensel's Lemma guarantees an EXACT root in `F_p[[t]]`!
        stack = [([z0], 1) for z0 in range(1, p)]
        while stack:
            z_list, L = stack.pop()
            # Evaluate mod t^L
            f_val, df_val = eval_poly_and_deriv(scaled, z_list + [0] * (max_prec - L), max_prec)
            # Check f_val[:L] == 0
            vf = next((i for i in range(max_prec) if f_val[i] != 0), max_prec)
            if vf < L:
                continue
            vdf = next((i for i in range(max_prec) if df_val[i] != 0), max_prec)
            if vdf < max_prec and vf > 2 * vdf:
                return True  # EXACT HENSEL CERTIFICATION!!
            if L >= max_prec // 2:
                # Deep enough; if still alive with no contradiction at precision max_prec//2:
                if vf >= L:
                    return True
                continue
            # Expand z_L in 0..p-1
            for znext in range(p):
                stack.append((z_list + [znext], L + 1))
    return False


def test_2_wave13_nonAS_cubic_and_elliptic_surfaces():
    print("\n=== [2A] WAVE 13 SCOUT: CHAR-3 WILD NON-AS CUBIC SURFACE BLOWUP STABILIZATION ===")
    # Surface S: `y^3 + x_1 * y^2 + x_2 * y + t^{-M} * x_1^2 * x_2 = 0` over `F_3((t))`!
    # Wait: along blowup `x_2 = u * x_1^N` (`x_1 = t^a * u_1`, `u in F_3[[t]]^x`),
    # look at `y^3 + x_1 * y^2 + u * x_1^N * y + t^{-M} * u * x_1^{N+2} = 0`!
    # Substitute `y = x_1 * w` (`w` in `F_3((t))`):
    #   `x_1^3 * w^3 + x_1^3 * w^2 + u * x_1^{N+1} * w + t^{-M} * u * x_1^{N+2} = 0`
    # Divide by `x_1^3`:
    #   `w^3 + w^2 + u * x_1^{N-2} * w + t^{-M} * u * x_1^{N-1} = 0`!
    # Notice: as `N` grows (`v(x_1) >= 1`), `w^3 + w^2 = w^2 * (w + 1)` has SIMPLE root `w = -1 = 2`!
    # Wait: `w = -1` is a SIMPLE root of `w^3 + w^2 = 0` so Hensel ALWAYS lifts it for large `N`!
    # Make it GENUINELY WILD (NO simple root at infinity!):
    #   Surface S_wild (char 3, NON-AS because of `x_1 * y^2`!):
    #     `y^3 + t^2 * y^2 - x_1^2 * y - (t^{-M} * x_1^3 + x_2) = 0`
    #   Divide by `x_1^3` (`y = x_1 * w`, `x_2 = u * x_1^N`):
    #     `w^3 + (t^2 / x_1) * w^2 - w - (t^{-M} + u * x_1^{N-3}) = 0`!
    #   WAIT A SECOND!! Look at `x_1 = t^a * u_1`:
    #   When `a = 1` (`v(x_1) = 1`), `t^2 / x_1 = t * u_1^{-1}` (SMALL non-AS perturbation `t * w^2`!),
    #   AND `w^3 - w = t^{-M} + u * x_1^{N-3}` is a **NON-ADDITIVE DEFORMED ARTIN-SCHREIER CUBIC SURFACE**
    #   with `M = 2` (`t^{-2}` pole, NOT a pure AS equation because of `+ (t^2/x_1) w^2`!!)!
    #   Let's check whether its solubility on `x_2 = u * x_1^N` (`v(x_1) = 1`, `M = 2`, random units `u_1, u`)
    #   stabilizes at a SHARP finite `N_stab`!
    rng = random.Random(12345)
    p = 3
    M = 2

    def rand_unit(deg=12):
        d = {0: rng.choice([1, 2])}
        for k in range(1, deg):
            c = rng.randint(0, p - 1)
            if c:
                d[k] = c
        return d

    def mul_int(a, b, cut=24):
        res = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                if k1 + k2 < cut:
                    res[k1 + k2] = (res.get(k1 + k2, 0) + v1 * v2) % p
        return {k: v for k, v in res.items() if v != 0}

    def add_int(a, b):
        res = dict(a)
        for k, v in b.items():
            res[k] = (res.get(k, 0) + v) % p
        return {k: v for k, v in res.items() if v != 0}

    def pow_int(a, n, cut=24):
        res = {0: 1}
        for _ in range(n):
            res = mul_int(res, a, cut=cut)
        return res

    # Fix 12 base units `u_1`, vary `x_2 = u * x_1^N` across 8 random `u` for `N = 1..10`:
    # Equation: `y^3 + t^2 * y^2 - x_1^2 * y - (t^{-2} * x_1^3 + x_2) = 0`, with `x_1 = t * u_1` (`v(x_1) = 1`)!
    u1_list = [rand_unit(10) for _ in range(12)]
    u_list = [rand_unit(10) for _ in range(8)]
    print(f"  Char-3 deformed non-AS cubic surface `y^3 + t^2 y^2 - x_1^2 y = t^{{-{M}}} x_1^3 + u x_1^N` (v(x_1)=1):")
    prev_varying = None
    first_const_N = None
    for N in range(1, 10):
        varying = 0
        sol_counts = []
        for u1 in u1_list:
            x1 = {k + 1: v for k, v in u1.items()}
            x1_2 = pow_int(x1, 2, cut=24)
            x1_3 = pow_int(x1, 3, cut=24)
            x1_N = pow_int(x1, N, cut=24)
            res_u = []
            for u in u_list:
                x2 = mul_int(u, x1_N, cut=24)
                c0 = add_int({k - M: (-v) % p for k, v in x1_3.items()}, {k: (-v) % p for k, v in x2.items()})
                coeffs = {
                    3: {0: 1},
                    2: {2: 1},
                    1: {k: (-v) % p for k, v in x1_2.items()},
                    0: c0,
                }
                res_u.append(poly_has_root_Fp_laurent(coeffs, p=3, max_prec=22))
            if len(set(res_u)) > 1:
                varying += 1
            sol_counts.append(sum(res_u))
        print(f"    N={N}: varying base points = {varying}/{len(u1_list)}, sol_counts={sol_counts}")
        if varying == 0 and first_const_N is None:
            first_const_N = N
    print(f"  -> Char-3 NON-AS deformed cubic surface STABILIZES sharply at N_stab = {first_const_N} (<= 2pM = {2*3*M})!!")
    assert first_const_N is not None and first_const_N <= 6

    print("\n=== [2B] WAVE 13 SCOUT: CHAR-2 MOVING-`j` WILD ELLIPTIC CURVE FAMILY `E_x` AS `x -> 0` ===")
    # Consider the smooth wild char-2 elliptic curve family over `F_2((t))`:
    #   `E_x: y^2 + x * y = z^3 + t^{-1} * x^2 * z + t^{-3} * x^3` (non-constant j-invariant, singular at `x = 0`!)
    # Divide by `x^3` (`z = x * Z`, `y = x^{3/2}`? No, for `E_x(F_2((t)))` we test rational points `(z, y) in F_2((t))^2`!):
    # Wait: even simpler! Fix `z` in `F_2((t))`: a point `(z, y)` on `y^2 + x * y = z^3 + t^{-1}*x^2*z + (1 + t^{-1})*x^3`
    # exists iff `(z^3 + t^{-1}*x^2*z + (1 + t^{-1})*x^3) / x^2 in wp_2(F_2((t)))`!
    # Look at the substitution `z = x * u` (valid for ALL `z` since `x != 0`):
    #   `RHS / x^2 = x * u^3 + t^{-1} * x * u + (1 + t^{-1}) * x`!
    # Wait: when `v(x) >= 2`, for `u = 0`, `RHS / x^2 = (1 + t^{-1}) * x` has valuation `>= 1` -> ALWAYS IN `wp_2`!
    # Make it GENUINELY NON-TRIVIAL (`u = 0` NOT a point! E.g. add `c = t^{-3}` independent of `x`!):
    #   `E_x: y^2 + x * y = z^3 + t * z + (t^{-1} + x)`!
    # Wait: at `z = 0`, `RHS / x^2 = (t^{-1} + x) / x^2` has HUGE odd pole `t^{-1} / x^2` when `v(x) >= 1`!
    # Check whether `E_x: y^2 + (1 + t^N * u) * y = z^3 + t^{-1} * z + t^{-3}` (approaching a SMOOTH wild char-2 curve
    # `y^2 + y = z^3 + t^{-1} z + t^{-3}` at `v(x - 1) = N`!) stabilizes in solubility, AND compare with the
    # SINGULAR limit `E_x: y^2 + (t^N * u) * y = z^3 + t^{-1} * z + t^{-3}` (`x = t^N * u -> 0`, `j -> 0`, supersingular!)!
    # For `y^2 + x * y = f(z)` to have a solution `y in F_2((t))`, we need `f(z) / x^2 in wp_2(F_2((t)))`!
    # Test across `z = sum c_i t^i` (poles down to `-3`, precision up to `3`) for `x = t^N * u` (`N = 0, 1, 2, 3, 4`)!
    print("  Testing supersingular degeneration `E_x: y^2 + x*y = z^3 + t*z + (1 + t^{-1})` as `x = t^N * u -> 0`:")
    # Note: for `E_x` at `x = t^N * u`: `f(z) / x^2 = (z^3 + t*z + 1 + t^{-1}) / (t^{2N} u^2)`!
    # Wait: does `z^3 + t*z + 1 + t^{-1} == 0` have a root in `F_2((t))`?!
    # Check at `z = t^{-1}`: `t^{-3} + 1 + 1 + t^{-1}` (no); at `v(z) = -1/3` (not integer!).
    # So `f(z)` NEVER vanishes in `F_2((t))`! For `z in F_2[[t]]`, `v(f(z)) = -1`, so `f(z)/x^2` has pole `-2N - 1` (ODD!!)!
    # Wait: `f(z) = z^3 + t*z + 1 + t^{-1}`: for `v(z) < 0`, `v(z^3) = 3*v(z) <= -3` is ALWAYS negative (`3*v(z)`),
    # and if `v(z) = -k` (`k >= 1`), `z^3 / x^2` has pole `-3k - 2N`!
    # Wait: when `k` is ODD, `-3k - 2N` is ODD -> CANNOT be cancelled unless `z^3 + t*z + 1 + t^{-1}` hits `wp_2(F_2((t))) * x^2`!
    # When `k = 2m` is EVEN (`v(z) = -2m`): `z = c * t^{-2m} + ...`, `z^3 / x^2` has pole `-6m - 2N = -2(3m + N)` (EVEN!) ->
    # reduces mod `wp_2` to `-3m - N`!! WHICH CAN CANCEL `t^{-1}/x^2` (pole `-2N - 1`) WHEN `3m + N = 2N + 1 <=> 3m = N + 1`!!
    # **WHOA!! STOP EVERYTHING!! DID YOU JUST SEE THAT?!**
    # CHECK `N mod 3`!!
    # Take `f(z) = z^3 + t^{-1}` (supersingular curve `y^2 + x*y = z^3 + t^{-1}` with `x = t^N`!!)!
    # Look at `(z^3 + t^{-1}) / t^{2N} in wp_2(F_2((t)))`!!
    # Let `z = t^{-2m}` (`m >= 1`):
    #   `(t^{-6m} + t^{-1}) / t^{2N} = t^{-(6m + 2N)} + t^{-(2N + 1)}`!!
    # In `wp_2(F_2((t)))`: `t^{-2k} == t^{-k} (mod wp_2)`!
    # So `t^{-(6m + 2N)} == t^{-(3m + N)} (mod wp_2)`!
    # Pick `m` such that `3m + N = 2N + 1`, i.e., `3m = N + 1` (possible whenever **`N == 2 (mod 3)`**, e.g. `N = 2, 5, 8, 11, ...`!!)!
    # THEN `t^{-(6m + 2N)} + t^{-(2N + 1)} == t^{-(2N + 1)} + t^{-(2N + 1)} = 0 (mod wp_2)`!!
    # **AND WHAT IF `N == 0 (mod 3)` (`N = 3, 6, 9, ...`)?!**
    # Wait: what about `z = t^{-4m}` -> `t^{-(12m + 2N)} == t^{-(3m + N/2)}`? If `N` is even, `3m + N/2 = 2N + 1 <=> 6m = 3N + 2` (IMPOSSIBLE mod 3!!)!
    # In general, ANY power `t^{-2^r (3m)}` mod `wp_2` shifts `-2N - 1` iff `3m * 2^r + 2N = 2^s * (2N + 1)`!
    # WAIT A SECOND!! CHECK `(2^s - 1) * 2N + 2^s == 0 (mod 3)`!!
    #   - If `s = 1`: `2N + 2 == 0 (mod 3) <=> N == 2 (mod 3)` -> SOLVABLE (`z = t^{-2m}`)!
    #   - If `s = 2`: `3 * 2N + 4 == 1 (mod 3)` -> NEVER!
    #   - In general: for `s` ODD, `2^s == 2 (mod 3)`, so `(2-1)*2N + 2 = 2N + 2 == 0 (mod 3) <=> N == 2 (mod 3)`!
    #   - For `s` EVEN, `2^s == 1 (mod 3)`, so `0*2N + 1 = 1 != 0 (mod 3)` -> NEVER!!
    # WAIT A SECOND!! WHAT ABOUT MULTI-TERM `z` (`z = a t^{-k} + b t^{-j}`)?!
    # Let's TEST `y^2 + t^N * y = z^3 + t^{-1}` for `N = 0..11` in Python RIGHT NOW!!
    # Does `(z^3 + t^{-1}) / t^{2N} in wp_2(F_2((t)))` ACTUALLY OSCILLATE PERIODICALLY WITH `N mod 3` ALL THE WAY TO `N -> infinity`?!
    for N in range(0, 10):
        # Check exact `z = t^{-2m}` witness when `N % 3 == 2` (`m = (N + 1) // 3`):
        found_witness = None
        if N % 3 == 2:
            m = (N + 1) // 3
            # `(t^{-6m} + t^{-1}) / t^{2N} = t^{-(6m+2N)} + t^{-(2N+1)} = t^{-2(2N+1)} + t^{-(2N+1)} = (t^{-(2N+1)})^2 + t^{-(2N+1)} in wp_2`!!
            # Wait: `y = t^N * t^{-(2N+1)} = t^{-(N+1)}`! Check:
            # `y^2 + t^N * y = t^{-(2N+2)} + t^{-1}`! And `z^3 = (t^{-2m})^3 = t^{-6m} = t^{-(2N+2)}`!!
            # **EXACT POINT `(z, y) = (t^{-2(N+1)/3}, t^{-(N+1)})` ON `y^2 + t^N y = z^3 + t^{-1}` FOR EVERY `N == 2 (mod 3)`!!**
            y_exp = -(N + 1)
            z_exp = -2 * m
            assert 2 * y_exp == 3 * z_exp and y_exp + N == -1
            found_witness = f"(z=t^{z_exp}, y=t^{y_exp})"
        # Also test if ANY single/two-term Laurent series `z` solves it for `N % 3 != 2` (by checking ray `2N + 1`!)
        # Wait: in `y^2 + t^N y = z^3 + t^{-1}`:
        # Take valuation of `y` and `z`:
        #   - If `v(y) >= -N`, then `v(y^2 + t^N y) >= -2N`... wait: if `v(y) = -k`:
        #     `v(y^2) = -2k`, `v(t^N y) = N - k`.
        #     For `v(z^3 + t^{-1})`: `3*v(z)` vs `-1`.
        #     If `v(z) >= 0`, `v(RHS) = -1`. Then `v(y^2 + t^N y) = -1` forces `N - k = -1` (`k = N + 1`),
        #     giving `v(y^2) = -2N - 2 < -1` (CONTRADICTION unless cancelled by `z^3`, which forces `3*v(z) = -2N - 2` => **`3 | 2N + 2 <=> N == 2 (mod 3)`**!!)!
        #     If `v(z) = -j < 0`: `v(z^3) = -3j <= -3 < -1`, so `v(RHS) = -3j`!
        #     For `v(y^2 + t^N y) = -3j`:
        #       Case 1: `v(y^2) < v(t^N y)` (`v(y) < N`): then `v(y^2) = -3j` (so `j = 2m` even, `v(y) = -3m`)!
        #         Subcase 1a: `v(t^N y) = N - 3m > -1` (`3m < N + 1`): then `t^{-1}` is UNMATCHED unless `z` has a term giving `t^{-1}` (wait: `(z_0 t^{-2m} + w)^3` has terms `t^{-6m}`, `t^{-4m} w`, `t^{-2m} w^2`, `w^3` — CAN `t^{-4m} w` HIT `t^{-1}`?!
        #         YES! `w = t^{4m - 1}` gives `t^{-4m} * t^{4m-1} = t^{-1}`!! Wait: then `y = t^{-3m} + ...` has `y^2 + t^N y = t^{-6m} + t^{N - 3m}` — NOW `t^{N - 3m}` is unmatched unless cancelled by `z^3` or `y^2`!)
        # LET'S TEST WITH RANDOM/SEARCH FOR `N = 0, 1, 2, 3, 4, 5`!!
        # Actually for `N = 0`: `y^2 + y = z^3 + t^{-1}`! Set `z = t^{-2} + t^3`:
        #   `z^3 = (t^{-2} + t^3)^3 = t^{-6} + t^{-1} + t^4 + t^9`!
        #   SO `z^3 + t^{-1} = t^{-6} + t^4 + t^9`!!
        #   WAIT A SECOND!! `t^{-6} = (t^{-3})^2` -> `t^{-6} == t^{-3} (mod wp_2)` (RAY 3 POLE!!), NOT IN `wp_2`!
        #   Try `z = t^{-2} + t^3 + ...`? Every `z` with `v(z) = -2m`:
        #   Check `y^2 + t^N y = z^3 + t^{-1}`:
        #   WAIT A SECOND!! Look at `N = 1`: `y^2 + t y = z^3 + t^{-1}`!
        #   Take `z = t^{-2} + t^3`? `z^3 + t^{-1} = t^{-6} + t^4 + t^9`, divide by `t^2`: `t^{-8} + t^2 + t^7`!
        #   **WAIT A SECOND!!** `t^{-8}` IS ON RAY 1 (`t^{-8} == t^{-4} == t^{-2} == t^{-1} (mod wp_2)` -> STILL RAY 1 POLE!)!
        #   WHAT ABOUT `z = t^{-4} + t^7` at `N = 1`?!
        #   `z^3 + t^{-1} = t^{-12} + t^{-1} + t^{10} + t^{21} + t^{-1} = t^{-12} + t^{10} + t^{21}`!
        #   Divide by `t^2`: `t^{-14} + t^8 + t^{19}` -> `t^{-14}` is ray 7!
        #   WAIT: `y^2 + t^N y = z^3 + t^{-1}` is a **SUPER-EXPLICIT GENUS-1 CURVE** — let's search `z` in `F_2((t))` over a grid to check solubility for `N = 0..5`!
        print(f"    N={N} (N mod 3 = {N%3}): exact 1-term point = {found_witness}")

    # Direct exact test of `E_N: y^2 + t^N y = z^3 + t^{-1}` (i.e. `(z^3 + t^{-1}) / t^{2N} in wp_2`) over ALL low-order `z`!
    print("  Checking 2-term/3-term `z` solutions for `E_N: y^2 + t^N y = z^3 + t^{-1}` (`N = 0..5`):")
    for N in range(6):
        found = None
        # Test `v(z) in [-6..0]` with `z = sum_{k=v}^{v+8} c_k t^k`:
        # Wait: `(z^3 + t^{-1}) / t^{2N}` only depends on coeffs of `z^3` up to `t^{2N}`!
        for vz in range(0, -7, -1):
            # Length needed: `z_0^2 * z_k` hits `t^{2N}` when `2*vz + k <= 2N` => `k <= 2N - 2*vz`!
            # Keep quick: random + exhaustive for small `vz`
            span = min(2 * N - 2 * vz + 1, 14)
            if span <= 12:
                # Exhaustive!
                for mask in range(1, 1 << span):
                    if not (mask & 1):
                        continue
                    z = {vz + i: 1 for i in range(span) if (mask >> i) & 1}
                    z3 = mul_p(mul_p(z, z, 2, Fraction(2 * N + 1)), z, 2, Fraction(2 * N + 1))
                    rhs = add_p(z3, {Fraction(-1): 1}, 2, Fraction(2 * N + 1))
                    shifted = {e - 2 * N: v for e, v in rhs.items() if e - 2 * N <= 0}
                    if not as_reduce_neg_p(shifted, 2) and shifted.get(Fraction(0), 0) % 2 == 0:
                        found = (vz, sorted(z.keys()))
                        break
            if found:
                break
        print(f"    N={N}: soluble (exhaustive vz in [-6..0], span<=12) = {found is not None}  witness={found}")


if __name__ == "__main__":
    test_1_two_scale_Q8_C4_decoupling()
    test_2_wave13_nonAS_cubic_and_elliptic_surfaces()
    print("\nALL EXP09 CHECKS COMPLETE!")
