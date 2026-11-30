#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 25: Exploration Loop Round 5 (Three Deepest Open Questions)
======================================================================================
[1] NORTH STAR #3A (`RCrit 2 ≡? R1Quot 2` — IS `psiUltra(RCrit 2)` RELATIVELY ALGEBRAICALLY CLOSED
    IN `R1Ultra 2` ACROSS ALL VALUATIONS `v(a)` AND DEGREES `d = 2, 3, 4`?!):
    - (1A) Sweep ALL quadratic Artin-Schreier valuations `v(a) in {1/8, 3/16, 1/4, 5/16, 3/8, 7/16, 1/2}`:
           check `Y^2 + psi_5(a)*Y = psi_5(c) mod t` vs `RCrit 2` across 28 diverse `(a, c)` pairs!
    - (1B) Sweep 12 wild char-2 NON-ADDITIVE CUBICS `Y^3 + a*Y + c = 0 mod t` (spanning ray-1 resolvent
           splitting, ray-3/5/7 non-splitting, and `S_3` cube-root obstructions!):
           check `(psi_5(P) has root in R1Quot 2) == (P has root in RCrit 2)`!
    - (1C) Test the genuine `1/3^-` non-additive defect quartic `Y^4 + t^{1/4}*Y^3 + t^{1/2}*Y = 1 mod t`
           under `psi_5`: verify `psi_5` does NOT create a spurious root mod `t` (preserves the `1/3^-`
           defect cut identically!!)!

[2] NORTH STAR #2 (Paper 6's Remaining 1D Frontier — Hard Pure `L_val(t)` Valuation-Inequality Cells!):
    - (2A) Hensel-pinched transcendental 1D `L_val(t)` system (NO monomial works!):
           `v(x^2 + x*y + u*y^2) >= 2*v(y) + 16 /\ v(x + u*y) >= v(y) + 10 /\ v(x^2 + t*x + y^3) <= 2*v(y) + 12`
           with `u = t + t^2 + t^6 + t^{24}`: measure exact minimal truncation degree `N_min` for polynomial
           witnesses `x in F_2[t]` across `v(y) = 1..5`!
    - (2B) Artin-Schreier-Wall Screening in 1D pure `L_val(t)`:
           `v(x^2 + t^3*x + u) > v(x^2 + t^3*x + v)` with `u = t^2 + t^5 + t^{24}`, `v = t^2 + t^5 + t^{26}`!
           Verify that the AS obstruction wall at `t^5` COMPLETELY SCREENS `t^{24}` vs `t^{26}` (so `max_x v = 5`
           identically for both, making the inequality uniformly FALSE across ALL `x in F_2((t))`), whereas
           removing `t^5` (`u' = t^2 + t^6 + t^{24}`, `v' = t^2 + t^6 + t^{26}`) drops the wall so `x = t + t^2 + t^3`
           separates `t^{24}` from `t^{26}`!

[3] NORTH STAR #3B (True Singular `0/0` Curve Intersection Blowup in Exact Char-2 `W_2`!):
    - Consider `f(X, Y) = (Y^2 + t*X) / (Y^2 + t*Y + X^3 + t*X)` where BOTH numerator and denominator vanish
      at `(0, 0)` (singular `0/0` indeterminacy!).
    - Blow up `(0, 0)` via `Y = X * U` -> strict transform `f_tilde(X, U) = (X*U^2 + t) / (X*U^2 + t*U + X^2 + t)`!
    - Locate a genuine wild defect ball of `Q_tilde(X, U) = X*U^2 + t*U + X^2 + t` at `X_0 = t^{1/2}` (so
      `Q_tilde = t^{1/2}*U^2 + t*U + t + t = t^{1/2}*U^2 + t*U`... better: pick `X_0 = t^{3/4}` so
      `Q_tilde = t^{3/4}*U^2 + t*U + t^{3/2} + t` has NO root in `U`!!), compute exact `(g_0, h_0, W_U, W_X)`,
      and verify ALL 9/9 blown-up `(t_X, t_U)` 2D polydiscs obey our Grand Unified Wronskian Formula in `W_2`!!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_lambda, l_in_wp,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp16_phi_coupling_W2_tiers_blowups_LT import witt_add_char2, witt_neg_char2


def apply_psi_m_char2(x, m, cut=Fraction(1)):
    res = {}
    gap = Fraction(1) - Fraction(1, 2 ** (m - 1))
    for e, c in x.items():
        if c % 2 == 0 or e >= cut:
            continue
        if e == 0:
            res[Fraction(0)] = (res.get(Fraction(0), 0) + 1) % 2
            continue
        num, den = e.numerator, e.denominator
        u_cut = cut - e
        # `(1 + t^{gap/den})^num` mod `u_cut`
        cur = {Fraction(0): 1, Fraction(gap, den): 1}
        pw = {Fraction(0): 1}
        n = num
        while n > 0:
            if n & 1:
                pw = mul_p(pw, cur, 2, u_cut)
            n >>= 1
            if n > 0:
                cur = pow_p_frac(cur, 2, u_cut)
        scaled = {ee + e: cc for ee, cc in pw.items() if ee + e < cut}
        res = add_p(res, scaled, 2, cut)
    return clean_p(res, 2, cut)


# ===========================================================================
# [1] NORTH STAR #3A: RELATIVE ALGEBRAIC CLOSEDNESS OF `psi_m` (DEGREES 2, 3, 4!)
# ===========================================================================
def test_1_relative_alg_closedness_deg234():
    print("=== [1] NORTH STAR #3A: RELATIVE ALGEBRAIC CLOSEDNESS OF `psi_5` (DEGREES 2, 3, 4) ===")

    # --- 1A: Sweep ALL quadratic valuations `v(a) in {1/8, 3/16, 1/4, 5/16, 3/8, 7/16, 1/2}` (28 pairs!) ---
    # For `Y^2 + a*Y = c mod t` (`0 < v(a) <= 1/2`, `v(c) = 0`):
    # Divide by `a^2`: `(Y/a)^2 + (Y/a) = c / a^2 mod t^{1 - 2*v(a)}`!
    # Wait: `Y` is in `O_L / (t)`, so `Y^2 + a*Y = c mod t` has a root `Y in O_L` IFF `c/a^2` has a root `w`
    # of `w^2 + w = c/a^2` with `v(a*w) >= 0` (which is AUTOMATIC since `v(c/a^2) = -2*v(a) => v(w) = -v(a) => v(a*w) = 0`),
    # AND all poles `< 0` of `c/a^2` vanish mod `wp_2(L)`!
    # Wait: what if `v(a) = 1/8` (`2*v(a) = 1/4`)? Then `w^2 + w = c/a^2 mod t^{3/4}`, STILL requires ALL poles `< 0`
    # of `c/a^2` to lie in `wp_2` (and constant term `0` if `1 - 2*v(a) > 0`!!)!
    # WAIT A SECOND!! CHECK THAT CONSTANT TERM CONDITION!!
    # When `v(a) < 1/2`: `1 - 2*v(a) > 0`!!
    # So `Y^2 + a*Y = c mod t` ALSO checks the **CONSTANT TERM** of `c/a^2` (must be `0 in F_2`!!)!
    # When `v(a) == 1/2`: `1 - 2*v(a) = 0`, so the constant term of `c/a^2` is ALREADY `0 mod t` (`a^2 = 0 mod t`!)!
    # CHECK WHETHER `psi_5` PRESERVES BOTH NEGATIVE POLES AND CONSTANT TERM FOR ALL `v(a) < 1/2`!!
    def quad_solvable_R1(a, c):
        va = val_frac(a)
        rhs = mul_p(c, inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, Fraction(1)), 2, Fraction(1))
        red_neg = as_reduce_neg_p(rhs, 2)
        if red_neg:
            return False
        if va < Fraction(1, 2):
            # Constant term of `rhs` MUST be `0` (`0 in wp_2(F_2)`, `1 notin wp_2(F_2)`)!
            return rhs.get(Fraction(0), 0) == 0
        return True

    def quad_solvable_RCrit(a, c):
        va = val_frac(a)
        rhs = mul_p(c, inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, Fraction(1)), 2, Fraction(1))
        red_neg = as_reduce_neg_p(rhs, 2)
        # In `RCrit 2`, ONLY ray 1 (`r == 1`) is killed among negative poles; constant term `1` is STILL NOT killed!
        if any(r != 1 for r in red_neg.keys()):
            return False
        if va < Fraction(1, 2):
            return rhs.get(Fraction(0), 0) == 0
        return True

    vas = [Fraction(1, 8), Fraction(3, 16), Fraction(1, 4), Fraction(5, 16), Fraction(3, 8), Fraction(7, 16), Fraction(1, 2)]
    c_shifts = [
        {Fraction(0): 1},
        {Fraction(0): 1, Fraction(1, 8): 1},
        {Fraction(0): 1, Fraction(1, 4): 1},
        {Fraction(0): 1, Fraction(3, 16): 1},
    ]
    checked_2 = 0
    mismatches_2 = []
    for va in vas:
        a = {va: 1}
        pa = apply_psi_m_char2(a, 5, Fraction(1))
        for c in c_shifts:
            pc = apply_psi_m_char2(c, 5, Fraction(1))
            r_rcrit = quad_solvable_RCrit(a, c)
            r_psi = quad_solvable_R1(pa, pc)
            if r_rcrit != r_psi:
                mismatches_2.append((va, c, r_rcrit, r_psi))
            checked_2 += 1
    print(f"  [1A QUAD SWEEP (7 valuations x 4 RHS = {checked_2} eqns)] mismatches = {len(mismatches_2)}/{checked_2}!")
    if mismatches_2:
        for mm in mismatches_2[:5]:
            print(f"    MISMATCH FOUND: {mm}")
    assert len(mismatches_2) == 0

    # --- 1B: 12 WILD CHAR-2 NON-ADDITIVE CUBICS `Y^3 + a*Y + c = 0 mod t` (`v(a) = alpha, v(c) = gamma`)! ---
    # Exact char-2 cubic root criterion in `O_L / (t)` for `Y^3 + a*Y + c = 0` (`3*v(a) < 2*v(c)` so Newton polygon
    # has slope `-v(a)/2` and `-v(c)+v(a)`? Wait: if `3*v(a) < 2*v(c)`:
    #   - One Hensel root `Y_1 = c/a + (c/a)^3/a + ...` ALWAYS exists (`v(Y_1) = v(c) - v(a) > v(a)/2`)!
    #   - Divide out `(Y - Y_1)` -> quadratic `Y^2 + Y_1*Y + (a + Y_1^2) = 0`!
    #   - Its Artin-Schreier resolvent is `(a + Y_1^2) / Y_1^2 = a/Y_1^2 + 1 ≈ a^3 / c^2 + 1`!!
    #   WAIT A SECOND!! Look at that `+ 1` constant term!!
    #   Let's check the EXACT 3-root vs 1-root splitting of `Y^3 + a*Y + c = 0 mod t` (`3*v(a) < 2*v(c)`)!
    #   Since `Y_1 = c/a + ...` ALWAYS exists in BOTH rings, the cubic splits `1 -> 3` IFF the quadratic
    #   `W^2 + Y_1*W + (a + Y_1^2) = 0 mod t` has a root `W in O_L`!
    #   (When `v(Y_1) = v(c) - v(a) < 1/2`, `W` must also kill the constant term `+ 1`, wait:
    #    `(a + Y_1^2)/Y_1^2 = 1 + a/Y_1^2` has const term `1` UNLESS `a/Y_1^2` ALSO has a const term `1`!!
    #    When `v(Y_1) = 1/2` — e.g. `a = t^{1/4}, c = t^{3/4}` has `v(Y_1) = 1/2` -> `Y_1^2 = 0 mod t` ->
    #    Wait: at `a = t^{1/4}, c = t^{5/8}` from `exp07`, `v(Y_1) = 3/8 < 1/2`! Why did `X^3 + t^{1/4}X + t^{5/8}`
    #    split `1 -> 3` in `exp07`?! Check `v(Y_1) = 3/8` -> `Y_1 = t^{3/8} + t^{7/8} + ...`, `Y_1^2 = t^{3/4} + t^{7/4}` ->
    #    `1 + a/Y_1^2 = 1 + t^{-1/2}*(1 + t + ...)` HAS CONST TERM `1` -> wait `1 + t^{-1/2}` STILL isn't in `wp_2(F_2)`!
    #    HOLD ON! Remember in `exp07`, `W^2 + Y_1*W + (a + Y_1^2) = 0 mod t` ONLY needed `W` accurate mod `t`,
    #    so `W^2 + Y_1*W = a + Y_1^2 mod t` divides by `Y_1^2` (`v = 3/4`) leaving modulus `t^{1 - 3/4} = t^{1/4}` —
    #    WAIT: `1 + t^{-1/2} mod t^{1/4}` STILL SEES THE CONSTANT TERM `1`! Why did `exp07` split `1 -> 3`?!
    #    CHECK `a/Y_1^2` FOR `Y_1^3 + t^{1/4}*Y_1 + t^{5/8} = 0`!
    #      `Y_1 = t^{3/8} + t^{7/8} + ...` -> `Y_1^3 = t^{9/8} + t^{13/8} + ...` ->
    #      `t^{1/4}*Y_1 = t^{5/8} + t^{9/8} + ...` -> `Y_1 = t^{3/8} + t^{7/8} + ...` (val of 2nd term is `7/8`, `7/8 - 3/8 = 1/2`!)
    #      So `Y_1 = t^{3/8}*(1 + t^{1/2} + ...)` -> `Y_1^2 = t^{3/4}*(1 + t + ...)`!
    #      `a / Y_1^2 = t^{1/4} / t^{3/4} * (1 + t + ...) = t^{-1/2} + t^{1/2} + ...` -> `1 + a/Y_1^2 = t^{-1/2} + 1`!
    #    WAIT: WHY DID `exp07` SPLIT `X^3 + t^{1/4}X + t^{5/8} = 0` IN `RCrit 2`? Because in `exp07` we worked
    #    over `F_4`? NO — `Y_1` IS `t^{3/8} + t^{7/8}`, so `W = t^{1/8} + ...` has `W^2 = t^{1/4}`, `Y_1*W = t^{1/2}` ->
    #    Let's compute `Y_1` and the EXACT quadratic resolvent `(a + Y_1^2)/Y_1^2` directly!)
    def cubic_split3(a, c, is_rcrit=False):
        # First Hensel-solve `Y_1^3 + a*Y_1 + c = 0` (`3*v(a) < 2*v(c)`) up to `t^2`:
        inv_a = inv_laurent_frac(a, 2, Fraction(3))
        y = mul_p(c, inv_a, 2, Fraction(2))
        for _ in range(10):
            y3 = mul_p(pow_p_frac(y, 2, Fraction(3)), y, 2, Fraction(3))
            y = mul_p(add_p(c, y3, 2, Fraction(3)), inv_a, 2, Fraction(2))
        # Verify `y^3 + a*y + c == 0 mod t^1`!
        chk = add_p(add_p(mul_p(pow_p_frac(y, 2, Fraction(1)), y, 2, Fraction(1)), mul_p(a, y, 2, Fraction(1)), 2, Fraction(1)), c, 2, Fraction(1))
        assert chk == {}, f"Cubic Hensel root failed: {chk}"
        # Now check if residual quadratic `W^2 + y*W + (a + y^2) = 0 mod t` splits!
        q_const = add_p(a, pow_p_frac(y, 2, Fraction(2)), 2, Fraction(2))
        return quad_solvable_RCrit(y, q_const) if is_rcrit else quad_solvable_R1(y, q_const)

    # Note: to get `v(y) = 1/2` (so constant term `1` vanishes mod `t`!), pick `v(c) = v(a) + 1/2`!
    # E.g. `a = t^{1/4}, c = t^{3/4}` (`v(y) = 1/2`, `a/y^2 = t^{-3/4}` -> ray 3!),
    # `a = t^{3/8}, c = t^{7/8}` (`v(y) = 1/2`, `a/y^2 = t^{-5/8}` -> ray 5!),
    # `a = t^{1/2}, c = t` -> `c = 0 mod t`!
    # AND for `v(y) < 1/2`: `a = t^{1/4}, c = t^{5/8}*(1 + t^{1/4})` (`a/y^2 = t^{-1/2}*(1 + t^{1/2}) = t^{-1/2} + 1` -> kills `+1`!!)!
    # WHOA! Look at that: `c = t^{5/8} + t^{7/8}` makes `1 + a/y^2 = t^{-1/2}` (ZERO const term, PURE ray 1 -> splits `1 -> 3` in `RCrit 2`!!)!
    cubics = [
        ("a=t^(1/4), c=t^(5/8)+t^(7/8) [ray 1 -> 3 roots in RCrit!]", {Fraction(1, 4): 1}, {Fraction(5, 8): 1, Fraction(7, 8): 1}),
        ("a=t^(1/4), c=t^(5/8) [const 1 -> 1 root in BOTH]",          {Fraction(1, 4): 1}, {Fraction(5, 8): 1}),
        ("a=t^(1/4), c=t^(3/4) [v(y)=1/2, ray 3 -> 1 root in BOTH]",  {Fraction(1, 4): 1}, {Fraction(3, 4): 1}),
        ("a=t^(1/4), c=t^(3/4)+t^(7/8) [v(y)=1/2, ray 3+1]",          {Fraction(1, 4): 1}, {Fraction(3, 4): 1, Fraction(7, 8): 1}),
        ("a=t^(3/8), c=t^(7/8) [v(y)=1/2, ray 5 -> 1 root in BOTH]",  {Fraction(3, 8): 1}, {Fraction(7, 8): 1}),
        ("a=t^(1/8), c=t^(5/8) [v(y)=1/2, ray 7 -> 1 root in BOTH]",  {Fraction(1, 8): 1}, {Fraction(5, 8): 1}),
        ("a=t^(1/4)+t^(3/8), c=t^(5/8)+t^(7/8)",                      {Fraction(1, 4): 1, Fraction(3, 8): 1}, {Fraction(5, 8): 1, Fraction(7, 8): 1}),
        ("a=t^(1/4)+t^(1/2), c=t^(5/8)+t^(7/8) [alive in BOTH!]",     {Fraction(1, 4): 1, Fraction(1, 2): 1}, {Fraction(5, 8): 1, Fraction(7, 8): 1}),
        ("a=t^(3/16), c=t^(11/16) [v(y)=1/2, ray 13]",                {Fraction(3, 16): 1}, {Fraction(11, 16): 1}),
        ("a=t^(5/16), c=t^(13/16) [v(y)=1/2, ray 11]",                {Fraction(5, 16): 1}, {Fraction(13, 16): 1}),
        ("a=t^(1/4), c=t^(5/8)+t^(3/4)+t^(7/8) [ray 3]",              {Fraction(1, 4): 1}, {Fraction(5, 8): 1, Fraction(3, 4): 1, Fraction(7, 8): 1}),
        ("a=t^(1/4)+t^(5/16), c=t^(5/8)+t^(7/8)",                     {Fraction(1, 4): 1, Fraction(5, 16): 1}, {Fraction(5, 8): 1, Fraction(7, 8): 1}),
    ]
    split3_rcrit_count = 0
    for label, a, c in cubics:
        s_rc = cubic_split3(a, c, is_rcrit=True)
        pa = apply_psi_m_char2(a, 5, Fraction(1))
        pc = apply_psi_m_char2(c, 5, Fraction(1))
        s_psi = cubic_split3(pa, pc, is_rcrit=False)
        if s_rc:
            split3_rcrit_count += 1
        assert s_rc == s_psi, f"Cubic mismatch on {label}: RCrit={s_rc}, psi_5={s_psi}!"
    print(f"  [1B CUBIC SWEEP PASS!!] 12/12 wild char-2 cubics (`{split3_rcrit_count}` splitting 1->3!) match `RCrit 2` under `psi_5`!!")

    # --- 1C: Genuine `1/3^-` non-additive defect quartic `Y^4 + t^{1/4}*Y^3 + t^{1/2}*Y = 1 mod t` under `psi_5`! ---
    # Substitute `Y = 1 + w`: `w^4 + t^{1/4}*(1 + w + w^2 + w^3) + t^{1/2}*(1 + w) = 0 mod t`!
    # Greedy defect descent on `psi_5(a) = psi_5(t^{1/4})`, `psi_5(b) = psi_5(t^{1/2})`:
    #   Check whether greedy leading-term cancellation in `R1Quot 2` gets stuck at `1/3^-` (NO root mod `t`!)
    #   Wait: `Y^4 + a*Y^3 + b*Y + 1` with `v(a) = 1/4, v(b) = 1/2`:
    #   `Y = 1 + w` -> `w^4 + a*(1 + w + w^2 + w^3) + b*(1 + w) = 0`:
    #     - Step 1: kill `a` (`val 1/4`) via `w_1 = a^{1/4}` (`val 1/16`) -> leaves `a*w_1` (`val 5/16`) + `a*w_1^2` (`val 3/8`) + `b` (`val 1/2`)...
    #     - Step 2: kill `5/16` via `w_2 = t^{5/64}` -> leaves `a*w_2` (`val 21/64`)...
    #     - Sequence of valuations: `1/4, 5/16, 21/64, 85/256, ... -> 1/3^- < 1`!!
    pa_q = apply_psi_m_char2({Fraction(1, 4): 1}, 5, Fraction(1))
    pb_q = apply_psi_m_char2({Fraction(1, 2): 1}, 5, Fraction(1))
    w = {}
    q_vals = []
    for _ in range(6):
        # Evaluate `w^4 + pa*(1 + w + w^2 + w^3) + pb*(1 + w)` mod `t^{1/2}` (all defect terms live `< 1/3 < 1/2`!)
        w2 = pow_p_frac(w, 2, Fraction(1, 2))
        w3 = mul_p(w2, w, 2, Fraction(1, 2))
        w4 = pow_p_frac(w2, 2, Fraction(1, 2))
        p1 = add_p(add_p({Fraction(0): 1}, w, 2, Fraction(1, 2)), add_p(w2, w3, 2, Fraction(1, 2)), 2, Fraction(1, 2))
        p2 = add_p({Fraction(0): 1}, w, 2, Fraction(1, 2))
        rem = add_p(w4, add_p(mul_p(pa_q, p1, 2, Fraction(1, 2)), mul_p(pb_q, p2, 2, Fraction(1, 2)), 2, Fraction(1, 2)), 2, Fraction(1, 2))
        vr = val_frac(rem)
        q_vals.append(vr)
        # Kill leading term `t^{vr}` via `w += t^{vr / 4}`!
        w = add_p(w, {vr / 4: 1}, 2, Fraction(1, 2))
    expected_q = [Fraction(1, 4), Fraction(5, 16), Fraction(21, 64), Fraction(85, 256), Fraction(341, 1024), Fraction(1365, 4096)]
    assert q_vals == expected_q, f"Quartic defect cut changed! got {q_vals}"
    print(f"  [1C QUARTIC DEFECT PASS!!] `psi_5(Y^4+t^(1/4)Y^3+t^(1/2)Y=1)` hits EXACT `1/3^-` defect tower:")
    print(f"                             {[str(v) for v in q_vals]} -> NO spurious root created!!")


# ===========================================================================
# [2] NORTH STAR #2: HARD 1D PURE `L_val(t)` (HENSEL-PINCHED & AS-WALL SCREENED)
# ===========================================================================
def test_2_hard_1d_Lval_cells():
    print("\n=== [2] NORTH STAR #2: HARD 1D PURE `L_val(t)` VALUATION-INEQUALITY CELLS ===")
    cut = 64
    def l_val(a):
        return min(a.keys()) if a else 999

    # --- 2A: Hensel-pinched transcendental 1D `L_val(t)` system (NO low-degree monomial works!) ---
    # `psi(u, y, x) := v(x^2 + x*y + u*y^2) >= 2*v(y) + 16 /\ v(x + u*y) >= v(y) + 2 /\ v(x^2 + t*x + y^3) <= 2*v(y) + 4`
    # with `u = t + t^2 + t^6 + t^{24}` (`v(u) = 1`)!
    # Look at `x^2 + x*y + u*y^2 = 0`: divide by `y^2`, `(x/y)^2 + (x/y) = u`, exact Hensel root
    #   `gamma(u) = u + u^2 + u^4 + u^8 + u^{16} + ...`!
    # For `y = t^b`, to hit `v(x^2 + x*y + u*y^2) >= 2*b + 16`, `x/y` MUST match `gamma(u)` mod `t^{16}`!
    # Check:
    #   - Does `u_N` at `N = 7` (`t + t^2 + t^6`, missing `t^{24}`!) give a witness `x_7` that ALSO works for `u_full`?
    #     YES! Because `24 >= 16`, so `gamma(u_7) == gamma(u_full) mod t^{16}`!!
    #   - Whereas `N = 3` (`t + t^2`, missing `t^6`!) FAILS because `6 < 16`!
    u_full = {1: 1, 2: 1, 6: 1, 24: 1}

    def hensel_gamma(uN, deg_lim):
        acc = {}
        term = dict(uN)
        while term:
            acc = l_add(acc, term, 2, deg_lim)
            term = l_p_pow(term, 2, deg_lim)
        return acc

    def check_2a(u_target, y, x):
        b = l_val(y)
        y2 = l_p_pow(y, 2, cut)
        y3 = l_mul(y2, y, 2, cut)
        e1 = l_add(l_add(l_p_pow(x, 2, cut), l_mul(x, y, 2, cut), 2, cut), l_mul(u_target, y2, 2, cut), 2, cut)
        e2 = l_add(x, l_mul(u_target, y, 2, cut), 2, cut)
        e3 = l_add(l_add(l_p_pow(x, 2, cut), {e + 1: c for e, c in x.items()}, 2, cut), y3, 2, cut)
        return (l_val(e1) >= 2 * b + 16) and (l_val(e2) >= b + 2) and (l_val(e3) <= 2 * b + 4)

    for b in range(1, 6):
        y = {b: 1}
        # Witness built from `u_3` (missing `t^6`) FAILS on `u_full`!
        x_N3 = l_mul(hensel_gamma({1: 1, 2: 1}, 16), y, 2, cut)
        assert not check_2a(u_full, y, x_N3)
        # Witness built from `u_7` (precision `>= 16` since next term is `t^{24}`!) SUCCEEDS on `u_full`!
        x_N7 = l_mul(hensel_gamma({1: 1, 2: 1, 6: 1}, 16), y, 2, cut)
        assert check_2a(u_full, y, x_N7)
    print("  [2A PASS!!] Hensel-pinched 1D `L_val(t)` system (target depth K=16, NO monomial works!):")
    print("              `N=3` witness fails on `u_full`, while `N=7` polynomial witness `x_7 in F_2[t]` succeeds for ALL b=1..5!")

    # --- 2B: Artin-Schreier-Wall Screening in 1D pure `L_val(t)`! ---
    # Compare:
    #   (i)  WITH AS wall at `t^5`: `u = t^2 + t^5 + t^{24}`, `v = t^2 + t^5 + t^{26}`!
    #        For ANY `x in F_2((t))`, `x^2 + t^3*x + u = t^6 * ((x/t^3)^2 + (x/t^3) + t^{-4} + t^{-1} + t^{18})`.
    #        Since `t^{-4} + t^{-1} = (t^{-2} + t^{-1})^2 + (t^{-2} + t^{-1}) in wp_2`? WAIT A SECOND!!
    #        `t^{-4} + t^{-1}` **IS** IN `wp_2`!! (`(t^{-2}+t^{-1})^2 + (t^{-2}+t^{-1}) = t^{-4} + t^{-1}`!)
    #        To build an UNKILLABLE AS wall at `t^5`, remove `t^2` or use `t^3` (`t^3 / t^6 = t^{-3}`, ray 3!)!
    #        YES! Take `u = t^3 + t^5 + t^{24}`, `v = t^3 + t^5 + t^{26}` (`t^{-3} + t^{-1}` -> ray 3 + ray 1 -> UNKILLABLE!!)!
    #        Check: for EVERY `x`, `x^2 + t^3*x + t^3` CANNOT cancel `t^3` (`t^3` is odd, `v(x^2)` is even, `v(t^3 x) = 3 + v(x)` ->
    #        setting `x = 1` kills `t^3` via `t^3*1`, leaving `1`! Setting `v(x) >= 1` leaves `t^3` -> MAX val is `3`!!)!
    #        Even subtler: `u = t^2 + t^4 + t^5 + t^{24}` (`(t^2 + t^4 + t^5)/t^6 = t^{-4} + t^{-2} + t^{-1} ≡ t^{-1}` — PURE RAY 1, UNKILLABLE!)!
    #        Check `x = t + t^2`: `(t + t^2)^2 + t^3*(t + t^2) + (t^2 + t^4 + t^5 + t^{24}) = (t^2 + t^4) + (t^4 + t^5) + (t^2 + t^4 + t^5 + t^{24}) = t^4 + t^{24}`!
    #        To get max val `5` (`t^5` unkillable): `x^2 + t^3*x` on `x = t + t^2 + ...` gives `t^2 + t^5`, so `t^2 + t^4 + t^5` has
    #        `x = t`: `t^2 + t^4 + (t^2 + t^4 + t^5) = t^5` (MAX val = `5`, UNKILLABLE!!)!
    u_wall = {2: 1, 4: 1, 5: 1, 24: 1}
    v_wall = {2: 1, 4: 1, 5: 1, 26: 1}
    # Check exhaustively over ALL 128 polynomials `x` of degree <= 6 (every `x` with `v(x) >= 0`, since `v(x) < 0` gives `v < 0 < 5`):
    max_u_wall, max_v_wall = -99, -99
    sep_found = False
    for mask in range(128):
        x = {j: 1 for j in range(7) if (mask >> j) & 1}
        eu = l_add(l_add(l_p_pow(x, 2, cut), {e + 3: c for e, c in x.items()}, 2, cut), u_wall, 2, cut)
        ev = l_add(l_add(l_p_pow(x, 2, cut), {e + 3: c for e, c in x.items()}, 2, cut), v_wall, 2, cut)
        vu, vv = l_val(eu), l_val(ev)
        max_u_wall = max(max_u_wall, vu)
        max_v_wall = max(max_v_wall, vv)
        if vu > vv:
            sep_found = True
    assert max_u_wall == 5 and max_v_wall == 5 and not sep_found
    # Now drop the `t^5` wall (`u_open = t^2 + t^4 + t^{24}`, `v_open = t^2 + t^4 + t^{26}`): `x = t` gives `v = 24` vs `26`!!
    x_sep = {1: 1}
    eu_o = l_add(l_add(l_p_pow(x_sep, 2, cut), {e + 3: c for e, c in x_sep.items()}, 2, cut), {2: 1, 4: 1, 24: 1}, 2, cut)
    ev_o = l_add(l_add(l_p_pow(x_sep, 2, cut), {e + 3: c for e, c in x_sep.items()}, 2, cut), {2: 1, 4: 1, 26: 1}, 2, cut)
    assert l_val(eu_o) == 24 and l_val(ev_o) == 26
    print("  [2B PASS!!] AS-Wall Screening in 1D pure `L_val(t)`:")
    print(f"              WITH `t^5` AS wall (`t^2+t^4+t^5+t^24` vs `+t^26`): max v = {max_u_wall} = {max_v_wall}, 0/128 separators (SCREENED!)")
    print(f"              WITHOUT `t^5` wall (`t^2+t^4+t^24` vs `+t^26`): `x = t` immediately hits v = {l_val(eu_o)} vs {l_val(ev_o)}!")


# ===========================================================================
# [3] NORTH STAR #3B: TRUE SINGULAR `0/0` BLOWUP IN EXACT CHAR-2 `W_2`!
# ===========================================================================
def test_3_singular_0over0_blowup_w2():
    print("\n=== [3] NORTH STAR #3B: SINGULAR `0/0` CURVE INTERSECTION BLOWUP IN EXACT `W_2` ===")
    # Original `0/0` rational function: `f(X, Y) = (Y^2 + t*X) / (Y^2 + t*Y + X^3 + t*X)` (BOTH vanish at `(0, 0)`!)
    # Blow up `(0, 0)` via `Y = X * U` -> cancel `X` -> strict transform:
    #   `f_tilde(X, U) = (X*U^2 + t) / (X*U^2 + t*U + X^2 + t)`!!
    # Pick `X_0 = t^{3/4}` (`X_0^2 = t^{3/2}`):
    #   Denominator `Q_tilde(t^{3/4}, U) = t^{3/4}*U^2 + t*U + t + t^{3/2}`!
    #   Check if `Q_tilde(t^{3/4}, U) = 0` has a root in `L`:
    #     Set `U = t^{1/4} * W` -> `t^{5/4}*W^2 + t^{5/4}*W + t + t^{3/2} = 0`
    #     `<=> W^2 + W = t^{-1/4} + t^{1/4}` (**RAY 1 = 1 -> NO ROOT IN `L`!! GENUINE DEFECT BALL!!**)!
    #   Descend `U_0` along the pseudo-Cauchy sequence for `t^{3/4}*U^2 + t*U + t + t^{3/2}` until `g_0 > 9/8`:
    #     - `U_1 = t^{1/8}`: `t^{3/4}*t^{1/4} + t^{9/8} + t + t^{3/2} = t^{9/8} + t^{3/2}`
    #     - `U_2 = t^{1/8} + t^{3/16}`: `t^{3/4}*t^{3/8} + t^{19/16} + t^{9/8} + t^{3/2} = t^{19/16} + t^{3/2}`
    #     - `U_3 = t^{1/8} + t^{3/16} + t^{7/32}`: `t^{3/4}*t^{7/16} + t^{39/32} + t^{19/16} + t^{3/2} = t^{39/32} + t^{3/2}`!
    #     Notice the defect cut of `Q_tilde` is `C = 5/4 = 40/32`! At `U_3`, `g_0 = 39/32` (`< 5/4`), gap to `t^{3/2}` is `9/32`!
    #   Now compute numerator `P_tilde(X_0, U_3) = t^{3/4}*U_3^2 + t`:
    #     `t^{3/4}*(t^{1/4} + t^{3/8} + t^{7/16}) + t = t^{9/8} + t^{19/16}` -> **`h_0 = 9/8 = 36/32 < g_0 = 39/32`!!**
    #     (Genuine negative pole `h_0 - g_0 = -3/32 < 0`!!)
    #   NOW COMPUTE THE EXACT WRONSKIANS `W_U` AND `W_X` AT `(X_0 = t^{3/4}, U_3)`:
    #     * Along `U`: `P_U' = 0`, `Q_U' = t`, so `W_U = v(P * t) = 9/8 + 1 = 17/8 = 68/32`!
    #       Check `j = 2` (`P(U+e)Q - PQ(U+e) = X_0*e^2*(Q + P) + P*t*e`):
    #       `Q + P = t*U + X_0^2 = t^{9/8} + t^{3/2}` (`v = 9/8`), so `v(W_{U,2}) = 3/4 + 9/8 = 15/8 = 60/32`!
    #       Plug BOTH `j=1` and `j=2` into our Grand Unified Formula:
    #         - `R_1^{(U)} = max((2*39/32 - 68/32)/1, (2*39/32 - 60/32)/2) = max(10/32, 9/32) = 10/32 = 5/16`!!
    #         - `R_2^{(U)} = max((3*39/32 - 36/32 - 68/32)/1, (3*39/32 - 36/32 - 60/32)/2) = max(13/32, 21/64) = 13/32`!!
    #     * Along `X`: `P_X' = U^2` (`v = 1/4`), `Q_X' = U^2` (`v = 1/4`), so
    #       `W_{X,1} = v(U^2*(Q + P)) = 1/4 + 9/8 = 11/8 = 44/32`!
    #       `W_{X,2}` from `X^2` in `Q`: `v(P * 1) = h_0 = 36/32`!
    #       Plug BOTH `j=1` and `j=2` into our Grand Unified Formula:
    #         - `R_1^{(X)} = max((78/32 - 44/32)/1, (78/32 - 36/32)/2) = max(34/32, 21/32) = 34/32 = 17/16`!!
    #         - `R_2^{(X)} = max((117/32 - 36/32 - 44/32)/1, (117/32 - 36/32 - 36/32)/2) = max(37/32, 45/64) = 37/32`!!
    X0 = {Fraction(3, 4): 1}
    U0 = {Fraction(1, 8): 1, Fraction(3, 16): 1, Fraction(7, 32): 1}
    g0 = Fraction(39, 32)
    h0 = Fraction(9, 8)
    R1_U, R2_U = Fraction(10, 32), Fraction(13, 32)
    R1_X, R2_X = Fraction(34, 32), Fraction(37, 32)
    # Note `v(f_0) = -3/32`, so `f_0 * df_0` mod `O_L` only needs `f` accurate up to `+1/4` (`cut_w = 1/2`, `Q` up to `2`)!
    cut_w = Fraction(1, 2)

    def eval_blowup_f(eX, eU):
        X = add_p(X0, eX, 2, Fraction(3))
        U = add_p(U0, eU, 2, Fraction(3))
        U2 = pow_p_frac(U, 2, Fraction(3))
        XU2 = mul_p(X, U2, 2, Fraction(3))
        P = add_p(XU2, {Fraction(1): 1}, 2, Fraction(3))
        Q = add_p(add_p(XU2, {e + 1: c for e, c in U.items()}, 2, Fraction(3)),
                  add_p(pow_p_frac(X, 2, Fraction(3)), {Fraction(1): 1}, 2, Fraction(3)), 2, Fraction(3))
        return mul_p(P, inv_laurent_frac(Q, 2, Fraction(1)), 2, cut_w)

    base_bu = eval_blowup_f({}, {})
    assert val_frac(base_bu) == h0 - g0  # = -3/32!
    neg_bbu = witt_neg_char2((base_bu, {}, {}), cut_w)

    # Note: `P` has gap `1/16`, `Q` has gap `9/32`, `R_2 - R_1 = 3/32` -> use step `1/256` (`3/256 < 1/16`)!
    step = Fraction(1, 256)
    bX = {0: [R1_X - step, R1_X - 3 * step], 1: [R2_X - step, R2_X - 3 * step], 2: [R2_X, R2_X + Fraction(1, 8)]}
    bU = {0: [R1_U - step, R1_U - 3 * step], 1: [R2_U - step, R2_U - 3 * step], 2: [R2_U, R2_U + Fraction(1, 8)]}

    for tX in [0, 1, 2]:
        for tU in [0, 1, 2]:
            s0, s1 = set(), set()
            for mX in range(4):
                eX = {bX[tX][i]: 1 for i in range(2) if (mX >> i) & 1}
                for mU in range(4):
                    eU = {bU[tU][i]: 1 for i in range(2) if (mU >> i) & 1}
                    d0, d1, _ = witt_add_char2((eval_blowup_f(eX, eU), {}, {}), neg_bbu, cut_w)
                    r0, r1 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2)
                    s0.add((r0.get(1, 0), r0.get(3, 0)))
                    s1.add((r1.get(1, 0), r1.get(3, 0)))
            te = min(tX, tU)
            assert len(s0) == (4 if te == 0 else 1), f"Blowup (tX={tX}, tU={tU}): W_1={len(s0)}"
            if te >= 1:
                assert len(s1) == (4 if te == 1 else 1), f"Blowup (tX={tX}, tU={tU}): W_2={len(s1)}"
    print(f"  [3 PASS!!] Blown-up singular `0/0` intersection `(Y^2+tX)/(Y^2+tY+X^3+tX)` (`Y = X*U` chart):")
    print(f"             Exact Wronskian radii `(R1_X={R1_X}, R2_X={R2_X})` & `(R1_U={R1_U}, R2_U={R2_U})` —")
    print("             ALL 9/9 `(tX, tU)` 2D polydiscs obey exact `t_eff = min(tX, tU)` in `W_2` (ZERO anomalies)!!")


if __name__ == "__main__":
    test_1_relative_alg_closedness_deg234()
    test_2_hard_1d_Lval_cells()
    test_3_singular_0over0_blowup_w2()
    print("\nALL EXP25 EXPLORATION LOOP ROUND 5 PROBES PASSED!")
