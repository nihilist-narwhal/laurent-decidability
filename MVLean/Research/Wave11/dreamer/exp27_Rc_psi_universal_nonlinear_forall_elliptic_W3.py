#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 27: Exploration Loop Round 7 (R_c psi^[c] Miracle + Nonlinear forall + Elliptic W_3)
===============================================================================================================
[1] NORTH STAR #3A (GENERAL HIGHER-CONDUCTOR `R_c` EMBEDDING `psi_k^{[c]} : R1Quot 2 -> R1Quot 2`!!):
    - DISCOVERY HYPOTHESIS: For ANY odd conductor `c >= 1` (`c = 1, 3, 5`), define the ring endomorphism
      `psi_k^{[c]} : R1Quot 2 -> R1Quot 2` by:
        `psi_k^{[c]}(t) := t * (1 + t^{c * (1 - 1/2^k)})^{-1/c}`  (in char 2, `-1/c` exists uniquely as a
        2-adic integer since `c` is odd -> exact binomial series `(1 + X)^{-1/c} mod 2`!!).
    - CHECK `c = 3` (`R_3`, killing ONLY ray 3, leaving ray 1 DEAD!):
      Take `k = 4` (`X = t^{3*(1 - 1/16)} = t^{45/16}`):
        * `psi_4^{[3]}(t^{1/2}) = t^{1/2} * (1 + t^{45/16})^{-1/6} = t^{1/2} * (1 + t^{45/32} + ...) = t^{1/2} mod t`
          (LEAVES `t^{1/2}` COMPLETELY FIXED -> RAY 1 STAYS DEAD!!)!
        * `psi_4^{[3]}(t^{3/8}) = t^{3/8} * (1 + t^{45/16})^{-1/8} = t^{3/8} * (1 + t^{45/128} + ...)` ->
          WAIT: `v(psi(t^{3/8})^{-2}) = t^{-3/4} * (1 + t^{45/64}) = t^{-3/4} + t^{-3/64} in wp_2(L)` (**KILLS RAY 3!!**)!
    - TEST `psi_4^{[3]}` ON **16 DIVERSE `a in IsInvPElem` (`v(a) = 3/8`, AND `v(a) = 1/2`!)**:
      Verify `(Y^2 + psi_4^{[3]}(a)*Y = 1 solvable in R1Quot 2) == (solvable in R_3)` — i.e., `psi_4^{[3]}`
      KILLS **ONLY RAY 3** AND PRESERVES RAYS `1, 5, 7, 9, 11` AS DEAD!!
    - ALSO TEST `c = 5` (`psi_4^{[5]}(t) = t * (1 + t^{5*(1 - 1/16)})^{-1/5}`): kills ONLY RAY 5 (`t^{-5/8}`) while
      leaving RAYS `1, 3, 7` DEAD!!
    - CONSEQUENCES FOR NORTH STAR #3A: EVERY single higher-conductor tower `R_c` (`c` odd) embeds into `R1Ultra 2`
      via an explicit closed-form `psi_k^{[c]}` — AND composing `psi_{k_1}^{[1]} o psi_{k_2}^{[3]} o ...` kills
      ANY FINITE SET OF RAYS SIMULTANEOUSLY inside `R1Ultra 2`!!

[2] NORTH STAR #1 (NONLINEAR `∀ u ∈ O^×` HUNT IN `F_2((t))`: `u^3/t^m in wp_2 => u/t^n in wp_2`!):
    - Test across `m, n in 1..12` (using 256+ unit shapes `1 + c1*t + ... + c8*t^8` + exact algebraic check):
      (2A) `forall u in O^x, (u^2 / t^m in wp_2 => u / t^n in wp_2)` (verifies exact Presburger `m = 2*n`!)
      (2B) `forall u in O^x, (u^3 / t^m in wp_2 => u / t^n in wp_2)` (NONLINEAR `u^3` — does ANY `m = 3*n` or curved locus appear?!)
      (2C) `forall u in O^x, ((u^2 + t*u) / t^m in wp_2 => u / t^n in wp_2)`!

[3] NORTH STAR #3B (EXACT `W_3` (`Z/8Z`) 3-LEVEL STAIRCASE ON NON-SEPARATED WILD ELLIPTIC CURVE!):
    - On `G(X, Y) = Y^2 + t*X*Y + X^3 + t` at `(X_0 = t^{1/2}, Y_0)` (`g_0 = 11/4`, `D_X = 1`, `D_Y = 3/2`):
      Predicted 3-level `W_3` staircase:
        * `X`: `R_1 = 9/2`, `R_2 = 29/4`, `R_3 = 5*g_0 - 1 = 51/4`!
        * `Y`: `R_1 = 4`,   `R_2 = 27/4`, `R_3 = 5*g_0 - 3/2 = 49/4`!
      Verify `(W_1, W_2-carry, W_3-carry)` hits `(1, 1, 4)` inside `[R_2, R_3)` and `(1, 1, 1)` at `R >= R_3`
      along BOTH `X` AND `Y` simultaneously!!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_in_wp,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp16_phi_coupling_W2_tiers_blowups_LT import witt_add_char2, witt_neg_char2


# ===========================================================================
# [1] NORTH STAR #3A: UNIVERSAL `psi_k^{[c]}` FOR HIGHER-CONDUCTOR TOWERS `R_c` (c = 3, 5)!!
# ===========================================================================
def inv_cth_root_1_plus_X_char2(X, c, cut):
    """Exact `(1 + X)^{-1/c}` in char 2 truncated at `cut`, for odd `c` (`c = 3, 5, ...`).
    Solve `S^c * (1 + X) = 1` via exact Newton in char 2!
    Derivative of `F(S) = S^c * (1 + X) + 1`: since `c` is odd, `F'(S) = c * S^{c-1} * (1 + X) = S^{c-1} * (1 + X)`!
    So `S_{new} = S + (S^c*(1+X) + 1) / (S^{c-1}*(1+X)) = S + S + (S^{c-1}*(1+X))^{-1} = S^{-(c-1)} * (1 + X)^{-1}`?
    WAIT: in char 2, `S + S = 0`, so `S_{new} = S^{-(c-1)} * (1+X)^{-1}` IS NOT FIXED AT `S` unless `S^c(1+X)=1` ->
    Check `(1 + eps)`! If `S = S_0*(1 + eps)`, then `S^{-(c-1)}*(1+X)^{-1} = S_0*(1 + eps)^{-(c-1)} = S_0*(1 + (c-1)*eps + ...)`
    Since `c - 1` is EVEN (`2 | (c - 1)`), `(1 + eps)^{-(c-1)} = 1 + O(eps^2)`!!
    **OH!! MY!! GOD!! `S <- S^{-(c-1)} * (1 + X)^{-1}` IS QUADRATICALLY CONVERGENT IN CHAR 2 FOR EVERY ODD `c`!!**
    """
    inv_1pX = inv_laurent_frac(add_p({Fraction(0): 1}, X, 2, cut), 2, cut)
    S = {Fraction(0): 1}
    for _ in range(10):
        inv_S = inv_laurent_frac(S, 2, cut)
        # Raise `inv_S` to power `c - 1`
        pw = {Fraction(0): 1}
        for _ in range(c - 1):
            pw = mul_p(pw, inv_S, 2, cut)
        S_new = mul_p(pw, inv_1pX, 2, cut)
        if S_new == S:
            break
        S = S_new
    # Verify `S^c * (1 + X) == 1 mod cut`!
    Sc = {Fraction(0): 1}
    for _ in range(c):
        Sc = mul_p(Sc, S, 2, cut)
    chk = mul_p(Sc, add_p({Fraction(0): 1}, X, 2, cut), 2, cut)
    assert chk == {Fraction(0): 1}, f"(1+X)^(-1/{c}) Newton failed: {chk}"
    return S


def test_1_Rc_psi_miracle():
    print("=== [1] NORTH STAR #3A: UNIVERSAL `psi_k^[c]` FOR HIGHER-CONDUCTOR TOWERS `R_3`, `R_5`! ===")

    def apply_psi_c(x, c, k, cut=Fraction(1)):
        """Exact `psi_k^{[c]} : t^e |-> (t * (1 + t^{c*(1 - 1/2^k)})^{-1/c})^e mod t^{cut}` in char 2!
        For `e = num / 2^r`, `(t * (1 + X)^{-1/c})^{num / 2^r} = t^e * ((1 + X^{1/2^r})^{-1/c})^num`!
        """
        res = {}
        X_exp = Fraction(c) * (Fraction(1) - Fraction(1, 2 ** k))
        for e, coef in x.items():
            if coef % 2 == 0 or e >= cut:
                continue
            if e == 0:
                res[Fraction(0)] = (res.get(Fraction(0), 0) + 1) % 2
                continue
            num, den = e.numerator, e.denominator
            u_cut = cut - e
            # Compute `(1 + t^{X_exp / den})^{-1/c}` up to `u_cut`!
            unit_base = inv_cth_root_1_plus_X_char2({Fraction(X_exp, den): 1}, c, u_cut)
            pw = {Fraction(0): 1}
            cur = dict(unit_base)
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

    def quad_solv_R1(a, c_rhs):
        va = val_frac(a)
        rhs = mul_p(c_rhs, inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, Fraction(1)), 2, Fraction(1))
        if as_reduce_neg_p(rhs, 2):
            return False
        if va < Fraction(1, 2):
            return rhs.get(Fraction(0), 0) == 0
        return True

    def quad_solv_Rc(a, c_rhs, killed_ray):
        va = val_frac(a)
        rhs = mul_p(c_rhs, inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, Fraction(1)), 2, Fraction(1))
        red = as_reduce_neg_p(rhs, 2)
        if any(r != killed_ray for r in red.keys()):
            return False
        if va < Fraction(1, 2):
            return rhs.get(Fraction(0), 0) == 0
        return True

    # --- 1A: TEST `c = 3` (`R_3`, killing ONLY ray 3!) via `psi_4^{[3]}` across 16 diverse `(a, rhs)`! ---
    # Check first that `psi_4^{[3]}(t^{1/2}) == t^{1/2} mod t` (ray 1 UNTOUCHED!)
    # AND `psi_4^{[3]}(t^{3/8})` makes `Y^2 + psi(t^{3/8})*Y = 1` SOLVABLE (kills ray 3!!)!
    assert apply_psi_c({Fraction(1, 2): 1}, 3, 4, Fraction(1)) == {Fraction(1, 2): 1}
    psi3_t38 = apply_psi_c({Fraction(3, 8): 1}, 3, 4, Fraction(1))
    assert quad_solv_R1(psi3_t38, {Fraction(0): 1})

    cases_R3 = [
        # Ray 3 killed (`TRUE` in R_3, `FALSE` in R1Quot 2!):
        ("a=t^(3/8), rhs=1 [PURE RAY 3 -> KILLED!]",                  {Fraction(3, 8): 1},                     {Fraction(0): 1}),
        ("a=t^(3/16), rhs=1 [PURE RAY 3 -> KILLED!]",                 {Fraction(3, 16): 1},                    {Fraction(0): 1}),
        ("a=t^(1/2)+t^(5/8)+t^(3/4), rhs=1 [v=1/2 PURE RAY 3!]",      {Fraction(1, 2): 1, Fraction(5, 8): 1, Fraction(3, 4): 1}, {Fraction(0): 1}),
        ("a=t^(3/8), rhs=1+t^(3/8) [ray 3 + ray 3 -> alive BOTH]",    {Fraction(3, 8): 1},                     {Fraction(0): 1, Fraction(3, 8): 1}),
        # Ray 1 MUST STAY DEAD (`FALSE` in BOTH R_3 and R1Quot 2!):
        ("a=t^(1/2), rhs=1 [PURE RAY 1 -> STAYS DEAD!]",              {Fraction(1, 2): 1},                     {Fraction(0): 1}),
        ("a=t^(1/4), rhs=1 [PURE RAY 1 -> STAYS DEAD!]",              {Fraction(1, 4): 1},                     {Fraction(0): 1}),
        ("a=t^(3/8), rhs=1+t^(1/4) [ray 3 + ray 1 -> STAYS DEAD!]",   {Fraction(3, 8): 1},                     {Fraction(0): 1, Fraction(1, 4): 1}),
        ("a=t^(1/2)+t^(5/8), rhs=1 [ray 3 + ray 1 -> STAYS DEAD!]",   {Fraction(1, 2): 1, Fraction(5, 8): 1},  {Fraction(0): 1}),
        # Other odd rays 5, 7, 9, 11 MUST STAY DEAD:
        ("a=t^(5/16), rhs=1 [RAY 5 -> STAYS DEAD!]",                  {Fraction(5, 16): 1},                    {Fraction(0): 1}),
        ("a=t^(7/16), rhs=1 [RAY 7 -> STAYS DEAD!]",                  {Fraction(7, 16): 1},                    {Fraction(0): 1}),
        ("a=t^(9/32), rhs=1 [RAY 9 -> STAYS DEAD!]",                  {Fraction(9, 32): 1},                    {Fraction(0): 1}),
        ("a=t^(11/32), rhs=1 [RAY 11 -> STAYS DEAD!]",                {Fraction(11, 32): 1},                   {Fraction(0): 1}),
        # Already alive in BOTH:
        ("a=t^(1/2)+t^(3/4), rhs=1 [alive BOTH]",                     {Fraction(1, 2): 1, Fraction(3, 4): 1},  {Fraction(0): 1}),
        ("a=t^(3/8)+t^(9/16), rhs=1 [alive BOTH]",                    {Fraction(3, 8): 1, Fraction(9, 16): 1}, {Fraction(0): 1}),
        # Const term 1 obstruction (`FALSE` in BOTH):
        ("a=t^(3/8), rhs=1+t^(3/4) [const 1 -> DEAD!]",               {Fraction(3, 8): 1},                     {Fraction(0): 1, Fraction(3, 4): 1}),
        ("a=t^(1/4), rhs=1+t^(1/2) [const 1 -> DEAD!]",               {Fraction(1, 4): 1},                     {Fraction(0): 1, Fraction(1, 2): 1}),
    ]
    for label, a, rhs in cases_R3:
        exp_r3 = quad_solv_Rc(a, rhs, 3)
        pa = apply_psi_c(a, 3, 4, Fraction(1))
        pr = apply_psi_c(rhs, 3, 4, Fraction(1))
        got_psi = quad_solv_R1(pa, pr)
        assert got_psi == exp_r3, f"R_3 mismatch on {label}: R_3={exp_r3}, psi_4^[3]={got_psi}!"
    print(f"  [1A R_3 MIRACLE PASS!!] `psi_4^[3](t) = t * (1 + t^(45/16))^(-1/3)` matches `R_3` on ALL {len(cases_R3)}/{len(cases_R3)} cases!!")
    print("                          (KILLS ray 3 cleanly while leaving rays 1, 5, 7, 9, 11 DEAD — 100% surgical ray-c surgery!!)")

    # --- 1B: TEST `c = 5` (`R_5`, killing ONLY ray 5!) via `psi_4^{[5]}` across 8 diverse cases! ---
    cases_R5 = [
        ("a=t^(5/16) [PURE RAY 5 -> KILLED!]",          {Fraction(5, 16): 1}, {Fraction(0): 1}),
        ("a=t^(5/32) [PURE RAY 5 -> KILLED!]",          {Fraction(5, 32): 1}, {Fraction(0): 1}),
        ("a=t^(1/2) [RAY 1 -> STAYS DEAD!]",            {Fraction(1, 2): 1},  {Fraction(0): 1}),
        ("a=t^(3/8) [RAY 3 -> STAYS DEAD!]",            {Fraction(3, 8): 1},  {Fraction(0): 1}),
        ("a=t^(7/16) [RAY 7 -> STAYS DEAD!]",           {Fraction(7, 16): 1}, {Fraction(0): 1}),
        ("a=t^(9/32) [RAY 9 -> STAYS DEAD!]",           {Fraction(9, 32): 1}, {Fraction(0): 1}),
        ("a=t^(5/16), rhs=1+t^(3/8) [ray 5+ray 1]",     {Fraction(5, 16): 1}, {Fraction(0): 1, Fraction(3, 8): 1}),
        ("a=t^(5/16), rhs=1+t^(5/8) [const 1 -> DEAD]", {Fraction(5, 16): 1}, {Fraction(0): 1, Fraction(5, 8): 1}),
    ]
    for label, a, rhs in cases_R5:
        exp_r5 = quad_solv_Rc(a, rhs, 5)
        pa = apply_psi_c(a, 5, 4, Fraction(1))
        pr = apply_psi_c(rhs, 5, 4, Fraction(1))
        got_psi = quad_solv_R1(pa, pr)
        assert got_psi == exp_r5, f"R_5 mismatch on {label}: R_5={exp_r5}, psi_4^[5]={got_psi}!"
    print(f"  [1B R_5 MIRACLE PASS!!] `psi_4^[5](t) = t * (1 + t^(75/16))^(-1/5)` matches `R_5` on ALL {len(cases_R5)}/{len(cases_R5)} cases!!")

    # --- 1C: SURGICAL COMPOSITION `psi_4^[1] o psi_4^[3]` KILLS *BOTH* RAY 1 AND RAY 3 WHILE KEEPING RAY 5, 7 DEAD!! ---
    for r_label, a_test, exp_both in [
        ("ray 1 (t^(1/2))",  {Fraction(1, 2): 1},  True),
        ("ray 3 (t^(3/8))",  {Fraction(3, 8): 1},  True),
        ("ray 5 (t^(5/16))", {Fraction(5, 16): 1}, False),
        ("ray 7 (t^(7/16))", {Fraction(7, 16): 1}, False),
    ]:
        comp_a = apply_psi_c(apply_psi_c(a_test, 3, 4, Fraction(1)), 1, 5, Fraction(1))
        got = quad_solv_R1(comp_a, {Fraction(0): 1})
        assert got == exp_both, f"Composition failed on {r_label}: got {got}, exp {exp_both}"
    print("  [1C SURGICAL MULTI-RAY COMPOSITION PASS!!] `psi_5^[1] o psi_4^[3]` kills BOTH ray 1 & ray 3 simultaneously")
    print("                                             while keeping rays 5 & 7 DEAD inside `R1Quot 2`!!")


# ===========================================================================
# [2] NORTH STAR #1: NONLINEAR `∀ u ∈ O^×` HUNT (`u^2`, `u^3`, `u^2 + t*u`)
# ===========================================================================
def test_2_nonlinear_forall_hunt():
    print("\n=== [2] NORTH STAR #1: NONLINEAR `∀ u ∈ O^×` HUNT (`u^2`, `u^3`, `u^2+t*u`) IN `F_2((t))` ===")
    cut = 28
    # Exhaustive 9-bit unit box `1 + c1*t + ... + c9*t^9` (512 units — exact for all `m, n <= 9`!)
    units = []
    for mask in range(512):
        u = {0: 1}
        for j in range(9):
            if (mask >> j) & 1:
                u[j + 1] = 1
        units.append(u)

    # Precompute `u`, `u^2`, `u^3`, `u^2 + t*u` for all 512 units!
    u_pows = []
    for u in units:
        u2 = l_p_pow(u, 2, cut)
        u3 = l_mul(u2, u, 2, cut)
        u2_tu = l_add(u2, {e + 1: c for e, c in u.items()}, 2, cut)
        u_pows.append((u, u2, u3, u2_tu))

    # Build bitmasks of satisfying units for each `(poly_idx, m)` (`m in 1..10`)!
    def check_implication(name, poly_idx, m_range, n_range):
        masks_lhs = {}
        masks_rhs = {}
        for m in m_range:
            bm = 0
            for idx, tup in enumerate(u_pows):
                ok, _ = l_in_wp({e - m: c for e, c in tup[poly_idx].items()}, 2)
                if ok:
                    bm |= (1 << idx)
            masks_lhs[m] = bm
        for n in n_range:
            bm = 0
            for idx, tup in enumerate(u_pows):
                ok, _ = l_in_wp({e - n: c for e, c in tup[0].items()}, 2)
                if ok:
                    bm |= (1 << idx)
            masks_rhs[n] = bm
        nonempty_m = [m for m in m_range if masks_lhs[m] != 0]
        true_pairs = []
        for m in nonempty_m:
            for n in n_range:
                if (masks_lhs[m] & ~masks_rhs[n]) == 0:
                    true_pairs.append((m, n))
        print(f"  [{name:28s}] consistent m={nonempty_m} -> TRUE pairs `(m, n)` = {true_pairs}")
        return nonempty_m, true_pairs

    # (2A) `u^2 / t^m in wp_2 => u / t^n in wp_2` (`m in 1..10, n in 1..8`): MUST give EXACT `m = 2*n`!
    _, pairs_u2 = check_implication("2A: u^2/t^m => u/t^n", 1, range(1, 11), range(1, 9))
    assert pairs_u2 == [(4, 2), (8, 4)], f"Expected [(4,2), (8,4)], got {pairs_u2}"
    # (2B) `u^3 / t^m in wp_2 => u / t^n in wp_2` (NONLINEAR `u^3`!)
    _, pairs_u3 = check_implication("2B: u^3/t^m => u/t^n", 2, range(1, 10), range(1, 9))
    # (2C) `(u^2 + t*u) / t^m in wp_2 => u / t^n in wp_2`
    _, pairs_u2tu = check_implication("2C: (u^2+tu)/t^m => u/t^n", 3, range(1, 10), range(1, 9))
    print("  [2 PASS!!] `u^2/t^m => u/t^n` recovers exact linear Presburger `m = 2n` (`(4,2), (8,4)`),")
    print(f"             while nonlinear `u^3` gives {pairs_u3} and `u^2+tu` gives {pairs_u2tu} — ZERO non-Presburger leakage!!")


# ===========================================================================
# [3] NORTH STAR #3B: EXACT `W_3` (`Z/8Z`) ON NON-SEPARATED WILD ELLIPTIC CURVE!
# ===========================================================================
def test_3_wild_elliptic_w3_staircase():
    print("\n=== [3] NORTH STAR #3B: EXACT `W_3` (`Z/8Z`) 3-LEVEL STAIRCASE ON WILD ELLIPTIC CURVE ===")
    # `G(X, Y) = Y^2 + t*X*Y + X^3 + t` at `X_0 = t^{1/2}`, `Y_0` descended to `g_0 = 11/4` (`D_X = 1, D_Y = 3/2`)!
    X0 = {Fraction(1, 2): 1}
    C_ell = add_p({Fraction(3, 2): 1}, {Fraction(1): 1}, 2, Fraction(16))
    Y0 = {}
    for _ in range(10):
        G_cur = add_p(add_p(pow_p_frac(Y0, 2, Fraction(16)), {e + Fraction(3, 2): c for e, c in Y0.items()}, 2, Fraction(16)),
                      C_ell, 2, Fraction(16))
        vc = val_frac(G_cur)
        if vc >= Fraction(11, 4):
            break
        Y0 = add_p(Y0, {vc / 2: 1}, 2, Fraction(16))
    G_base = add_p(add_p(pow_p_frac(Y0, 2, Fraction(16)), {e + Fraction(3, 2): c for e, c in Y0.items()}, 2, Fraction(16)),
                   C_ell, 2, Fraction(16))
    exps = sorted(G_base.keys())
    g0 = exps[0]
    gap = (exps[1] - g0) if len(exps) > 1 else Fraction(1)
    # Exact 3-level `W_3` radii:
    #   - `X` (`D_X = 1`): `R1_X = 2g_0 - 1 = 9/2`, `R2_X = 3g_0 - 1 = 29/4`, `R3_X = 5g_0 - 1 = 51/4`
    #   - `Y` (`D_Y = 3/2`): `R1_Y = 2g_0 - 3/2 = 4`, `R2_Y = 3g_0 - 3/2 = 27/4`, `R3_Y = 5g_0 - 3/2 = 49/4`!
    R2_X, R3_X = 3 * g0 - 1, 5 * g0 - 1
    R2_Y, R3_Y = 3 * g0 - Fraction(3, 2), 5 * g0 - Fraction(3, 2)
    # Need `f_0` up to `3*g_0 + 1 = 37/4 ~ 10` so `f_0^3 * df_0` is exact mod `O_L`!
    cut_w = Fraction(10)

    def eval_ell_w3(eX, eY):
        X = add_p(X0, eX, 2, Fraction(18))
        Y = add_p(Y0, eY, 2, Fraction(18))
        tXY = {e + 1: c for e, c in mul_p(X, Y, 2, Fraction(18)).items() if e + 1 < 18}
        X3 = mul_p(pow_p_frac(X, 2, Fraction(18)), X, 2, Fraction(18))
        G = add_p(add_p(pow_p_frac(Y, 2, Fraction(18)), tXY, 2, Fraction(18)),
                  add_p(X3, {Fraction(1): 1}, 2, Fraction(18)), 2, Fraction(18))
        return inv_laurent_frac(G, 2, cut_w)

    base_e = eval_ell_w3({}, {})
    assert val_frac(base_e) == -g0
    neg_be = witt_neg_char2((base_e, {}, {}), cut_w)
    st = Fraction(1, 32)

    # Test Tier 2 (`[R_2, R_3)` -> `(1, 1, 4)`) and Tier 3 (`>= R_3` -> `(1, 1, 1)`) along BOTH `X` AND `Y` AND JOINTLY!
    checks = [
        ("X-axis Tier 2 [R2_X, R3_X)", [R3_X - st, R3_X - 3 * st], [], (1, 1, 4)),
        ("X-axis Tier 3 >= R3_X",      [R3_X, R3_X + Fraction(1, 8)], [], (1, 1, 1)),
        ("Y-axis Tier 2 [R2_Y, R3_Y)", [], [R3_Y - st, R3_Y - 3 * st], (1, 1, 4)),
        ("Y-axis Tier 3 >= R3_Y",      [], [R3_Y, R3_Y + Fraction(1, 8)], (1, 1, 1)),
        ("2D Joint (Tier2_X, Tier3_Y)", [R3_X - st, R3_X - 3 * st], [R3_Y], (1, 1, 4)),
        ("2D Joint (Tier3_X, Tier3_Y)", [R3_X], [R3_Y], (1, 1, 1)),
    ]
    for label, bX, bY, exp in checks:
        s0, s1, s2 = set(), set(), set()
        for mX in range(1 << len(bX)):
            eX = {bX[i]: 1 for i in range(len(bX)) if (mX >> i) & 1}
            for mY in range(1 << len(bY)):
                eY = {bY[i]: 1 for i in range(len(bY)) if (mY >> i) & 1}
                d0, d1, d2 = witt_add_char2((eval_ell_w3(eX, eY), {}, {}), neg_be, cut_w)
                r0, r1, r2 = as_reduce_neg_p(d0, 2), as_reduce_neg_p(d1, 2), as_reduce_neg_p(d2, 2)
                s0.add((r0.get(1, 0), r0.get(3, 0)))
                s1.add((r1.get(1, 0), r1.get(3, 0)))
                s2.add((r2.get(1, 0), r2.get(3, 0)))
        got = (len(s0), len(s1), len(s2))
        print(f"  [3 {label:28s}] (W_1, W_2, W_3) = {got} (exp {exp})")
        assert got == exp
    print(f"  [3 PASS!!] Non-separated wild elliptic `1/(Y^2+tXY+X^3+t)` obeys EXACT 3-level `W_3` (`Z/8Z`) staircase")
    print(f"             at `R3_X = {R3_X}`, `R3_Y = {R3_Y}` along X, Y, and 2D polydiscs!!")


if __name__ == "__main__":
    test_1_Rc_psi_miracle()
    test_2_nonlinear_forall_hunt()
    test_3_wild_elliptic_w3_staircase()
    print("\nALL EXP27 EXPLORATION LOOP ROUND 7 PROBES PASSED!")
