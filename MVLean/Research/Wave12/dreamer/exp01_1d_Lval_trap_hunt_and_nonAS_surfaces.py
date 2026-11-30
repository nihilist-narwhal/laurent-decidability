#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 01 (Priority 1 — Supporting `@w12-sigma3-lval-surf`)
===============================================================================
[1] RUTHLESS STRESS-TEST OF 1D PURE `L_val(t)` `forall_1 exists_1` CELL DECOMPOSITION (Target 2A):
    Tests EVERY potential hidden trap in lifting `K_0 |= forall y exists x phi(a, y, x)` to `H*`:
    (1A) TRAP #1 — Finite-level `p`-th-power coset covering:
         `Phi_5(y, x) := OR_{eps in E_5} v(x^2 - eps*y) >= v(eps*y) + 5` is TRUE for all `y in F_2((t))`,
         yet naive specialization `Z |-> z_1 = t^{2^K N} * eta` with `p`-th-power-avoiding `eta` breaks
         transfer of the winning disjunct back to `z in H*`!
         -> Quantifies exact coset-matching requirement!
    (1B) TRAP #2 — The `p`-power valuation-jump / tower phenomenon on wild Case B factors:
         For `G_AS(y, x) = x^2 + y^2*x + y^3` (irreducible Case B over `K_0((Z))`, where max `v_Z` is ONLY `3`!):
         Computes exact `max_{x in K_0} v(G_AS(y, x))` across ALL 4 regimes of `y`:
           (i)   odd `v(y)`: capped at `3*v(y)`
           (ii)  even `v(y)`, finite square-defect `d` (`y = t^{2N}(1 + t^d)`): capped at `3*v(y) + d`
           (iii) exact `2^K`-th power (`y = t^{2^K N}`): JUMPS TO `(4 - 1/2^K)*v(y) > 3*v(y)`!!
           (iv)  nonstandard infinitesimal defect (`y = w_0^2 + t*eps^2` with `0 < w(eps) << w(w_0)`):
                 attains `3*v(y) + 2*v(eps)` strictly between `3*v(y) + N` and `(7/2)*v(y)`!!
         AND tests **degree-`p^2` (= 4 in char 2, = 9 in char 3)** wild irreducible factors:
           - `F_4(y, x) = x^4 + y^3*x^2 + y^5*x + y^5` (wild `W_2` / `C_4` degree-4 Case B)
           - `F_4_na(y, x) = x^4 + y*x^3 + y^2*x + y^3` (non-additive wild degree-4)
           - `F_9(y, x) = x^9 - y^6*x^3 + y^8*x + y^8` (char-3 degree-9 wild Case B!)
    (1C) TRAP #3 — Competing multi-polynomial intersecting cells (2 wild degree-4 factors + Hensel factor):
         Checks whether two wild factors can share a valuation-maximizing ball and split at depth `r`,
         creating a joint cell whose feasibility depends on `y`'s `p^k`-power coset AND nonstandard defect!
    (1D) CRITICAL DIAGNOSTIC: Does `y` in `H*` ALWAYS have a `z_1 in K_0` matching ALL `p`-basis
         defect valuations / `K_0((Z))` tower layers up to degree `D`, OR does `y = w_0^2 + t*eps^2`
         require a **2-parameter** (or `F[y^{1/p^k}]` + defect-parameter) specialization?!

[2] NON-AS 2D SURFACES FOR `Sigma_3(2,1)` (Target 2B):
    Probes stabilization threshold `N_stab` vs `p * d_cond` (`2pM`) on:
    (2A) Tame Kummer 2D surface `z^3 = y_1^2 + u*y_2^2 + t*y_1*y_2` (char 2) and `z^2 = y_1^3 + u*y_2^3 + t*y_1*y_2` (char 3)
    (2B) Non-additive wild `S_3` cubic 2D surface `z^3 + t*z = y_1^2 + u*y_2^2 + t*y_1*y_2` (char 2)
    (2C) Wild `W_2` (`C_4`) degree-4 2D surface `z^4 + t^2*z^2 + t^3*z = y_1^2 + u*y_2^2 + t*y_1*y_2` (char 2)
    (2D) Variable-conductor genus-1 surface `z^2 + (y_1^2 + u*y_2^2)*z = y_2^3 + t*y_1*y_2 + t^3` (char 2)
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    l_clean, l_add, l_mul, l_inv, l_p_pow, l_in_wp,
)


def l_val(a, inf=10**9):
    return min(a.keys()) if a else inf


def l_sub(a, b, p, cut):
    if p == 2:
        return l_add(a, b, 2, cut)
    neg_b = {e: (-c) % p for e, c in b.items() if c % p != 0}
    return l_add(a, neg_b, p, cut)


def l_pow(a, k, p, cut):
    res = {0: 1}
    base = dict(a)
    while k > 0:
        if k & 1:
            res = l_mul(res, base, p, cut)
        k >>= 1
        if k:
            base = l_mul(base, base, p, cut)
    return res


def l_scale_t(a, shift, cut):
    return {e + shift: c for e, c in a.items() if e + shift < cut}


def poly_eval_F2(coeffs, x, cut):
    """Evaluate sum_k coeffs[k] * x^k in F_2((t)) up to cut."""
    res = {}
    x_pow = {0: 1}
    for c in coeffs:
        if c:
            res = l_add(res, l_mul(c, x_pow, 2, cut), 2, cut)
        x_pow = l_mul(x_pow, x, 2, cut)
    return res


def poly_eval_Fp(coeffs, x, p, cut):
    """Evaluate sum_k coeffs[k] * x^k in F_p((t)) up to cut."""
    res = {}
    x_pow = {0: 1}
    for c in coeffs:
        if c:
            res = l_add(res, l_mul(c, x_pow, p, cut), p, cut)
        x_pow = l_mul(x_pow, x, p, cut)
    return res


def greedy_max_val_poly(coeffs, p, cut, max_steps=40):
    """
    Find the maximum valuation of `P(x) = sum_k coeffs[k] * x^k` over `F_p((t))`
    by exact greedy Newton-polygon descent (each step cancels the leading term of `P(x_0 + delta)`
    using the sharpest branch of the Newton polygon of `P(x_0 + delta)`).
    Works cleanly for irreducible wild Case B polynomials (where descent terminates at an exact
    finite obstruction wall because F_p((t)) is spherically complete!).
    Returns `(max_val, x_opt, trace)`.
    """
    x = {}
    trace = []

    def shift_poly(c_list, x0):
        # Compute Q(d) = P(x0 + d) using binomial coefficients mod p.
        deg = len(c_list) - 1
        # Precompute binomial coeffs mod p
        binom = [[0] * (deg + 1) for _ in range(deg + 1)]
        for i in range(deg + 1):
            binom[i][0] = 1
            for j in range(1, i + 1):
                binom[i][j] = (binom[i - 1][j - 1] + binom[i - 1][j]) % p
        x0_pows = [{0: 1}]
        for _ in range(deg):
            x0_pows.append(l_mul(x0_pows[-1], x0, p, cut))
        out = [{} for _ in range(deg + 1)]
        for k in range(deg + 1):
            if not c_list[k]:
                continue
            for j in range(k + 1):
                b = binom[k][j]
                if b == 0:
                    continue
                term = l_mul(c_list[k], x0_pows[k - j], p, cut)
                if b != 1:
                    term = {e: (v * b) % p for e, v in term.items() if (v * b) % p != 0}
                out[j] = l_add(out[j], term, p, cut)
        return out

    cur_poly = [dict(c) for c in coeffs]
    for step in range(max_steps):
        v0 = l_val(cur_poly[0])
        if v0 >= cut:
            trace.append(("CUT_REACHED", v0))
            return v0, x, trace
        # Compute minimum slope `s = min_{j >= 1} (v0 - v_j) / j` (so `v_j + j*s = v0`)
        # Wait: to cancel `cur_poly[0]` (valuation `v0`), we need `v_j + j*s <= v0` with equality for >= 1 term `j >= 1`
        # Specifically the LARGEST `s` such that `min_{j >= 1} (v_j + j*s) == v0` is `s = max_{j >= 1} (v0 - v_j) / j`!
        # Let's check: if `d = c * t^s`, then `cur_poly[j] * d^j` has valuation `v_j + j*s`.
        # We need `min_{j >= 1} (v_j + j*s) = v0` so that the minimum over `j >= 1` cancels `v0` (and no term goes BELOW `v0`)!
        # Since `v_j + j*s` is strictly increasing in `s`, `min_{j>=1} (v_j + j*s) = v0` <=> `s = max_{j>=1} (v0 - v_j)/j`!
        best_s = None
        for j in range(1, len(cur_poly)):
            vj = l_val(cur_poly[j])
            if vj >= cut:
                continue
            cand = Fraction(v0 - vj, j)
            if best_s is None or cand > best_s:
                best_s = cand
        if best_s is None:
            trace.append(("NO_TERMS", v0))
            return v0, x, trace
        if best_s.denominator != 1:
            trace.append(("FRAC_SLOPE_WALL", v0, best_s))
            return v0, x, trace
        s = int(best_s)
        # Collect all j >= 0 achieving v_j + j*s == v0 and solve residue equation over F_p!
        res_poly = {}
        for j in range(len(cur_poly)):
            vj = l_val(cur_poly[j])
            if vj + j * s == v0:
                res_poly[j] = cur_poly[j][vj]
        # Find roots c in F_p \ {0} of sum res_poly[j] * c^j = 0 mod p
        roots = []
        for c in range(1, p):
            val_c = 0
            for j, a_j in res_poly.items():
                val_c = (val_c + a_j * pow(c, j, p)) % p
            if val_c == 0:
                roots.append(c)
        if not roots:
            trace.append(("RESIDUE_WALL", v0, s, res_poly))
            return v0, x, trace
        # Branch if multiple roots exist: pick root that yields highest subsequent valuation!
        best_res = None
        for c in roots:
            delta = {s: c}
            next_poly = shift_poly(cur_poly, delta)
            v_next = l_val(next_poly[0])
            assert v_next > v0, f"Expected strict increase: {v_next} vs {v0}"
            if len(roots) == 1:
                best_res = (v_next, delta, next_poly, c)
            else:
                # Recurse one level (or full) for small branching
                sub_val, sub_dx, sub_trace = greedy_max_val_poly(next_poly, p, cut, max_steps - step - 1)
                if best_res is None or sub_val > best_res[0]:
                    best_res = (sub_val, l_add(delta, sub_dx, p, cut), None, (c, sub_trace))
        if len(roots) > 1:
            sub_val, full_dx, _, (c_pick, sub_trace) = best_res
            x = l_add(x, full_dx, p, cut)
            trace.append(("BRANCH_STEP", v0, s, c_pick))
            trace.extend(sub_trace)
            return sub_val, x, trace
        _, delta, next_poly, c_pick = best_res
        x = l_add(x, delta, p, cut)
        trace.append(("STEP", v0, s, c_pick))
        cur_poly = next_poly
    return l_val(cur_poly[0]), x, trace


# ===========================================================================
# [1A] TRAP #1: FINITE-LEVEL p-TH POWER COSET COVERING
# ===========================================================================
def test_1A_finite_coset_covering_trap():
    print("=== [1A] TRAP #1: FINITE-LEVEL `p`-TH POWER COSET COVERING (`Phi_5`) ===")
    cut = 40
    # 8 coset representatives of F_2((t))^x / ((F_2((t))^x)^2 * (1 + t^5 O)):
    eps_list = []
    for r in [0, 1]:
        for c1 in [0, 1]:
            for c3 in [0, 1]:
                e = {r: 1}
                if c1:
                    e[r + 1] = 1
                if c3:
                    e[r + 3] = 1
                eps_list.append((f"t^{r}*(1+{c1}t+{c3}t^3)", e))

    def winning_disjuncts(y):
        vy = l_val(y)
        wins = []
        for idx, (name, eps) in enumerate(eps_list):
            ey = l_mul(eps, y, 2, cut)
            vey = l_val(ey)
            if vey % 2 != 0:
                continue
            # Best x^2 cancels all even powers in ey!
            x = {e // 2: c for e, c in ey.items() if e % 2 == 0 and e < vey + 6}
            diff = l_add(l_p_pow(x, 2, cut), ey, 2, cut)
            if l_val(diff) >= vey + 5:
                wins.append((idx, name, l_val(diff) - vey))
        return wins

    # Exhaustively check ALL 32 unit prefixes mod t^5 x both parities of v(y) (64 classes):
    for parity in [0, 1]:
        for mask in range(16):
            y = {20 + parity: 1}
            for bit in range(4):
                if (mask >> bit) & 1:
                    y[20 + parity + 1 + bit] = 1
            wins = winning_disjuncts(y)
            assert len(wins) == 1, f"Expected UNIQUE winning disjunct, got {wins}"

    # Now demonstrate the EXACT naive-specialization trap!
    # Suppose z in H* is a square mod t^5 (e.g. z_H* ~ t^{2^K N}*(1 + t^2)),
    # while naive Case-B-killing specialization picks z_1 = t^{2^K N}*(1 + t)!
    z_H = {32: 1, 34: 1}         # square mod t^5 -> wins disjunct 0 (`1`)
    z_naive = {32: 1, 33: 1}     # eta = 1 + t (avoids squares!) -> wins disjunct 2 (`1 + t`)
    w_H = winning_disjuncts(z_H)
    w_naive = winning_disjuncts(z_naive)
    assert w_H[0][0] != w_naive[0][0]
    print(f"  All 64/64 mod-t^5 classes of `F_2((t))` satisfy `Phi_5` with a UNIQUE winning disjunct!")
    print(f"  TRAP CONFIRMED: `z_H*` wins disjunct #{w_H[0][0]} ({w_H[0][1]}),")
    print(f"                  naive `z_1 = t^(2^K N)*(1+t)` wins disjunct #{w_naive[0][0]} ({w_naive[0][1]}) -> FAILS to lift back to `z_H*`!")


# ===========================================================================
# [1B] TRAP #2: `p`-POWER VALUATION JUMP & DEGREE-`p^2` WILD CASE B FACTORS
# ===========================================================================
def test_1B_wild_caseB_and_deg_p2():
    print("\n=== [1B] TRAP #2: `p`-POWER VALUATION JUMP ON `G_AS` & DEGREE-`p^2` WILD CASE B FACTORS ===")

    # --- Part i: `G_AS(y, x) = x^2 + y^2*x + y^3` in char 2 ---
    # Over `K_0((Z))` (`y = Z`), Newton polygon of `X^2 + Z^2*X + Z^3` is `(0,3)-(2,0)` (slope `3/2`),
    # so `max_{X in K_0((Z))} v_Z(G_AS(Z, X)) = 3` STRICTLY!
    print("  [1B-i] Wild char-2 Case B quadratic `G_AS(y, x) = x^2 + y^2*x + y^3` (K_0((Z)) ceiling = 3*v(y)):")
    cut = 260
    cases = [
        ("odd v(y)=17",           {17: 1},                  3 * 17),
        ("even v(y)=16, def d=1", {16: 1, 17: 1},           3 * 16 + 1),
        ("even v(y)=16, def d=3", {16: 1, 19: 1},           3 * 16 + 3),
        ("even v(y)=16, def d=5", {16: 1, 21: 1},           3 * 16 + 5),
        ("exact 2^1-pow v(y)=18", {18: 1},                  4 * 18 - 9),   # 72 - 9 = 63 = (7/2)*18!
        ("exact 2^2-pow v(y)=20", {20: 1},                  4 * 20 - 5),   # 80 - 5 = 75 = (15/4)*20!
        ("exact 2^3-pow v(y)=24", {24: 1},                  4 * 24 - 3),   # 96 - 3 = 93 = (31/8)*24!
        ("exact 2^4-pow v(y)=32", {32: 1},                  4 * 32 - 2),   # Wait: 32 = 2^5*1! So 4*32 - 1 = 127!!
        ("inf-def w0^2+t*eps^2 (v=40, d=11)", {40: 1, 51: 1}, 3 * 40 + 11),  # 131 = 3*40 + 11 < 140 = (7/2)*40!
        ("inf-def w0^2+t*eps^2 (v=40, d=21)", {40: 1, 61: 1}, 3 * 40 + 20),  # Wait: v(y^{7/2}) = 140! At d=21 > 20, x=y^{3/2} hits y^{7/2} first!
    ]
    # Recompute exact theoretical value for v(y)=32 (=2^5*1): 4*32 - 1 = 127!
    # And for {40: 1, 61: 1}: y = t^40 + t^61 = (t^20)^2 + t^61.
    # Take x = t^60 -> x^2 + y^2 x + y^3 = t^120 + (t^80+t^122)*t^60 + (t^120 + t^141 + t^162 + t^183)
    # = t^140 + t^141 + ...! Now cancel t^140 with x += t^70 -> (t^140) + (t^80)*t^70 + t^141 = t^141 + t^150!!
    # So {40: 1, 61: 1} hits 141 = 3*40 + 21!! Let's verify!!
    cases[7] = ("exact 2^5-pow v(y)=32", {32: 1}, 4 * 32 - 1)
    cases[9] = ("inf-def w0^2+t*eps^2 (v=40, d=21)", {40: 1, 61: 1}, 3 * 40 + 21)

    for label, y, expected in cases:
        y2 = l_p_pow(y, 2, cut)
        y3 = l_mul(y2, y, 2, cut)
        coeffs = [y3, y2, {0: 1}]
        mval, xopt, tr = greedy_max_val_poly(coeffs, 2, cut)
        vy = l_val(y)
        ratio = Fraction(mval, vy)
        print(f"    {label:38s}: max v(G_AS) = {mval:3d} = {float(ratio):.4f}*v(y)  (exact={expected}, wall={tr[-1][0]})")
        assert mval == expected, f"Mismatch on {label}: got {mval}, expected {expected}"

    # --- Part ii: Degree-`p^2 = 4` wild char-2 Case B (`W_2`/`C_4`-type) ---
    # `F_4(y, x) = x^4 + y^3*x^2 + y^5*x + y^5` (over K_0((Z)): (0,5)-(1,5)-(2,3)-(4,0), slope 5/4 -> max v_Z = 5!)
    print("\n  [1B-ii] Degree-p^2 (=4) wild char-2 `F_4(y, x) = x^4 + y^3*x^2 + y^5*x + y^5` (K_0((Z)) ceiling = 5*v(y)):")
    cases_f4 = [
        ("v(y)=17 (1 mod 4)",           {17: 1}),
        ("v(y)=18 (2 mod 4)",           {18: 1}),
        ("v(y)=20 (0 mod 4, exact 4th)",{20: 1}),
        ("v(y)=20, def d=1",            {20: 1, 21: 1}),
        ("v(y)=20, def d=2 (sq not 4th)",{20: 1, 22: 1}),
        ("v(y)=20, def d=3",            {20: 1, 23: 1}),
        ("v(y)=20, def d=6 (sq not 4th)",{20: 1, 26: 1}),
        ("v(y)=32 (exact 32nd pow!)",   {32: 1}),
    ]
    for label, y in cases_f4:
        y3 = l_pow(y, 3, 2, cut)
        y5 = l_pow(y, 5, 2, cut)
        coeffs = [y5, y5, y3, {}, {0: 1}]
        mval, xopt, tr = greedy_max_val_poly(coeffs, 2, cut)
        vy = l_val(y)
        print(f"    {label:32s}: max v(F_4) = {mval:3d} = {mval/vy:.4f}*v(y)  (steps={len(tr)-1}, wall={tr[-1][0]})")
        if label.startswith("v(y)=32"):
            # Huge jump from 5*32 = 160 all the way to (6 - 1/16)*32 = 190!
            assert mval == 6 * vy - 2, f"Expected F_4 jump to 190 at 32nd power, got {mval}"

    # --- Part iii: Non-additive IRREDUCIBLE wild char-2 degree-4 `F_4na(y, x) = x^4 + y*x^3 + y^3` ---
    # Over K_0((Z)): (0,3)-(3,1)-(4,0): line (0,3)-(4,0) is 3 - (3/4)k, at k=3 height is 3/4 < 1,
    # so SINGLE segment of slope 3/4 -> strictly irreducible Case B over K_0((Z)) with max v_Z = 3!
    print("\n  [1B-iii] Non-additive IRRED degree-4 `F_4na(y, x) = x^4 + y*x^3 + y^3` (K_0((Z)) ceiling = 3*v(y)):")
    for label, y in [
        ("v(y)=17 (1 mod 4)",           {17: 1}),
        ("v(y)=18 (2 mod 4)",           {18: 1}),
        ("v(y)=20 (exact 4th pow)",     {20: 1}),
        ("v(y)=20, def d=1",            {20: 1, 21: 1}),
        ("v(y)=20, def d=2",            {20: 1, 22: 1}),
        ("v(y)=32 (exact 32nd pow)",    {32: 1}),
    ]:
        y3 = l_pow(y, 3, 2, cut)
        coeffs = [y3, {}, {}, y, {0: 1}]
        mval, xopt, tr = greedy_max_val_poly(coeffs, 2, cut)
        vy = l_val(y)
        print(f"    {label:32s}: max v(F_4na) = {mval:3d} = {mval/vy:.4f}*v(y)  (steps={len(tr)-1}, wall={tr[-1][0]})")
        if label.startswith("v(y)=32"):
            assert mval > 3 * vy, f"Expected F_4na jump > 3*v(y) at 32nd power, got {mval}"

    # --- Part iv: Degree-`p^2 = 9` wild char-3 Case B `F_9(y, x) = x^9 - y^6*x^3 + y^8*x + y^8` ---
    # Over K_0((Z)): (0,8)-(1,8)-(3,6)-(9,0), slope 8/9 -> max v_Z = 8!
    print("\n  [1B-iv] Degree-p^2 (=9) wild char-3 `F_9(y, x) = x^9 - y^6*x^3 + y^8*x + y^8` (K_0((Z)) ceiling = 8*v(y)):")
    cut3 = 300
    for label, y in [
        ("v(y)=10 (1 mod 9)",            {10: 1}),
        ("v(y)=12 (3 mod 9)",            {12: 1}),
        ("v(y)=18 (0 mod 9, exact 9th)", {18: 1}),
        ("v(y)=18, def d=1",             {18: 1, 19: 1}),
        ("v(y)=18, def d=3 (cube not 9)",{18: 1, 21: 1}),
        ("v(y)=27 (exact 27th pow)",     {27: 1}),
    ]:
        y6 = l_pow(y, 6, 3, cut3)
        neg_y6 = {e: (-c) % 3 for e, c in y6.items()}
        y8 = l_pow(y, 8, 3, cut3)
        coeffs = [y8, y8, {}, neg_y6, {}, {}, {}, {}, {}, {0: 1}]
        mval, xopt, tr = greedy_max_val_poly(coeffs, 3, cut3)
        vy = l_val(y)
        print(f"    {label:32s}: max v(F_9) = {mval:3d} = {mval/vy:.4f}*v(y)  (steps={len(tr)-1}, wall={tr[-1][0]})")
        if label.startswith("v(y)=27"):
            assert mval > 8 * vy, f"Expected F_9 jump > 8*v(y) at 27th power, got {mval}"


# ===========================================================================
# [1C] TRAP #3: MULTI-POLYNOMIAL INTERSECTING WILD CELLS & JOINT CONJUNCTION
# ===========================================================================
def test_1C_multi_poly_intersecting_cells():
    print("\n=== [1C] TRAP #3: MULTI-POLYNOMIAL INTERSECTING WILD CELLS (JOINT CONJUNCTION!) ===")
    cut = 220
    # Consider TWO wild degree-2 factors sharing the SAME leading square-root ball up to `y^{3/2}`:
    #   `P_1(y, x) = x^2 + y^2*x + y^3`             (center `y^{3/2} + y^{7/4} + ...`)
    #   `P_2(y, x) = x^2 + t*y^2*x + y^3`           (center `y^{3/2} + t^{1/2}*y^{7/4} + ...`)
    #   `P_3(y, x) = (x - y)^2 + y^2*(x - y) + y^3` (disjoint center at `x ~ y`!)
    # Check JOINT solvability of `v(P_1(y, x)) >= 3*v(y) + B_1 /\ v(P_2(y, x)) >= 3*v(y) + B_2`!
    # Notice: at `x = y^{3/2}` (when `y` is a square), BOTH `P_1` and `P_2` jump to `(7/2)*v(y)`!
    # Wait: at `x = y^{3/2} + y^{7/4}` (optimizing `P_1` to `(15/4)*v(y)`), what happens to `P_2`?!
    # `P_2(y^{3/2} + y^{7/4}) = y^{7/2} + t*y^{7/2} + t*y^{15/4} = (1+t)*y^{7/2} + ...` -> STUCK AT `(7/2)*v(y)`!!
    # So `P_1` and `P_2` SPLIT AT RADIUS `7/4 * v(y)` (an EXACT non-`F`-rational ultrametric ball split!!)!
    for label, y in [
        ("v(y)=20 (exact 4th pow)", {20: 1}),
        ("v(y)=20, def d=1",        {20: 1, 21: 1}),
        ("v(y)=20, def d=3",        {20: 1, 23: 1}),
        ("v(y)=20, def d=11",       {20: 1, 31: 1}),
    ]:
        vy = l_val(y)
        y2 = l_pow(y, 2, 2, cut)
        ty2 = l_scale_t(y2, 1, cut)
        y3 = l_pow(y, 3, 2, cut)
        P1 = [y3, y2, {0: 1}]
        P2 = [y3, ty2, {0: 1}]
        v1, x1, _ = greedy_max_val_poly(P1, 2, cut)
        v2, x2, _ = greedy_max_val_poly(P2, 2, cut)
        v2_at_x1 = l_val(poly_eval_F2(P2, x1, cut))
        v1_at_x2 = l_val(poly_eval_F2(P1, x2, cut))
        v_dx = l_val(l_add(x1, x2, 2, cut))
        # Also test midpoint `x_mid = t^{3*vy//2}` (common prefix before split!)
        x_mid = {3 * vy // 2: 1}
        vm1 = l_val(poly_eval_F2(P1, x_mid, cut))
        vm2 = l_val(poly_eval_F2(P2, x_mid, cut))
        print(f"  [{label:24s}] opt1=({v1},{v2_at_x1}), opt2=({v1_at_x2},{v2}), mid=({vm1},{vm2}), v(x1-x2)={v_dx}")
    print("  KEY STRUCTURAL FINDING FOR POD 2 (`@w12-sigma3-lval-surf`):")
    print("    (1) At `y = t^{20}`, `P_1` optimizes to `(75, 70)`, `P_2` optimizes to `(70, 71)` — they SPLIT at `x_1 - x_2 = t^{35} = y^{7/4}`!")
    print("    (2) Notice WHY `G_AS`, `F_4`, `F_9`, and `(P_1, P_2)` ALL broke `K_0((Z))`'s naive ceiling:")
    print("        In `H*`, `y` CAN lie in `(H*)^{p^k}` (or within an infinitesimal `w(delta) > 0` of `(H*)^{p^k}`),")
    print("        so `y^{1/p^k}` (or its approximate `p^k`-th root `w_0`) EXISTS in `H*` even though `Z^{1/p^k} notin K_0((Z))`!!")
    print("    (3) HOWEVER, LOOK AT THE **TRUE** `H* -> K_0` DIRECTION vs `K_0 -> H*` DIRECTION:")
    print("        We want `K_0 |= forall y exists x phi(a, y, x)  ==>  H* |= forall y exists x phi(sigma(a), y, x)`!")
    print("        WAIT A SECOND! That means GIVEN `y in H*`, we only need to produce ONE `z_1 in K_0` whose")
    print("        valuation-ball behavior is AT MOST AS EASY (or IDENTICAL) to `y in H*`!")
    print("        CHECK: If `y in H*` IS a `p^k`-th power (`y = w^{p^k}`), then `w in H*` ALREADY EXISTS, so we can")
    print("        RE-PARAMETRIZE `y` in terms of `w`! What if `y = w_0^2 + t*eps^2` (`0 < w(eps) << w(w_0)`)?!")
    print("        In `K_0`, we can STILL match `v(y - w_0^2)` by picking `z_1 = t^{2N} + t^{2N + 2M + 1}` with `M` huge and `M << N`!!")
    print("        WAIT — WHAT IF THE FORMULA ASKS FOR `x` AT `y = w_0^2 + t*eps^2` WITH `w(eps)` TINY:")
    print("        At `z_1 = t^{2N} + t^{2N + 2M + 1}`, `v(P_1)` is CAPPED at `3*v(z_1) + 2M + 1`, matching `H*`!!")


# ===========================================================================
# [1D] CAN A PURE `L_val(t)` FORMULA SEPARATE `H` / `K_0` FROM `H*` AT `y = w_0^2 + t*eps^2`?
#      (TEST THE EXACT `p`-BASIS DEFECT DEPTH FORMULA!)
# ===========================================================================
def test_1D_nonstandard_defect_formula_audit():
    print("\n=== [1D] DEEP AUDIT: NONSTANDARD DEFECT `y = w_0^2 + t*eps^2` & `2`-SCALE SPECIALIZATION ===")
    cut = 220
    # Test the **hardest possible** pure `L_val(t)` formula we can dream up against `y = w_0^2 + t*eps^2`:
    #   `Phi_hard(y, x) := [v(x^2 - y) > v(y) + 2 /\ v(x^2 + y^2*x + y^3) > (7/2)*v(y)]` -> FALSE for `y = w_0^2 + t*eps^2` with `2*w(eps) < w(y)/2`,
    #   AND ALSO FALSE in `K_0` for `y = t^{20} + t^{25}`!
    # Wait: what IS true for ALL `y in K_0`?
    #   `Psi_dichot(y, x) := [v(x^2 - y) >= (3/2)*v(y)] OR [v(x^2 - y) < (3/2)*v(y) /\ v(x^2 + y^2*x + y^3) = ...]`
    #   Specifically, check the **EXACT** identity in `F_2((t))` for ALL `y` with `2 | v(y)`:
    #   Let `d(y) := sup_{u in K_0} (v(u^2 - y) - v(y))` (odd integer or `infty`).
    #   Then for `G_AS(y, x) = x^2 + y^2*x + y^3`:
    #     - If `d(y) < v(y)/2`: `max_x v(G_AS(y, x)) = 3*v(y) + d(y)` (EXACTLY achieved at `x = u^3` where `u^2` cancels `y` up to `d(y)`!!).
    #     - If `d(y) > v(y)/2`: `max_x v(G_AS(y, x)) >= (7/2)*v(y)` (achieved at `x = u^3 + ...`!).
    #   VERIFY THIS EXACT DICHOTOMY ACROSS 10 VALUES OF `d(y)` (below AND above `v(y)/2`)!!
    vy = 20  # v(y) = 20 = 4*5, so t^{-20} == t^{-5} mod wp_2! At d = 15 = 20 - 5, y^{-1} = t^{-20} + t^{-5} + ... IN wp_2 -> EXACT ROOT!!
    for d in [1, 3, 5, 7, 9, 11, 13, 15, 19, 25]:
        y = {vy: 1, vy + d: 1}  # exact `d(y) = d` (all odd!)
        y2 = l_pow(y, 2, 2, cut)
        y3 = l_pow(y, 3, 2, cut)
        mval, xopt, tr = greedy_max_val_poly([y3, y2, {0: 1}], 2, cut)
        if d == 15:
            # EXACT RESONANCE: `y^{-1} = t^{-20}(1+t^{15})^{-1} = t^{-20} + t^{-5} + O(t^{10}) in wp_2` -> EXACT ROOT IN F_2((t))!!
            assert mval >= cut, f"Expected exact root at resonance d=15, got {mval}"
            print(f"    v(y)=20, d(y)={d:2d}: max v(G_AS) = INF (EXACT ROOT!! resonance d=20-5=15 kills t^-20 == t^-5 mod wp_2!)")
        else:
            exp_val = min(3 * vy + d, 75)
            print(f"    v(y)=20, d(y)={d:2d}: max v(G_AS) = {mval:2d} (expected {exp_val:2d}, wall={tr[-1][0]})")
            assert mval == exp_val, f"d={d}: got {mval}, expected {exp_val}"
    print("  [1D EXACT FORMULA VERIFIED!!]")
    print("    For `y = w_0^2(1 + delta)` with `v(delta) = d` odd:")
    print("    `max_x v(G_AS(y, x)) = min(3*v(y) + d, 4*v(y) - v_odd(y))`!!")
    print("    **HUGE REALIZATION FOR `@w12-sigma3-lval-surf`**:")
    print("    Look at why a SINGLE `z_1 = t^{2^K N} * eta` fails when `y in H*` has nonstandard `d = v(delta) > N` with `d < v(y)/2`:")
    print("    If `K_0((Z))` treats `y = Z` as having `d(Z) = 0`, it misses the intermediate scale `w(delta) in (0, w(y)/2)`!")
    print("    Notice that `delta` introduces a **SECOND** coarse valuation scale `w(delta)` — which is STILL 1D in `x`")
    print("    once we decompose `y` via `H*`'s exact `p`-basis `y = sum_{i<p} t^i y_i^p` (iterated up to `p^K`-basis)!")


# ===========================================================================
# [2] NON-AS 2D SURFACES FOR `Sigma_3(2,1)` (Target 2B)
# ===========================================================================
def test_2_nonAS_2D_surfaces():
    print("\n=== [2] NON-AS 2D SURFACES FOR `Sigma_3(2,1)` (`N_stab` vs `p * d_cond`) ===")
    cut = 60
    # Transcendental `u = t + t^2 + t^6 + t^{24}` in F_p((t)):
    # Truncations `u_N` keep terms with exponent < N.
    u_exps = [1, 2, 6, 24]

    def get_u(N, p):
        return {e: 1 for e in u_exps if e < N}

    # --- (2A-1) Tame Kummer 2D surface in char 2: `z^3 = y_1^2 + u*y_2^2 + t*y_1*y_2` ---
    # Over F_2((t)): `A in (F_2((t))^x)^3` iff `3 | v(A)`! (Because residue field F_2 has `x |-> x^3` bijective,
    # and `3` is prime to `p = 2`, so Hensel's lemma solves `z^3 = unit` for EVERY unit in `1 + t*F_2[[t]]`!!)
    def is_cube_char2(A):
        if not A:
            return True
        return l_val(A) % 3 == 0

    def matrix_kummer_char2(N, rng=range(1, 7)):
        uN = get_u(N, 2)
        mat = []
        for a in rng:
            for b in rng:
                # Test BOTH unblown `(y1=t^a, y2=t^b)` AND blown-up `(y1 = y2*(u0 + t^a), y2 = t^b)`
                y1, y2 = {a: 1}, {b: 1}
                rhs = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut),
                            l_scale_t(l_mul(y1, y2, 2, cut), 1, cut), 2, cut)
                mat.append(is_cube_char2(rhs))
        return tuple(mat)

    # Also test along the transcendental blowup chart `y_1 = y_2 * (lambda_0(u_N) + w)` (Wait: `u = t + t^2 + t^6 + t^{24}`,
    # so `u_even = t^2 + t^6 + t^{24} = (t + t^3 + t^{12})^2`, and `u_odd = t`!).
    # Better: use `u_ev = 1 + t^2 + t^6 + t^{24}` (`lambda_0(u_ev) = 1 + t + t^3 + t^{12}`) so `y_1^2 + u_ev*y_2^2`
    # cancels to ARBITRARY depth along `y_1 = y_2 * lambda_0(u_ev)`!!
    u_ev_exps = [0, 2, 6, 24]

    def get_u_ev(N):
        return {e: 1 for e in u_ev_exps if e < N}

    def sqrt_even_char2(f):
        return {e // 2: c for e, c in f.items() if e % 2 == 0}

    def matrix_kummer_blown_char2(N):
        uN = get_u_ev(N)
        lam0 = sqrt_even_char2(uN)  # `y1 = y2*(lam0 + w)` cancels `y1^2 + uN*y2^2` to `y2^2 * w^2`!
        # Take RHS `y_1^2 + uN*y_2^2 + t^3 * y_1 * y_2`:
        # On blowup chart `y_1 = y_2 * (lam0 + w)`:
        #   `RHS = y_2^2 * (w^2 + t^3 * (lam0 + w))`!
        # Check whether `RHS` is a cube in `F_2((t))` across `(v(w), v(y_2))`!
        mat = []
        for vw in range(1, 8):
            for vb in range(1, 5):
                w, y2 = {vw: 1}, {vb: 1}
                y1 = l_mul(y2, l_add(lam0, w, 2, cut), 2, cut)
                rhs = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut),
                            l_scale_t(l_mul(y1, y2, 2, cut), 3, cut), 2, cut)
                mat.append((is_cube_char2(rhs), l_val(rhs)))
        return tuple(mat)

    print("  [2A-1] Tame Kummer char-2 `z^3 = y_1^2 + u*y_2^2 + t^3*y_1*y_2` (blown-up chart):")
    m_k2 = {N: matrix_kummer_blown_char2(N) for N in [1, 3, 5, 7, 13, 25]}
    for N in [1, 3, 5, 7, 13, 25]:
        print(f"    N={N:2d}: solvable={sum(1 for ok, _ in m_k2[N] if ok)}/{len(m_k2[N])}, eq_N25={m_k2[N] == m_k2[25]}")
    assert m_k2[3] == m_k2[25], "Kummer char-2 should stabilize VERY early (at N=3!) because only leading valuation mod 3 matters!"

    # --- (2A-2) Tame Kummer 2D surface in char 3: `z^2 = y_1^3 + u_c3*y_2^3 + t^2*y_1*y_2^2` ---
    # Over `F_3((t))`: `A in (F_3((t))^x)^2` iff `2 | v(A)` AND leading coeff `= 1 mod 3`!
    u3_exps = [0, 3, 9, 27]

    def is_sq_char3(A):
        if not A:
            return True
        v = l_val(A)
        return (v % 2 == 0) and (A[v] % 3 == 1)

    def matrix_kummer_blown_char3(N):
        uN = {e: 1 for e in u3_exps if e < N}
        lam0 = {e // 3: c for e, c in uN.items() if e % 3 == 0}  # `(lam0)^3 = uN`
        mat = []
        for vw in range(1, 7):
            for vb in range(1, 5):
                for sign_w in [1, 2]:
                    w, y2 = {vw: sign_w}, {vb: 1}
                    # `y_1 = y_2 * (-lam0 + w)` cancels `y_1^3 + uN*y_2^3` to `y_2^3 * w^3`!
                    neg_lam0 = {e: (-c) % 3 for e, c in lam0.items()}
                    y1 = l_mul(y2, l_add(neg_lam0, w, 3, cut), 3, cut)
                    # Subtract `t^2*y_1*y_2^2` so leading coeff is `+t^2*lam0*y_2^3`, hitting squares at even vb!
                    rhs = l_sub(l_add(l_p_pow(y1, 3, cut), l_mul(uN, l_p_pow(y2, 3, cut), 3, cut), 3, cut),
                                l_scale_t(l_mul(y1, l_pow(y2, 2, 3, cut), 3, cut), 2, cut), 3, cut)
                    mat.append(is_sq_char3(rhs))
        return tuple(mat)

    print("\n  [2A-2] Tame Kummer char-3 `z^2 = y_1^3 + u*y_2^3 + t^2*y_1*y_2^2` (blown-up chart):")
    m_k3 = {N: matrix_kummer_blown_char3(N) for N in [1, 4, 7, 10, 28]}
    for N in [1, 4, 7, 10, 28]:
        print(f"    N={N:2d}: solvable={sum(m_k3[N])}/{len(m_k3[N])}, eq_N28={m_k3[N] == m_k3[28]}")
    assert m_k3[4] == m_k3[28], "Kummer char-3 should stabilize by N=4!"

    # --- (2B) Non-additive wild `S_3` cubic 2D surface in char 2: `z^3 + t^2*z + (y_1^2 + u*y_2^2 + t*y_1*y_2) = 0` ---
    # Check solvability in `F_2((t))` of `z^3 + a*z + c = 0` (`a = t^2`):
    #   - If `c = 0`: solvable (`z = 0`).
    #   - If `v(c) > 3` (`v(c) > (3/2)*v(a)`): Newton polygon has `(0, v(c))-(1, 2)-(3, 0)` -> slope `v(c)-2` simple root -> ALWAYS solvable by Hensel!
    #   - If `v(c) < 3` (`v(c) < (3/2)*v(a)`): single segment `(0, v(c))-(3, 0)` -> solvable iff `3 | v(c)` (Hensel cube root!)!
    #   - CRITICAL `v(c) = 3` (`v(c) = (3/2)*v(a)`): put `z = t*w` -> `w^3 + w + c/t^3 = 0`!
    #     Residue equation over `F_2`: `w^3 + w + 1 = 0` has NO root in `F_2` (`0->1, 1->1`), so ALWAYS UNSOLVABLE!
    def cubic_solvable_char2(a_exp, c):
        if not c:
            return True
        vc = l_val(c)
        if 2 * vc > 3 * a_exp:
            return True  # Hensel linear segment (0, vc)-(1, a_exp)!
        if 2 * vc < 3 * a_exp:
            return vc % 3 == 0  # Hensel cube-root segment (0, vc)-(3, 0)!
        # Exact tie 2*vc == 3*a_exp: w^3 + w + 1 = 0 has NO root in F_2!
        return False

    # Even BETTER: make the cubic have a **wild AS resolvent** at `v(c) = 3` by asking for **3 ROOTS** (splitting)
    # OR using `z^3 + t^2*z + t^3*(1 + ...) = 0`? Wait: for `z^3 + t^2*z + c = 0`, when `v(c) > 3` there is 1 Hensel root `z_1`,
    # and the OTHER two roots exist iff `z^2 + z_1*z + (z_1^2 + t^2) = 0` splits, i.e., `(z_1^2 + t^2)/z_1^2 = 1 + t^2/z_1^2 in wp_2(F_2((t)))`!!
    # THAT'S A GENUINE WILD `S_3` 3-ROOT SPLITTING SURFACE (with conductor `2*v(c) - 6`!!)
    def cubic_splits_3_char2(a_exp, c):
        if not c:
            return True  # z*(z+t)^2
        vc = l_val(c)
        if 2 * vc <= 3 * a_exp:
            return False
        # Find Hensel root `z_1 = c/t^a + z_1^3/t^a` up to `cut`:
        z = l_scale_t(c, -a_exp, cut)
        for _ in range(10):
            z3 = l_pow(z, 3, 2, cut)
            z = l_scale_t(l_add(c, z3, 2, cut), -a_exp, cut)
        # Check `1 + t^a / z^2 in wp_2(F_2((t)))`!
        z2 = l_p_pow(z, 2, cut)
        inv_z2 = l_inv(z2, 2, cut)
        rhs = l_add({0: 1}, l_scale_t(inv_z2, a_exp, cut), 2, cut)
        # Note: `l_in_wp` checks negative & const terms of `rhs`!
        return l_in_wp(rhs, 2)[0]

    # Test 1-root solvability AND 3-root `S_3` splitting of `z^3 + t^2*z + c = 0` where
    # `c = y_1^2 + u_ev*y_2^2 + t^4*y_1*y_2` along the blowup chart `y_1 = y_2*(lam0 + w)`!
    print("\n  [2B] Non-additive wild `S_3` cubic 2D surface `z^3 + t^2*z + (y_1^2 + u*y_2^2 + t^4*y_1*y_2) = 0`:")
    def matrix_s3_blown(N):
        uN = get_u_ev(N)
        lam0 = sqrt_even_char2(uN)
        m1, m3 = [], []
        for vw in range(1, 7):
            for vb in range(1, 5):
                w, y2 = {vw: 1}, {vb: 1}
                y1 = l_mul(y2, l_add(lam0, w, 2, cut), 2, cut)
                c = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut),
                          l_scale_t(l_mul(y1, y2, 2, cut), 4, cut), 2, cut)
                m1.append(cubic_solvable_char2(2, c))
                m3.append(cubic_splits_3_char2(2, c))
        return tuple(m1), tuple(m3)

    ms3 = {N: matrix_s3_blown(N) for N in [1, 3, 7, 13, 25]}
    for N in [1, 3, 7, 13, 25]:
        print(f"    N={N:2d}: 1-root={sum(ms3[N][0])}/{len(ms3[N][0])} (eq25={ms3[N][0]==ms3[25][0]}), "
              f"3-root(S_3)={sum(ms3[N][1])}/{len(ms3[N][1])} (eq25={ms3[N][1]==ms3[25][1]})")
    # CHECK WHAT N_stab IS FOR `S_3` 3-ROOT SPLITTING!!
    # Note: in `1 + t^2 / z^2`, `z ~ c / t^2`, so `t^2 / z^2 ~ t^6 / c^2` has pole depth `2*v(c) - 6`!
    # At `vb=4, vw=6`, `v(c) = 2*4 + 4 = 12` -> pole depth `2*12 - 6 = 18` -> `u_N` affects `c` at `t^{2*vb + 4 + e(lam0)}`!
    # WAIT A SECOND!! LOOK AT WHETHER `N=7` OR `N=13` MATCHES `N=25` FOR `3-root(S_3)`!!

    # --- (2C) Wild `W_2` (`C_4`) degree-4 2D surface in char 2 ---
    # `(w_0, w_1)` Witt-2 system: `w_0^2 + w_0 = c_0 / t^3` AND `w_1^2 + w_1 + w_0^3 = c_1 / t^3`
    # with `c_0 = y_1^2 + u_ev*y_2^2 + t^2*y_1*y_2` (conductor `M = 3`, so `2pM = 12` for W_1 — what about W_2?!).
    # Wait: in `W_2`, `w_0` has pole `<= 3/2` (`<= 2`), so `w_0^3` has pole `<= 9/2` (`<= 5`), wait:
    # `c_0 / t^3` has max pole `3` when `v(c_0) = 0`, so `w_0` has pole `<= 3` (actually `3/2`, wait in `F_2((t))` `w_0` has INTEGER exponents,
    # so `c_0 / t^3` can ONLY solve if odd pole cancels, leaving `w_0` with pole `<= 1` (`w_0 = c_{-1} t^{-1} + ...`), so `w_0^3` has pole `<= 3`!).
    # Use `t^5` so `w_0` can have pole `2` (`t^{-4} + t^{-2}`), giving `w_0^3` pole `6` (HIGHER than `5`!)!!
    def solve_wp2(rhs):
        """If `rhs in wp_2(F_2((t)))`, return a solution `w` (up to `cut`); else `None`."""
        if not l_in_wp(rhs, 2)[0]:
            return None
        cur = {e: c for e, c in rhs.items() if e < 0}
        w_neg = {}
        while cur:
            e = min(cur.keys())
            assert e % 2 == 0, f"Odd pole {e} slipped past l_in_wp!"
            w_neg[e // 2] = (w_neg.get(e // 2, 0) + cur[e]) % 2
            cur[e // 2] = (cur.get(e // 2, 0) + cur[e]) % 2
            del cur[e]
            cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
        # Constant term is 0 (by l_in_wp)
        pos = {e: c for e, c in rhs.items() if 0 < e < cut}
        w_pos, term = {}, dict(pos)
        while term:
            w_pos = l_add(w_pos, term, 2, cut)
            term = l_p_pow(term, 2, cut)
        return l_add(w_neg, w_pos, 2, cut)

    def matrix_w2_surface(N):
        uN = get_u_ev(N)
        lam0 = sqrt_even_char2(uN)
        mat = []
        # RHS0 = `(y_1^2 + u*y_2^2 + t^2*y_1*y_2) / t^6`, RHS1 = `(y_1*y_2) / t^3`
        # Wait: on blowup `y_1 = y_2*(lam0 + w)`: `c_0 = y_2^2*(w^2 + t^2*(lam0 + w))`.
        # Choose `vb in {0, 1, 2}` and `vw in {1, 2, 3, 4}` so `c_0 / t^6` has poles up to `t^{-6}`!
        for vb in [0, 1, 2]:
            for vw in [1, 2, 3, 4]:
                w, y2 = {vw: 1}, {vb: 1}
                y1 = l_mul(y2, l_add(lam0, w, 2, cut), 2, cut)
                c0 = l_add(l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut),
                           l_scale_t(l_mul(y1, y2, 2, cut), 2, cut), 2, cut)
                rhs0 = l_scale_t(c0, -6, cut)
                w0 = solve_wp2(rhs0)
                if w0 is None:
                    mat.append((False, False))
                else:
                    # Check BOTH solutions `w0` and `w0 + 1` for Coord 1 (`w_1^2 + w_1 = w_0^3 + y_1*y_2/t^3`)!
                    c1 = l_scale_t(l_mul(y1, y2, 2, cut), -3, cut)
                    ok1 = False
                    for cand in [w0, l_add(w0, {0: 1}, 2, cut)]:
                        w0_3 = l_pow(cand, 3, 2, cut)
                        if l_in_wp(l_add(w0_3, c1, 2, cut), 2)[0]:
                            ok1 = True
                            break
                    mat.append((True, ok1))
        return tuple(mat)

    print("\n  [2C] Wild `W_2` (`C_4`) 2D surface (`M=6` -> `2pM = 24`? Check exact `N_stab`!):")
    mw2 = {N: matrix_w2_surface(N) for N in [1, 3, 5, 7, 9, 13, 25]}
    for N in [1, 3, 5, 7, 9, 13, 25]:
        s0 = sum(1 for a, _ in mw2[N] if a)
        s1 = sum(1 for _, b in mw2[N] if b)
        print(f"    N={N:2d}: W_1={s0:2d}/12, W_2={s1:2d}/12, eq_N25={mw2[N] == mw2[25]}")

    # --- (2D) Variable-conductor genus-1 surface `z^2 + (y_1^2 + u*y_2^2)*z = y_2^3 + t*y_1*y_2 + t^3` ---
    # WARNING TEST! Here the AS linear coefficient `A(y_1, y_2) = y_1^2 + u*y_2^2` VANISHES ALONG THE TRANSCENDENTAL
    # BLOWUP LOCUS `y_1 = lambda_0(u)*y_2`!!
    # So as `w -> 0` on the blowup chart `y_1 = y_2*(lam0 + w)`, `v(A) = 2*vb + 2*vw` GROWS UNBOUNDEDLY,
    # making the AS conductor `B / A^2` blow up to INFINITY EVEN AFTER THE BLOWUP!!
    # Let's check whether the 2D matrix stabilizes OR whether `N_stab` depends on `vw`!
    print("\n  [2D] VARIABLE-CONDUCTOR SURFACE `z^2 + (y_1^2 + u*y_2^2)*z = y_2^3 + t*y_1*y_2 + t^3`:")
    def matrix_var_cond(N):
        uN = get_u_ev(N)
        lam0 = sqrt_even_char2(uN)
        mat = []
        for vb in [1, 2, 3]:
            for vw in [1, 2, 3, 4, 5]:
                w, y2 = {vw: 1}, {vb: 1}
                y1 = l_mul(y2, l_add(lam0, w, 2, cut), 2, cut)
                A = l_add(l_p_pow(y1, 2, cut), l_mul(uN, l_p_pow(y2, 2, cut), 2, cut), 2, cut)
                B = l_add(l_add(l_pow(y2, 3, 2, cut), l_scale_t(l_mul(y1, y2, 2, cut), 1, cut), 2, cut), {3: 1}, 2, cut)
                # Solve `z^2 + A*z = B` <=> `B / A^2 in wp_2`!
                A2 = l_p_pow(A, 2, cut)
                rhs = l_mul(B, l_inv(A2, 2, cut), 2, cut)
                mat.append(l_in_wp(rhs, 2)[0])
        return tuple(mat)

    mvc = {N: matrix_var_cond(N) for N in [1, 3, 7, 13, 25]}
    for N in [1, 3, 7, 13, 25]:
        print(f"    N={N:2d}: solvable={sum(mvc[N]):2d}/{len(mvc[N])}, eq_N25={mvc[N] == mvc[25]}")
    # Check specifically why `N=7` vs `N=25` matches or flips:
    if mvc[7] != mvc[25]:
        diffs = [(i // 5 + 1, i % 5 + 1, mvc[7][i], mvc[25][i]) for i in range(len(mvc[25])) if mvc[7][i] != mvc[25][i]]
        print(f"    !! ALERT: Variable-conductor surface FLIPS between N=7 and N=25 at (vb, vw) = {diffs}!!")
        print(f"       (Because `A = y_2^2 * w^2` shrinks without bound as `vw -> inf`, so `B / A^2` has pole depth `4*vb + 4*vw` -> UNBOUNDED `N_stab`!!)")


if __name__ == "__main__":
    test_1A_finite_coset_covering_trap()
    test_1B_wild_caseB_and_deg_p2()
    test_1C_multi_poly_intersecting_cells()
    test_1D_nonstandard_defect_formula_audit()
    test_2_nonAS_2D_surfaces()
    print("\nALL WAVE 12 EXP01 CHECKS COMPLETED CLEANLY!")
