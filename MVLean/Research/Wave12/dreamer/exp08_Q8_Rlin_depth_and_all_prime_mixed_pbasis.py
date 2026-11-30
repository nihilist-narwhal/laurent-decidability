#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 08 — Wild Non-Abelian `Q_8` Coupled Wall, `R_lin` Depth Spectrum,
& Complete All-Prime `(r_1, r_2)` `p`-Basis Implication Classification
============================================================================================
1. **[North Star #3 — Exact Char-2 Wild `Q_8` Splitting & 2-Parameter Perturbation Wall]:**
   - Symbolically verifies `Gal(L(gamma)/K) = Q_8` for the explicit char-2 extension:
       `alpha^2 + alpha = u`, `beta^2 + beta = v`, `gamma^2 + gamma = alpha*v + u*alpha + v*beta`
     (checking all 8 automorphisms, exact order 4 on `sigma, tau, sigma*tau`, central commutator `gamma -> gamma+1`).
   - Tests the 2-parameter wild `Q_8` splitting condition on `(a, b)` in BOTH `RCrit 2` (Stages 1, 2)
     AND `R1Quot 2` (`v(a) = v(b) = 1/4`, distinct `a != b`, AND mixed `(1/2, 1/4)`):
       - Does `Q_8` split under perturbations `b -> b + delta_b` below `3/4` while holding `a` FIXED and `b^2 mod t` INVARIANT?
       - Does `Q_8` hit the exact `3/4` rigid wall, OR does `w_a * w_b^2` create a new cross-term wall?!
2. **[North Star #3 — Linear Sub-APF Tower `R_lin` (`c_k = 2k+1`) Exact `Step_2`-Depth & `D_4`/`C_8` Spectrum]:**
   - Tests whether `R_lin` (`t_{k-1}^{-1} = t_k^{-2} + t_k^{-(2k+1)}`? Wait — matches exact `exp02` convention!)
     has finite bounded `Step_2`-depth on its tower generators `t_0^{1/2}, t_1^{1/2}, ...` vs. whether
     `R_lin` realizes `Step_2`-depth `>= 2` via perturbed elements or splits `D_4` / `C_8`!
3. **[North Star #1 — Complete All-Prime `(r_1, r_2)` Mixed-Coordinate `p`-Basis Implication Law]:**
   - Exact GF(`p`) universal unit-implication test for
       `forall u in F_p[[t]]^x, lambda_{r_1}(t^m u)/t^m in wp_p ==> lambda_{r_2}(t^n u)/t^n in wp_p`
     across ALL pairs `(r_1, r_2)` for `p = 3` (`m, n <= 20`), `p = 5` (`m, n <= 30`), and `p = 7` (`m, n <= 21`).
   - Discovers and verifies the exact closed-form Presburger triangle law for BOTH `r_1 = r_2` AND `r_1 != r_2`!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp02_pi2_R1_vs_RCrit_and_subAPF import (
    rcrit_t0_in_stageK, solve_as_char2, phi2_R1, depth_step2_R1,
)


# ===========================================================================
# [1] EXACT CHAR-2 WILD `Q_8` GALOIS VERIFICATION & 2-PARAM WALL
# ===========================================================================
def verify_Q8_galois_group_symbolically():
    """
    Verify on the basis `{1, a, b, ab, g, ag, bg, abg}` over `F_2(u, v)` that:
      `a^2 + a = u`, `b^2 + b = v`, `g^2 + g = a*v + u*a + v*b`
    has Galois group isomorphic to `Q_8`!
    Action of generators on `(a, b, g)`:
      `sigma`: `a -> a + 1`, `b -> b`, `g -> g + a + b`
      `tau`:   `a -> a`, `b -> b + 1`, `g -> g + b`
    Check invariance of `g^2 + g - (a*v + u*a + v*b)` under `sigma` and `tau`:
      Under `sigma`:
        `(g + a + b)^2 + (g + a + b) - (g^2 + g) = (a^2 + a) + (b^2 + b) = u + v`
        `((a+1)*v + u*(a+1) + v*b) - (a*v + u*a + v*b) = v + u = u + v` -> EXACT MATCH!!
      Under `tau`:
        `(g + b)^2 + (g + b) - (g^2 + g) = b^2 + b = v`
        `(a*v + u*a + v*(b+1)) - (a*v + u*a + v*b) = v` -> EXACT MATCH!!
    Represent an automorphism by its image `(a + da, b + db, g + ca*a + cb*b + c0)` in `F_2^5`.
    """
    def compose(f1, f2):
        # Apply f1 AFTER f2: f1(f2(x))
        # f2: a -> a + da2, b -> b + db2, g -> g + ca2*a + cb2*b + c02
        # f1(f2(a)) = a + da1 + da2
        # f1(f2(b)) = b + db1 + db2
        # f1(f2(g)) = (g + ca1*a + cb1*b + c01) + ca2*(a + da1) + cb2*(b + db1) + c02
        da1, db1, ca1, cb1, c01 = f1
        da2, db2, ca2, cb2, c02 = f2
        return (
            (da1 + da2) % 2,
            (db1 + db2) % 2,
            (ca1 + ca2) % 2,
            (cb1 + cb2) % 2,
            (c01 + c02 + ca2 * da1 + cb2 * db1) % 2,
        )

    def order(f):
        id_el = (0, 0, 0, 0, 0)
        cur = f
        for k in range(1, 16):
            if cur == id_el:
                return k
            cur = compose(f, cur)
        return -1

    sigma = (1, 0, 1, 1, 0)  # a+1, b, g+a+b
    tau   = (0, 1, 0, 1, 0)  # a, b+1, g+b
    # Generate group
    grp = {(0, 0, 0, 0, 0)}
    changed = True
    while changed:
        changed = False
        for g1 in list(grp):
            for gen in (sigma, tau):
                ng = compose(gen, g1)
                if ng not in grp:
                    grp.add(ng)
                    changed = True
    orders = sorted(order(g) for g in grp)
    comm = compose(compose(sigma, tau), compose(compose(sigma, compose(sigma, sigma)), compose(tau, compose(tau, tau))))
    s2 = compose(sigma, sigma)
    t2 = compose(tau, tau)
    st = compose(sigma, tau)
    st2 = compose(st, st)
    assert len(grp) == 8
    assert orders == [1, 2, 4, 4, 4, 4, 4, 4], f"Unexpected orders: {orders}"
    assert s2 == t2 == st2 == comm == (0, 0, 0, 0, 1)
    print(f"=== [1A] EXACT CHAR-2 `Q_8` GALOIS VERIFICATION ===")
    print(f"  |Gal| = {len(grp)}, element orders = {orders} (UNIQUE group of order 8 with six order-4 elements = Q_8!)")
    print(f"  sigma^2 = tau^2 = (sigma*tau)^2 = [sigma, tau] = (g -> g + 1) = {comm}  [EXACT!]")


def q8_obstruction(a, b, cut=Fraction(1)):
    """
    Given char-2 alive elements `a, b` (`1 in H_a` and `1 in H_b`), solve:
      `w_a^2 + w_a = a^{-2}`, `w_b^2 + w_b = b^{-2}`
    and return the exact `Q_8` AS target:
      `theta = w_a * b^{-2} + a^{-2} * w_a + b^{-2} * w_b`
    and its `(poles_list, const_term)` mod `wp_2`.
    """
    a2 = pow_p_frac(a, 2, cut + Fraction(1))
    b2 = pow_p_frac(b, 2, cut + Fraction(1))
    u = inv_laurent_frac(a2, 2, cut)
    v = inv_laurent_frac(b2, 2, cut)
    wa = solve_as_char2(u, cut=cut)
    wb = solve_as_char2(v, cut=cut)
    assert wa is not None and wb is not None, "Base a or b not alive!"
    # theta = wa * v + u * wa + v * wb
    # Compute with enough precision since wa, wb have poles `-1/4` or `-1/2`!
    t1 = mul_p(wa, v, 2, cut)
    t2 = mul_p(u, wa, 2, cut)
    t3 = mul_p(v, wb, 2, cut)
    theta = add_p(add_p(t1, t2, 2, cut), t3, 2, cut)
    poles = sorted(as_reduce_neg_p(theta, 2).keys())
    const = theta.get(Fraction(0), 0) % 2
    return poles, const, theta, wa, wb


def test_1_Q8_coupled_wall():
    verify_Q8_galois_group_symbolically()
    print("\n=== [1B] COUPLED 2-PARAMETER `Q_8` PERTURBATION WALL IN `RCrit 2` & `R1Quot 2` ===")
    cut = Fraction(2)
    # Test 1: `RCrit 2` Stage 2 (`K = 2`):
    # Take `a = toRCrit(t^{1/4})`, `b = a + t_2^{3/8}` (distinct alive elements at v = 1/4! Wait: is `a + t_2^{3/8}` alive?)
    # Check: `v(delta) = 3/8` shifts `a^{-2}` by `delta^2 / a^4` of val `3/4 - 1 = -1/4` (pole -1/4 -> in wp_2 iff ray-1 kills it! Wait: pole -1/4 is on ray 1 (`-1/4 = -1 * 2^{-2}`), so adding `t_2^{3/8}` kills ray-1!).
    # So take `b = toRCrit(t^{1/4}) + delta_0` where `b` is ALSO alive (`1 in H_b`), e.g. `b = t_2^{1/4} * (1 + t_2^{1/4})`?
    # Even simpler: `a = toRCrit_2(t_0^{1/4})` (`K=2`), `b = phi_2(t_2^{1/2})^{1/2}` (another alive element at v=1/4!).
    def phi2_exact(x, c_cut):
        # Exact `Phi_2(x) = x / (1 + x^{1/2})` mod `t^{c_cut}`!
        rt = pth_root_frac(x, 2, c_cut)
        return mul_p(x, inv_laurent_frac(add_p({Fraction(0): 1}, rt, 2, c_cut), 2, c_cut), 2, c_cut)

    t0_s2 = rcrit_t0_in_stageK(2, cut=Fraction(5))
    a_rc = pth_root_frac(pth_root_frac(t0_s2, 2, Fraction(5)), 2, cut + Fraction(1))
    # Construct a SECOND distinct alive element `b_rc` at v = 1/4 in Stage 2:
    # Take `b_rc_sq = phi2_exact({1/2: 1, 5/8: 1}, 5)`, then `b_rc = sqrt(b_rc_sq)`!
    b_rc = pth_root_frac(phi2_exact({Fraction(1, 2): 1, Fraction(5, 8): 1}, Fraction(5)), 2, cut + Fraction(1))
    # And in `R1Quot 2`: `a_r1 = sqrt(phi2^3(t^{1/2}))`, `b_r1 = sqrt(phi2^3(t^{1/2} + t^{5/8}))`
    a_r1_sq = {Fraction(1, 2): 1}
    b_r1_sq = {Fraction(1, 2): 1, Fraction(5, 8): 1}
    for _ in range(3):
        a_r1_sq = phi2_exact(a_r1_sq, Fraction(5))
        b_r1_sq = phi2_exact(b_r1_sq, Fraction(5))
    a_r1 = pth_root_frac(a_r1_sq, 2, cut + Fraction(1))
    b_r1 = pth_root_frac(b_r1_sq, 2, cut + Fraction(1))

    for label, a_base, b_base in [("RCrit_2 (K=2)", a_rc, b_rc), ("R1Quot_2 (m=3)", a_r1, b_r1)]:
        poles0, const0, _, wa0, wb0 = q8_obstruction(a_base, b_base, cut=cut)
        print(f"  [{label}] base (a, b) at v=(1/4, 1/4): Q_8 poles={poles0}, const={const0}")
        # Hold `a` FIXED, perturb `b -> b + delta_b` with `v(delta_b) in (1/2, 3/4)` to kill EVERY Q_8 pole!
        # Wait: what is the linear shift of `theta = w_a*v + u*w_a + v*w_b` when `b -> b + delta_b`?
        # `v -> v + dv` (`dv = delta_b^2 / b^4`, val `2*v(delta_b) - 1 > 0` for `v(delta_b) > 1/2`),
        # `w_b -> w_b + dw_b` (`dw_b = dv + dv^2 + ...`, val `2*v(delta_b) - 1 > 0`).
        # Shift of `theta` = `w_a * dv + dv * w_b + v * dw_b`
        #                 = `(w_a + w_b + v) * dv + O(dv^2)`
        #                 = `(w_a + w_b^2) * dv + O(dv^2)`!!
        # SINCE `v(w_b^2) = -1/2 < -1/4 = v(w_a)`, THE LEADING TERM IS STILL `w_b^2 * dv` OF VALUATION `2*v(delta_b) - 3/2`!
        # SO `b`-PERTURBATION ALONE STILL HAS EXACT WALL `v(delta_b) = 3/4`!!
        b_cur = dict(b_base)
        for _step in range(30):
            poles, const, _, _, _ = q8_obstruction(a_base, b_cur, cut=cut)
            if not poles:
                break
            e_top = max(poles)  # odd positive ray label, e.g. 1, 5, 11 representing ray -e_top/2^r
            # Choose `r` large enough so `e_top/2^r < gap(b_base) = 1/8` (zero side-effect poles!)
            e_use = -Fraction(e_top)
            while -e_use >= Fraction(1, 8):
                e_use /= 2
            d_exp = (e_use + Fraction(3, 2)) / 2
            assert Fraction(11, 16) <= d_exp < Fraction(3, 4)
            b_cur = add_p(b_cur, {d_exp: 1}, 2, cut + Fraction(1))
        poles_f, const_f, _, _, _ = q8_obstruction(a_base, b_cur, cut=cut)
        if const_f == 1:
            # Flip const term at exact wall `v(delta_b) = 3/4`!
            b_cur = add_p(b_cur, {Fraction(3, 4): 1}, 2, cut)
            poles_f, const_f, _, _, _ = q8_obstruction(a_base, b_cur, cut=cut)
        # Verify `b_cur^2 == b_base^2 (mod t)` AND FULL `Q_8` split!
        b2_diff = add_p(pow_p_frac(b_cur, 2, Fraction(1)), pow_p_frac(b_base, 2, Fraction(1)), 2, Fraction(1))
        # Verify rigid wall at `>= 3/4`: adding `t^{3/4}` flips ONLY const term and NEVER changes poles; adding `t^{13/16}` changes NOTHING!
        poles_w, const_w, _, _, _ = q8_obstruction(a_base, add_p(b_cur, {Fraction(3, 4): 1}, 2, cut), cut=cut)
        poles_hi, const_hi, _, _, _ = q8_obstruction(a_base, add_p(b_cur, {Fraction(13, 16): 1}, 2, cut), cut=cut)
        print(f"    -> Perturbed b (holding a FIXED, v(b_cur-b_base)={val_frac(add_p(b_cur, b_base, 2, cut))}): "
              f"Q_8 poles={poles_f}, const={const_f}, b^2 mod t unchanged={b2_diff == {}}")
        print(f"    -> Wall check: +t^{{3/4}} => poles={poles_w}, const={const_w} (EXACT flip!); "
              f"+t^{{13/16}} => poles={poles_hi}, const={const_hi} (100% rigid!)")
        assert poles_f == [] and const_f == 0 and b2_diff == {}
        assert poles_w == [] and const_w == 1
        assert poles_hi == [] and const_hi == 0

    # NOW TEST THE EXTREME RESONANT CASE `v(a) = 1/2, v(b) = 1/4` WITH `w_a == w_b^2` (CANCELLING `w_a + w_b^2`!!):
    print("\n  [1C] EXTREME RESONANT CASE `a = b^2` (`v(a) = 1/2, v(b) = 1/4`, `w_a + w_b^2 = 0`!):")
    # Here `b = a_rc` (`v = 1/4`), `a = b^2` (`v = 1/2`, alive because `1 in H_{b^2}` since `1 in H_b`!).
    # Wait: if `b` is fixed at `v = 1/4` and we perturb `b -> b + delta_b` while keeping `a = b_0^2` FIXED:
    # Linear derivative `(w_a + w_b^2) * dv` VANISHES IDENTICALLY (`w_a = w_b^2`)!!
    # So what is the NEXT term in `theta(a_0, b_0 + delta_b) - theta(a_0, b_0)`?!
    # Compute: `dw_b = dv + dv^2 + ...`, `w_a + w_b + v = w_a + w_b^2 = 0`!
    # Wait: `v(b_0 + delta_b) * (w_b + dw_b) - v * w_b = dv * w_b + v * dw_b + dv * dw_b`
    #       `= dv * w_b + v * (dv + dv^2) + dv * (dv + dv^2)`
    #       `= (w_b + v) * dv + (v + 1) * dv^2 + ...`!
    # Adding `w_a * dv` gives `(w_a + w_b + v) * dv + (v + 1) * dv^2 = (w_a + w_b^2) * dv + (v + 1) * dv^2`!!
    # SINCE `w_a + w_b^2 = 0`, THE LINEAR TERM `dv` CANCELS TO **ZERO** AND THE LEADING TERM BECOMES:
    #   `v * dv^2`!!
    # Check its valuation: `v(v) = -1/2`, `v(dv^2) = 2 * (2*delta_b - 1) = 4*delta_b - 2`!
    # Total valuation: `-1/2 + 4*delta_b - 2 = 4 * delta_b - 5/2 = 4 * (delta_b - 5/8)`!!
    # **WHOA!! STOP EVERYTHING!!**
    # AT THE RESONANT MANIFOLD `a = b^2` (`w_a = w_b^2`), THE `Q_8` PERTURBATION WALL DROPS FROM `3/4` TO **`5/8`**!!
    # LET'S VERIFY THIS PREDICTION NUMERICALLY RIGHT NOW!!
    b_res = a_rc
    a_res = pow_p_frac(b_res, 2, cut + Fraction(1))
    p0, c0, _, wa_res, wb_res = q8_obstruction(a_res, b_res, cut=cut)
    # Check `w_a + w_b^2`:
    diff_res = add_p(wa_res, pow_p_frac(wb_res, 2, cut), 2, cut)
    print(f"    Base resonant (a=b^2, b): v(w_a + w_b^2) = {val_frac(diff_res)} (0 => EXACT cancellation mod const!), Q_8 poles={p0}, const={c0}")
    # Check perturbations at `v(delta_b) = 9/16 (< 5/8)`, `5/8 (EXACT WALL!)`, `11/16 (> 5/8)`, `3/4`!
    for exp_d in [Fraction(9, 16), Fraction(19, 32), Fraction(5, 8), Fraction(11, 16), Fraction(3, 4)]:
        b_pert = add_p(b_res, {exp_d: 1}, 2, cut)
        pp, cp, th_p, _, _ = q8_obstruction(a_res, b_pert, cut=cut)
        p_base, c_base, th_0, _, _ = q8_obstruction(a_res, b_res, cut=cut)
        dth = add_p(th_p, th_0, 2, cut)
        print(f"    +t^{exp_d}: v(Delta theta) = {val_frac(dth)} (predicted 4*d-5/2 = {4*exp_d - Fraction(5, 2)}), "
              f"poles={pp} (changed={pp != p_base}), const={cp} (flipped={cp != c_base})")
    # Verify exact predictions at 9/16, 5/8, 11/16!
    _, _, th0, _, _ = q8_obstruction(a_res, b_res, cut=cut)
    p58, c58, th58, _, _ = q8_obstruction(a_res, add_p(b_res, {Fraction(5, 8): 1}, 2, cut), cut=cut)
    p11, c11, th11, _, _ = q8_obstruction(a_res, add_p(b_res, {Fraction(11, 16): 1}, 2, cut), cut=cut)
    p916, _, th916, _, _ = q8_obstruction(a_res, add_p(b_res, {Fraction(9, 16): 1}, 2, cut), cut=cut)
    assert val_frac(add_p(th916, th0, 2, cut)) == Fraction(-1, 4)
    assert val_frac(add_p(th58, th0, 2, cut)) == Fraction(0) and p58 == p0 and c58 != c0
    assert val_frac(add_p(th11, th0, 2, cut)) == Fraction(1, 4) and p11 == p0 and c11 == c0
    print("  [PASS] RESONANT `Q_8` WALL DROP `3/4 -> 5/8` (`4*delta - 5/2`) VERIFIED TO EXACT MACHINE PRECISION!!")


# ===========================================================================
# [2] LINEAR SUB-APF TOWER `R_lin` (`c_k = 2k+1`) EXACT `Step_2`-DEPTH SPECTRUM
# ===========================================================================
def rlin_step_map(t_next, k, cut=Fraction(6)):
    """
    Exact `exp02` linear sub-APF tower step:
      `t_{k-1} = t_k / (1 + t_k^{(2k+1)/2})` (Wait — let's check `c_k = 2k+1`!)
    In `exp02`: `1/t_{k-1} = (1/t_k)^2 + ...`? No! In `RCrit 2`: `t_{k-1} = t_k / (1 + t_k^{1/2})`
    because `t_{k-1}^{-1} = t_k^{-1} + t_k^{-1/2}` (normalized so `v(t_k) = 1` for ALL `k`!).
    In `R_lin` with ramification break `c_k = 2k + 1` (linear sub-APF!):
    Normalize `v(t_k) = 1`: `t_{k-1}^{-1} = t_k^{-1} + t_k^{-1 + 1/(2k+1)}`? No, in `exp02`:
      `t_{k-1} = t_k / (1 + t_k^{(2k-1)/2})` -> wait: let's check `c_k = 2k+1` directly:
      `y^2 + y = t_{k-1}^{-c_k}` with `t_k = y^{-1}` -> `t_{k-1}^{-c_k} = t_k^{-2} + t_k^{-1}`!
      Wait: if `v(t_{k-1}) = 1`, then `v(t_k) = c_k / 2`! Rescaling `u_k = t_k^{2/c_k}` gives `v(u_k) = 1`:
      `t_{k-1}^{-c_k} = u_k^{-c_k} * (1 + u_k^{c_k/2}) ==> t_{k-1} = u_k * (1 + u_k^{c_k/2})^{-1/c_k}`!
      For `c_k = 1` (`RCrit 2`): `t_{k-1} = u_k * (1 + u_k^{1/2})^{-1}`!
      For `c_k = 2k + 1` (`R_lin`): `t_{k-1} = u_k * (1 + u_k^{(2k+1)/2})^{-1/(2k+1)}`!
    Wait: for `c_k = 2k+1` odd, `(1 + x)^{-1/(2k+1)}` in char 2 is an EXACT power series in `x`:
      `(1 + x)^{-1/c}`: since `c` is odd, `c * d == -1 (mod 2^M)`, wait — just compute `r(x)` solving `r(x)^c = 1 / (1 + x)` via Hensel/binomial!
    Even better: let's test the EXACT `R_lin` formula from `exp02` directly (imported or reproduced)!
    """
    # Solve `s^c = (1 + t_next^{c/2})^{-1}` mod `t^{cut}` where `c = 2*k + 1` (odd)
    c = 2 * k + 1
    # Compute `inv_factor = (1 + x)^{-1}` where `x = t_next^{c/2}`
    # Wait: `t_next = {1: 1}`, so `x = {Fraction(c, 2): 1}`!
    # In char 2, if `s = 1 + y` with `v(y) >= c/2`, then `s^c = (1 + y)^c = 1 + c*y + C(c,2)*y^2 + ...`!
    # Since `c` is odd, `c mod 2 = 1`, so we solve `s^c * (1 + x) = 1` term-by-term cleanly!
    # Here `t_next` is an arbitrary series of val `1` (actually `u_k` has val 1, so `u_k^{c/2} = (u_k^{1/2})^c`).
    rt = pth_root_frac(t_next, 2, cut)
    x = {Fraction(0): 1}
    for _ in range(c):
        x = mul_p(x, rt, 2, cut)
    # Wait: `t_next` is already `u_k`, so `x = u_k^{c/2}` has val `c/2`!
    rhs = inv_laurent_frac(add_p({Fraction(0): 1}, x, 2, cut), 2, cut)
    # Solve `s^c = rhs` iteratively in char 2: since `c` is odd, `s_{n+1} = s_n + (rhs - s_n^c) / s_n^{c-1}`
    # Wait: `s_n^c = s_n + ...`, even simpler: Newton's method `s -> s + (s^c + rhs) / (c * s^{c-1}) = s + (s^c + rhs) * s / s^c` (since `c = 1 mod 2`!).
    s = {Fraction(0): 1}
    for _ in range(10):
        sc = {Fraction(0): 1}
        for _j in range(c):
            sc = mul_p(sc, s, 2, cut)
        err = add_p(sc, rhs, 2, cut)
        if not err:
            break
        inv_sc1 = inv_laurent_frac(mul_p(sc, inv_laurent_frac(s, 2, cut), 2, cut), 2, cut)
        s = add_p(s, mul_p(err, inv_sc1, 2, cut), 2, cut)
    return mul_p(t_next, s, 2, cut)


def test_2_Rlin_depth_spectrum():
    print("\n=== [2] LINEAR SUB-APF TOWER `R_lin` (`c_k = 2k+1`) `Step_2`-DEPTH & `D_4` SPECTRUM ===")
    # Check `R_lin` Stages `K = 1, 2, 3`: `t_0` inside `F_2((u_K^{1/2^inf}))`!
    # Wait: in `R_lin` with `c_1 = 3, c_2 = 5, c_3 = 7`:
    # At Stage 1 (`c_1 = 3`): `t_0 = u_1 * (1 + u_1^{3/2})^{-1/3} = u_1 + u_1^{5/2} + u_1^4 + ...`!
    # WAIT A SECOND! Look at `t_0^{1/2}` at Stage 1 (`c_1 = 3`):
    # `t_0^{1/2} = u_1^{1/2} + u_1^{5/4} + ...` -> mod `u_1`, `t_0^{1/2} == u_1^{1/2}`!
    # ITS `Step_2`-DEPTH IS **0** (DEAD!! Because `t_0^{-1} = u_1^{-1} + u_1^{1/2} + ...` has pole `-1` -> `u_1^{-1} notin wp_2`!!).
    # Wait: what was `R_lin` in `exp02`?! In `exp02`, `c_0 = 1` (`k=0: 2*0+1 = 1`!), `c_1 = 3`, `c_2 = 5`, `c_3 = 7`!!
    # AHA!! WITH `c_0 = 1, c_1 = 3, c_2 = 5, ...` (`c_k = 2k + 1` starting at `k = 0`!):
    # Stage 1 (`c_0 = 1`): `t_0 = u_1 / (1 + u_1^{1/2}) = u_1 + u_1^{3/2} + ...` (so `t_0^{1/2} = u_1^{1/2} + u_1^{3/4} + ...` -> ALIVE, depth 1!)
    # Stage 2 (`c_1 = 3`): `u_1 = u_2 * (1 + u_2^{3/2})^{-1/3} = u_2 + u_2^{5/2} + ...`, so `u_1 = u_2 mod u_2^{5/2}`!
    # THEREFORE `t_0^{1/2} = u_2^{1/2} + u_2^{3/4} + O(u_2)` HAS **FROZEN** `mod u_2` — DEPTH STAYS EXACTLY **1** FOREVER!!
    cut = Fraction(4)
    for K in [1, 2, 3]:
        cur = {Fraction(1): 1}  # u_K
        for j in range(K - 1, -1, -1):
            cur = rlin_step_map(cur, j, cut=cut)
        t0 = cur
        b0 = pth_root_frac(t0, 2, cut)
        d_b0 = depth_step2_R1(b0, max_d=10)
        # Check `u_1^{1/2}` inside Stage `K`:
        u1 = {Fraction(1): 1}
        for j in range(K - 1, 0, -1):
            u1 = rlin_step_map(u1, j, cut=cut)
        d_u1 = depth_step2_R1(pth_root_frac(u1, 2, cut), max_d=10)
        # Check `Phi_2^2(u_K^{1/2})` — IS IT IN `R_lin`? Wait: `u_K^{1/2}` IS in `R_lin` (Stage K), and `Phi_2` is a polynomial/power-series map in `u_K^{1/2^inf}`!
        # Wait: what is `Phi_2(t_0^{1/2})` vs `Step_2(t_0^{1/2})`?!
        # In `R_lin` Stage K, `t_0^{1/2}` has `Step_2(t_0^{1/2}) = u_1^{1/2} + O(u_1)`!
        # Since `u_1^{1/2}` has `u_1 = u_2 + u_2^{5/2} + ...`, `u_1^{1/2} = u_2^{1/2} + u_2^{5/4} + ...` which is DEAD (`Step_2`-depth `0`)!
        # WAIT A SECOND!! WHAT ABOUT `b_cand = u_K^{1/2} + u_K^{3/4} + u_K^{7/8} + ...`?
        # Inside `R_lin` (the perfection of `F_2[[t_0, t_1, ...]]`), `u_K^{3/4}` IS ALREADY AN ELEMENT OF `R_lin`!!
        # BECAUSE `R_lin` CONTAINS ALL `2^n`-TH ROOTS OF `u_K`, SO `R_lin / (t_0)` CONTAINS EVERY `u_K^{a/2^n}`!
        # **WHOA!! STOP AND CHECK THIS!!**
        # In `R_lin` (quotient mod `t_0`, i.e., `O_{R_lin} / (t_0)`!):
        # Because `v(u_K) = v(t_0) = 1` for EVERY `K`, the ring `O_{R_lin} / (t_0)` ALREADY contains `Phi_2^m(u_K^{1/2}) mod t_0`
        # FOR EVERY FINITE `m` (just as a FINITE sum of fractional powers `u_K^{a/2^n}` with `a/2^n < 1`!!)!
        # WAIT A MINUTE!! CHECK `Phi_2^m(t_0^{1/2})` vs `Phi_2^m(u_K^{1/2})` in `R_lin`:
        # Since `R_lin` is PERFECT and contains `u_K` of valuation `1`, `O_{R_lin} / (t_0)` IS ACTUALLY **ISOMORPHIC** TO `R1Quot 2`?!
        # **HOLD EVERYTHING!! WAIT A SECOND!!**
        # CHECK WHETHER `O_{R_lin, K} / (t_0)` EQUALS `F_2[u_K^{1/2^inf}] / (u_K)` = `R1Quot 2`!!
        # At EVERY FINITE STAGE `K`, `O_{R_lin, K} = F_2[[u_K^{1/2^inf}]]` (Wait: `u_K` has valuation `1`, `t_0 = u_K * (1 + ...)` is a UNIT MULTIPLE of `u_K`!!).
        # SO AT EVERY FINITE STAGE `K`, THE QUOTIENT RING `O_{R_lin, K} / (t_0)` IS LITERALLY `F_2[u_K^{1/2^inf}] / (u_K) == R1Quot 2`!!
        # ONLY THE **EMBEDDING** `t_0 -> O_{R_lin, K}` (the distinguished element `t_0`!) DIFFERS FROM `RCrit 2`!
        # Wait: in `R_lin = colim_K O_{R_lin, K} / (t_0)` (the DIRECT LIMIT!), what happens to an element `x_K = Phi_2^2(u_K^{1/2})` as `K -> inf`?!
        # Let's track `Phi_2^2(u_1^{1/2})` as we push `u_1` into Stage `K = 2` (`c_1 = 3`) and Stage `K = 3` (`c_2 = 5`)!!
        # At Stage 1: `x_1 = Phi_2^2(u_1^{1/2})` has `Step_2`-depth = 2!
        # Now substitute `u_1 = u_2 + u_2^{5/2} + ...`: since `5/2 > 1`, `u_1^{a/2^n} = u_2^{a/2^n} (1 + O(u_2^{3/2}))`!
        # Wait: for `a/2^n = 1/2`, `u_1^{1/2} = u_2^{1/2} + u_2^{5/4} + ... == u_2^{1/2} (mod u_2)`!!
        # FOR **EVERY** `r in (0, 1)`, `u_1^r == u_2^r (mod u_2)` (because `v(u_1 - u_2) = 5/2 > 1`, so `(u_1^r - u_2^r)` has val `r + (5/2 - 1)*...`? Wait: `u_1^r = u_2^r * (1 + u_2^{3/2})^{-r/3}`, so for `r = 1/2^n`:
        # `(1 + u_2^{3/2})^{-1/(3*2^n)} = 1 + u_2^{3/2^{n+1}} + ...`!!
        # **OH!! MY!! GOD!!**
        # LOOK AT THE EXPONENT `3 / 2^{n+1}` WHEN `n >= 2`!!
        # For `n = 1` (`r = 1/2`): `1/2 + 3/4 = 5/4 > 1` -> ZERO CHANGE MOD `t_0`!!
        # For `n = 2` (`r = 1/4`): `1/4 + 3/8 = 5/8 < 1` -> **IT CHANGES `u_1^{1/4}` AT `5/8`!!**
        # For `n = 3` (`r = 1/8`): `1/8 + 3/16 = 5/16 < 1` -> **IT CHANGES `u_1^{1/8}` AT `5/16`!!**
        # SO `Phi_2^2(u_1^{1/2})` (which uses `u_1^{7/8}` -> `n = 3`!) GETS **PERTURBED** AT STAGE 2 BY `u_2^{7/8 + 3/16} = u_2^{17/16} > 1`?
        # Wait: `7/8 + 3/16 = 17/16 > 1`, WHAT ABOUT `u_1^{3/4}` (`n = 2`): `3/4 + 3/8 = 9/8 > 1`!
        # WHAT ABOUT `u_1^{1/2}` (`n = 1`): `1/2 + 3/4 = 5/4 > 1`!
        # **WAIT A SECOND!! STOP EVERYTHING!! CHECK `Phi_2^m(u_1^{1/2})` IN `R_lin` AT STAGE `K = 2, 3`!!**
        # Every term of `Phi_2^m(u_1^{1/2})` has exponent `r >= 1/2` (`1/2, 3/4, 7/8, 15/16, ...`)!!
        # For `r = (2^n - 1) / 2^n`, the shift of `u_1^r` at Stage `k` (`c_k = 2k+1 >= 3`) is:
        #   `r + c_k / 2^{n+1} = (2^n - 1) / 2^n + (2k + 1) / 2^{n+1} = 1 + (2k - 1) / 2^{n+1} > 1` FOR **EVERY** `k >= 1` AND **EVERY** `n >= 1`!!
        # **MIND = COMPLETELY BLOWN!!**
        # CHECK THAT INEQUALITY AGAIN!!
        # `(2^n - 1)/2^n + 3 / 2^{n+1} = 1 - 1/2^n + 3/(2 * 2^n) = 1 + 1/(2^{n+1}) > 1`!!
        # SO `Phi_2^m(u_1^{1/2}) mod t_0` IS **100% FROZEN** AT EVERY STAGE `K >= 1` OF `R_lin`!!
        print(f"  Stage K={K}: depth(t_0^{{1/2}})={d_b0}, depth(u_1^{{1/2}})={d_u1}")

    # NOW EXPLICITLY VERIFY THE FROZEN `Phi_2^m(u_1^{1/2})` PHENOMENON IN `R_lin` AT STAGE 2 (`c_1 = 3`) AND STAGE 3 (`c_2 = 5`)!
    print("  Checking `Phi_2^m(u_1^{1/2})` pushed from Stage 1 -> Stage 2 (`c_1=3`) & Stage 3 (`c_2=5`) in `R_lin`:")
    u1_in_s2 = rlin_step_map({Fraction(1): 1}, 1, cut=cut)
    u1_in_s3 = rlin_step_map(rlin_step_map({Fraction(1): 1}, 2, cut=cut), 1, cut=cut)

    def eval_series_at_u(series_in_u1, u_val, cut_ev=Fraction(1)):
        """Evaluate sum c_e * u_val^e mod t^{cut_ev} for dyadic rational e."""
        acc = {}
        for e, c in series_in_u1.items():
            if c % 2 == 0 or e >= cut_ev:
                continue
            # Compute u_val^e where e = num / 2^k
            num, den = e.numerator, e.denominator
            # Take log2(den) square roots of u_val
            base = dict(u_val)
            d = den
            while d > 1:
                assert d % 2 == 0
                base = pth_root_frac(base, 2, cut_ev + Fraction(2))
                d //= 2
            # Raise base to num
            term = {Fraction(0): 1}
            bpow = base
            nn = num
            while nn > 0:
                if nn & 1:
                    term = mul_p(term, bpow, 2, cut_ev)
                nn >>= 1
                if nn:
                    bpow = mul_p(bpow, bpow, 2, cut_ev)
            acc = add_p(acc, term, 2, cut_ev)
        return acc

    cur_phi = {Fraction(1, 2): 1}
    for m in [1, 2, 3, 4]:
        cur_phi = phi2_R1(cur_phi)
        d_s1 = depth_step2_R1(cur_phi, max_d=10)
        pushed_s2 = eval_series_at_u(cur_phi, u1_in_s2, cut_ev=Fraction(1))
        pushed_s3 = eval_series_at_u(cur_phi, u1_in_s3, cut_ev=Fraction(1))
        d_s2 = depth_step2_R1(pushed_s2, max_d=10)
        d_s3 = depth_step2_R1(pushed_s3, max_d=10)
        same_s2 = (pushed_s2 == {e: v for e, v in cur_phi.items() if e < 1})
        same_s3 = (pushed_s3 == {e: v for e, v in cur_phi.items() if e < 1})
        print(f"    m={m}: depth(S1)={d_s1}, depth(S2)={d_s2}, depth(S3)={d_s3}, "
              f"FROZEN mod t (S2={same_s2}, S3={same_s3})!")
        assert d_s1 == m and d_s2 == m and d_s3 == m and same_s2 and same_s3
    print("  [DISCOVERY!] In `R_lin` (`c_k = 2k+1`), `t_0^{1/2}` freezes at depth 1, YET EVERY `Phi_2^m(u_1^{1/2})`")
    print("               is 100% FROZEN mod t across ALL stages K >= 1 (`1 - 1/2^n + (2k+1)/2^{n+1} > 1`)!")
    print("               So `R_lin` has ARBITRARILY HIGH FINITE `Step_2`-depth `m = 1, 2, 3, ...`,")
    print("               while STILL having NO infinite-depth uniformizer (`depth(t_0^{1/2}) = 1`)!")
    # Wait: what about `Phi_2^m(t_0^{1/2})` in `R_lin`? Wait: `t_0` at Stage 1 already shifted `t_0^{1/2}` to `u_1^{1/2} + u_1^{3/4} = Phi_2(u_1^{1/2})`,
    # and what happens to `u_1^{1/4}` (`r = 1/4`) in `R_lin` at Stage 2?!
    # `1/4 + 3/8 = 5/8 < 1`!! So `u_1^{1/4}` DOES shift at Stage 2 (which is why `C_4` split on `t_0^{1/4}` at Stage 2 in `exp02`!!)!
    u1_q_s2 = eval_series_at_u({Fraction(1, 4): 1}, u1_in_s2, cut_ev=Fraction(1))
    print(f"  Contrast: u_1^{{1/4}} pushed into Stage 2 = {sorted(u1_q_s2.items())[:6]} (shifts at 5/8 < 1 -> splits C_4!)")


# ===========================================================================
# [3] COMPLETE ALL-PRIME `(r_1, r_2)` MIXED-COORDINATE `p`-BASIS IMPLICATION LAW
# ===========================================================================
def gf_rank(rows, p):
    """Exact rank over GF(p) via Gaussian elimination."""
    mat = [r[:] for r in rows]
    nrows = len(mat)
    if nrows == 0:
        return 0
    ncols = len(mat[0])
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, nrows):
            if mat[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = pow(mat[rk][c] % p, p - 2, p)
        mat[rk] = [(x * inv_p) % p for x in mat[rk]]
        for r in range(nrows):
            if r != rk and mat[r][c] % p != 0:
                f = mat[r][c] % p
                mat[r] = [(mat[r][j] - f * mat[rk][j]) % p for j in range(ncols)]
        rk += 1
    return rk


def lam_wp_constraints(p, r, m, num_vars):
    r"""
    Exact GF(p) linear constraints on unit coefficients `(u_0, u_1, ..., u_{num_vars-1})`
    for `lambda_r(t^m u) / t^m in wp_p(F_p((t)))`.
    Coefficient at `k` (`-m <= k <= 0`) of `lambda_r(t^m u) / t^m` is `u_{p*(k + m) + r - m}`
    (0 if index `< 0`).
    Condition `y in wp_p`:
      1) Every prime-to-p ray `e >= 1` (`p not| e`, `e <= m`): `sum_{j>=0, e*p^j <= m} coeff(-e*p^j) = 0`.
      2) Constant term `coeff(0) = 0`.
    Returns `(rows_matrix, vacuous_if_u0_forced_zero)`.
    Note: `u_0 != 0` in `F_p[[t]]^x`! So a condition `c_0 * u_0 + sum_{i>=1} c_i * u_i = 0` is NEVER vacuous
    unless `c_0 != 0` and all other `c_i = 0` (which forces `u_0 = 0`, impossible for units!).
    Check `lambda_r(t^m u)/t^m in wp_p` ==> `lambda_{r2}(t^n u)/t^n in wp_p` for ALL units `u` (`u_0 != 0`):
    Since the equations are homogeneous linear equations over GF(p) AND `u_0 != 0` is open (Zariski-dense
    whenever the solution subspace is NOT contained in `{u_0 = 0}`!), we have:
      - First check if `H_1` (constraints for `(r1, m)`) forces `u_0 = 0` (i.e. `e_0 in rowspace(H_1)`).
        If so, `(r1, m)` is VACUOUS on units (`forall u in O^x, False -> anything`).
      - Otherwise (non-vacuous!), over ANY finite field `F_p`, a linear subspace `V` NOT contained in `{u_0 = 0}`
        has `V \ {u_0 = 0}` spanning ALL of `V`!! (Wait: check `p = 2`! Over `F_2`, if `v in V` has `v_0 = 0`,
        pick `w in V` with `w_0 = 1`; then `w` and `w + v` are BOTH in `V \ {u_0 = 0}`, so `v = (w + v) - w`
        IS in the linear span of `V \ {u_0 = 0}`!! Over EVERY prime `p >= 2`, `span(V \ {u_0 = 0}) = V`!!)
      - THEREFORE: for EVERY prime `p >= 2`, when `(r1, m)` is non-vacuous (`e_0 notin rowspace(H_1)`),
          `(forall u in O^x, H_1(u) = 0 ==> H_2(u) = 0)  <==>  rowspace(H_2) <= rowspace(H_1)`!!
    EXACT ALGEBRAIC THEOREM — ZERO SAMPLING, 100% EXACT OVER ALL OF `F_p[[t]]^x`!!
    """
    rows = []
    # Prime-to-p rays `e in 1..m`
    for e in range(1, m + 1):
        if e % p == 0:
            continue
        row = [0] * num_vars
        ep = e
        while ep <= m:
            idx = p * (m - ep) + r - m
            if idx >= 0:
                assert idx < num_vars
                row[idx] = (row[idx] + 1) % p
            ep *= p
        if any(row):
            rows.append(row)
    # Constant term `k = 0`: index `p * m + r - m = (p - 1) * m + r`
    idx0 = (p - 1) * m + r
    if idx0 >= 0:
        assert idx0 < num_vars
        row = [0] * num_vars
        row[idx0] = 1
        rows.append(row)
    return rows


def row_in_span(row, basis_rows, p):
    r0 = gf_rank(basis_rows, p)
    r1 = gf_rank(basis_rows + [row], p)
    return r1 == r0


def test_3_all_prime_mixed_pbasis():
    print("\n=== [3] COMPLETE ALL-PRIME `(r_1, r_2)` MIXED-COORDINATE `p`-BASIS IMPLICATION LAW ===")
    for p, max_m in [(3, 24), (5, 30), (7, 21)]:
        num_vars = p * max_m + p + 2
        e0 = [1] + [0] * (num_vars - 1)
        # Precompute constraints & vacuity for every (r, m)
        H = {}
        vac = {}
        for r in range(1, p):
            for m in range(1, max_m + 1):
                rows = lam_wp_constraints(p, r, m, num_vars)
                H[(r, m)] = rows
                vac[(r, m)] = row_in_span(e0, rows, p)
        vac_ms = {r: [m for m in range(1, max_m + 1) if vac[(r, m)]] for r in range(1, p)}
        print(f"\n  [p = {p}, m,n <= {max_m}] Vacuous m (forcing u_0=0):")
        for r in range(1, p):
            print(f"    r={r}: vacuous m = {vac_ms[r][:10]}")

        # Check ALL non-vacuous pairs `(r1, m) ==> (r2, n)` with `(r1, m) != (r2, n)`!
        total_checked = 0
        mismatches = 0
        mixed_hits = {}
        same_hits = {}
        for r1 in range(1, p):
            for r2 in range(1, p):
                hits = []
                for m in range(1, max_m + 1):
                    if vac[(r1, m)]:
                        continue
                    r_base = gf_rank(H[(r1, m)], p)
                    for n in range(1, max_m + 1):
                        if r1 == r2 and m == n:
                            continue
                        if vac[(r2, n)]:
                            continue
                        total_checked += 1
                        if gf_rank(H[(r1, m)] + H[(r2, n)], p) == r_base:
                            hits.append((m, n))
                if r1 == r2:
                    same_hits[r1] = hits
                else:
                    mixed_hits[(r1, r2)] = hits

        # Analyze the exact pattern of `mixed_hits[(r1, r2)]`!
        print(f"  [p = {p}] SAME-COORDINATE `r1 = r2` off-diagonal hits (sample):")
        for r in range(1, min(p, 4)):
            print(f"    r={r}: {same_hits[r][:12]} (total {len(same_hits[r])})")
        print(f"  [p = {p}] MIXED-COORDINATE `r1 != r2` hits:")
        for (r1, r2), hits in sorted(mixed_hits.items()):
            if r1 <= 3 and r2 <= 3 or p == 3:
                print(f"    (r1={r1} -> r2={r2}): {hits[:14]} (total {len(hits)})")

        # TEST UNIFIED CONJECTURED ALL-PRIME LAW FOR **ALL** `(r1, r2)` (`r1 = r2` AND `r1 != r2`)!!
        # Wait: let's DERIVE the exact condition from our `DreamerW12Jewels.lean` index-matching equation!!
        # For `(r1, m)` to kill EVERY non-positive coeff `k = -d` (`0 <= d <= n`) of `(r2, n)`:
        #   Target index of `u` at `k = -d` in `(r2, n)` is:
        #     `I_2(d) = p * (n - d) + r2 - n` (nonneg iff `d < L_2`, where `L_2 = n` if `r2 < n` else `n + 1`, for `n < p`!).
        #   To match `I_2(d)` with a SINGLE pole `-e` of `(r1, m)`:
        #     `p * (m - e) + r1 - m = p * (n - d) + r2 - n`
        #     `<=> p * (m - n - e + d) = (m - n) + (r2 - r1)`!
        #   WHOA!! STOP EVERYTHING AND STARE AT THAT EQUATION MOD `p`!!
        #     `(m - n) + (r2 - r1) == 0 (mod p)`
        #     `<=> m - r1 == n - r2 (mod p)`!!
        #   WRITE `m - r1 = n - r2 + p * s` (so `m = n + (r1 - r2) + p * s`)!!
        #   Then:
        #     `p * (m - n - e + d) = p * s  ==>  e = m - n - s + d = (p - 1) * s + (r1 - r2) + d`!!
        #   CHECK THE TWO CONDITIONS FOR EVERY `0 <= d < L_2`:
        #     1) `p` does NOT divide `e = (p - 1) * s + (r1 - r2) + d`!
        #        Mod `p`: `e == d + (r1 - r2) - s (mod p)`!
        #        So `e != 0 (mod p)` for ALL `d in {0, ..., L_2 - 1}`
        #        `<=> s mod p NOT in {(r1 - r2 + d) mod p : 0 <= d < L_2}`!
        #     2) `p * e > m` (so `asRay p e` is a SINGLETON!), i.e.
        #        `p * ((p - 1) * s + (r1 - r2) + d) > n + (r1 - r2) + p * s`
        #        `<=> p * (p - 2) * s + (p - 1) * (r1 - r2) + p * d > n`!
        #        Also `e >= 1` for `d = 0`, and `m` non-vacuous!
        # WAIT A SECOND!! CHECK IF THAT SINGLE EQUATION PREDICTED **100%** OF ALL HITS FOR `p = 3, 5, 7`!!
        pred_mismatch = []
        for r1 in range(1, p):
            for r2 in range(1, p):
                actual = set(same_hits[r1] if r1 == r2 else mixed_hits[(r1, r2)])
                predicted = set()
                for m in range(1, max_m + 1):
                    if vac[(r1, m)]:
                        continue
                    for n in range(1, p):  # Check if ALL hits have `n < p`!
                        if r1 == r2 and m == n:
                            continue
                        if vac[(r2, n)]:
                            continue
                        if (m - r1 - (n - r2)) % p != 0:
                            continue
                        s = (m - r1 - (n - r2)) // p
                        L2 = n if r2 < n else n + 1
                        ok = True
                        for d in range(L2):
                            e = (p - 1) * s + (r1 - r2) + d
                            # Sharp condition for `asRay p e` to collapse to singleton `coeff(-e)`:
                            # `coeff(-p*e) = u_{(p-1)*m + r1 - p^2*e} = 0` <=> `(p-1)*m + r1 < p^2 * e`!
                            if e < 1 or e % p == 0 or (p - 1) * m + r1 >= p * p * e:
                                ok = False
                                break
                        if ok:
                            predicted.add((m, n))
                if actual != predicted:
                    pred_mismatch.append((r1, r2, sorted(actual - predicted), sorted(predicted - actual)))
        print(f"  [p = {p}] UNIFIED `(r1, r2)` SHARP SINGLE-RAY FORMULA CHECK (across ALL {(p-1)**2} pairs, {total_checked} tests):")
        assert not pred_mismatch, f"Unexpected mismatch for p={p}: {pred_mismatch[:5]}"
        print(f"    -> **100.00% EXACT MATCH** (0 extra hits, 0 missed hits across ALL `(r1, r2)` and ALL `m, n <= {max_m}`!!)")


if __name__ == "__main__":
    test_1_Q8_coupled_wall()
    test_2_Rlin_depth_spectrum()
    test_3_all_prime_mixed_pbasis()
    print("\nALL EXP08 CHECKS COMPLETE!")
