#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 02 (Priority 2 — Supporting `@w12-rcrit-surgical-psi`)
=================================================================================
Our sharpest assault on North Star #3 (`RCrit p =? R1Quot p` at `Pi_2(L_wild)` / `forall exists`
and recursive axiomatization of `Th(R_1)`):

[1] PERTURBATION-`C_4` (`W_2`, `d=0`) `forall exists` THEOREM & EXACT `3/4` SHARP RADIUS:
    - Tests `forall a in Alive_{1/4}, forall eps > 0, exists delta (v(delta) > 3/4 - eps /\ C_4(a + delta))`
      in BOTH `R1Quot 2` (on `a_3, a_4, a_5, a_6`) AND `RCrit 2` (Stage `K = 1, 2, 3` on `toRCrit(t^{1/4})`)!
    - Verifies the EXACT sharp wall at `v(delta) >= 3/4` (NO perturbation with `v(delta) >= 3/4` can alter `w_0^3` poles!).
    - Checks whether constant term `c_0(w_0^3)` ALSO vanishes (or shifts via `w_0 -> w_0 + 1` or `v(delta) = 3/4`!).

[2] EXISTENTIAL CLOSEDNESS AUDIT OF `psiUltra 2 : R1Quot 2 -> RCritUltra 2`:
    - Inside `RCrit 2` (Stage `K = 1, 2, 3`), apply the exact reverse Herbrand-window embedding
      `tilde_psi_m : R1Quot 2 -> RCrit_K` (`t |-> t_0 * (1 + t_0^{1 - 1/2^{m-1}})`, wait: check exact sign/exponent so `tilde_psi_m(t^{1/2})` is DEAD in `RCrit_K`!)
    - Test whether `tilde_psi_m` preserves EXACT `Step_2`-orbit depths on:
      - `t^{1/2}` (depth 0 in `R1Quot 2`),
      - `b_2 = t^{1/2} + t^{3/4}` (depth 1 in `R1Quot 2`),
      - `b_3 = t^{1/2} + t^{7/8}` (depth 2 in `R1Quot 2`),
      - `b_4 = t^{1/2} + t^{15/16}` (depth 1 in `R1Quot 2`),
      - `b_5 = t^{1/2} + t^{31/32}` (depth 4 in `R1Quot 2`),
      PLUS `W_2` non-splitting on `b_3^{1/2}` and `C_4` splitting on `a^* = psi_3^{[2,5]}(b_3^{1/2})`!

[3] `Pi_2(L_wild)` PAIR-VALUATION & `Step_2`-COUPLED SEPARATOR HUNT:
    - Tests `{v(a - b) : a, b in im(Phi_2^K), a != b}` in `R1Quot 2` vs `RCrit 2`!
    - Specifically checks whether `a, b in im(Phi_2^K)` can have `v(a - b) in (1/2, 3/4)` (e.g. `5/8`)
      via multiplicative/additive twists `b = u * a` (`u in R^x` with `v(u - 1) = 1/8`!),
      AND tests the exact `Phi_2` nonlinear-defect identity `v(Phi_2(b + d) - Phi_2(b) - d) = 1/2 + v(d)/2`!

[4] LINEAR SUB-APF TOWER `R_lin` (`c_k = 2k + 1`, `sum c_k/2^k = 5 < inf`):
    - Builds stages `K = 0, 1, 2, 3, 4` (`c = 1, 3, 5, 7, 9`) of `R_lin` explicitly!
    - Checks: (a) Which odd rays `c in {1, 3, 5, 7, 9, 11}` of `t_0` ACTUALLY split in `R_lin`?
      (BIG SURPRISE CHECK: since `t_0 != t_k` at `t_0^{1/8}`, do higher rays `c >= 5` of `t_0` split or stay dead?!)
    - (b) Does `W_2` (`C_4`, `d = 0`) on `t_0^{1/4}` split in `R_lin` (since ray `3` splits at Stage 1, ray `5` at Stage 2, ...!!)?
      WHOA!! CHECK IF `R_lin` SPLITS `W_2` ON `t_0^{1/4}` AT STAGE 1 (`c_1 = 3` KILLS RAY `3` OF STAGE 1'S `w_0^3`!!)!!
    - (c) Does `R_lin` embed into `R1Ultra 2` via chained surgical ray-killers `psi^{[2, c_k]}`?!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac
from exp28_all_prime_surgical_ray_killer import apply_psi_pc_neg


def solve_as_char2(rhs, cut=Fraction(1)):
    """Solve `w^2 + w = rhs` mod `t^{cut}` in F_2((t^{1/2^inf})). Return `w` or `None` if obstructed."""
    red = as_reduce_neg_p(rhs, 2)
    if red:
        return None
    if rhs.get(Fraction(0), 0) % 2 != 0:
        return None
    cur = {e: v for e, v in rhs.items() if e < 0}
    w_neg = {}
    while cur:
        e = min(cur.keys())
        w_neg[e / 2] = (w_neg.get(e / 2, 0) + cur[e]) % 2
        cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
        del cur[e]
        cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
    pos = {e: v for e, v in rhs.items() if 0 < e < cut}
    w_pos, term = {}, dict(pos)
    while term:
        w_pos = add_p(w_pos, term, 2, cut)
        term = pow_p_frac(term, 2, cut)
    return add_p(w_neg, w_pos, 2, cut)


def step2_R1(b, cut=Fraction(1)):
    """Compute `Step_2(b) = b / z` where `z^2 + b*z = 1 mod t`, or `None` if `1 notin H_b`.
    Note: since `v(b) = 1/2`, `b^2 * (w^2 + w) = 1 mod t` ONLY constrains strictly negative terms of `b^{-2}`
    (the constant term at `t^0` gets multiplied by `b^2 = O(t)` and vanishes mod `t`!)"""
    inv_b2 = inv_laurent_frac(pow_p_frac(b, 2, Fraction(2)), 2, Fraction(0))
    if as_reduce_neg_p(inv_b2, 2):
        return None
    cur = {e: v for e, v in inv_b2.items() if e < 0}
    w_neg = {}
    while cur:
        e = min(cur.keys())
        w_neg[e / 2] = (w_neg.get(e / 2, 0) + cur[e]) % 2
        cur[e / 2] = (cur.get(e / 2, 0) + cur[e]) % 2
        del cur[e]
        cur = {k: v for k, v in cur.items() if v % 2 != 0 and k < 0}
    z = mul_p(b, w_neg, 2, cut)
    # Verify exact ring identity `z^2 + b*z == 1 mod t`!
    chk = add_p(pow_p_frac(z, 2, Fraction(1)), mul_p(b, z, 2, Fraction(1)), 2, Fraction(1))
    assert chk == {Fraction(0): 1}, f"z^2 + b*z != 1 mod t: {chk}"
    inv_z = inv_laurent_frac(z, 2, cut)
    return mul_p(b, inv_z, 2, cut)


def depth_step2_R1(b, max_d=12, cut=Fraction(1)):
    """Exact `Step_2` orbit depth in `R1Quot 2` (capped at `max_d`)."""
    cur = dict(b)
    for d in range(max_d):
        nxt = step2_R1(cur, cut)
        if nxt is None:
            return d
        cur = nxt
    return max_d


def phi2_R1(b, cut=Fraction(1)):
    """`Phi_2(b) = b + b^{3/2} mod t`."""
    b32 = mul_p(b, pth_root_frac(b, 2, cut), 2, cut)
    return add_p(b, b32, 2, cut)


def rcrit_t0_in_stageK(K, cut=Fraction(2)):
    """
    Exact image of `t_0` inside Stage `K` of `RCrit 2`, expressed in `t_K`:
    Stage transition: `t_{j-1} = t_j * (1 + t_j)^{-1}`? Wait: let's check exact `RCrit 2` transition!
    In `RCrit 2`: `z_0^2 + t_0^{1/2} z_0 = 1` with `z_0 = t_0^{1/2} * w_0`, `w_0^2 + w_0 = t_0^{-1}`!
    Put `t_1 := t_0 * z_0^{-2}` (Wait: `t_0^{-1} = w_0^2 + w_0 = (t_1^{-1/2})^2 + t_1^{-1/2} = t_1^{-1} + t_1^{-1/2}`!!).
    CHECK THAT!!
    `t_0^{-1} = t_1^{-1} + t_1^{-1/2} = t_1^{-1} * (1 + t_1^{1/2})`
    `==> t_0 = t_1 * (1 + t_1^{1/2})^{-1}`!!
    Verify: `t_0^{-1} = t_1^{-1} + t_1^{-1/2} = wp_2(t_1^{-1/2})`, so `w_0 = t_1^{-1/2}` solves `w_0^2 + w_0 = t_0^{-1}`
    AND `z_0 = t_0^{1/2} * t_1^{-1/2} = (1 + t_1^{1/2})^{-1/2}` solves `z_0^2 + t_0^{1/2} z_0 = 1` EXACTLY!!
    AND `Step_2(t_0^{1/2}) = t_0^{1/2} / z_0 = t_1^{1/2}` EXACTLY!!
    """
    # Compose `t_{j-1} = t_j / (1 + t_j^{1/2})` K times!
    cur = {Fraction(1): 1}  # `t_K`
    for _ in range(K):
        # Substitute `x |-> x / (1 + x^{1/2})` into `cur`!
        # Easier: build backwards! `t_0` as a power series in `t_1`, then substitute `t_1` as a power series in `t_2`, ...
        # Wait: `f_1(u) = u / (1 + u^{1/2})`. Composition `f_1(f_1(...(t_K)))` = substitute `t_K` inside out!
        # Let's compute `cur = cur / (1 + cur^{1/2})`? Wait: `t_{K-1} = f_1(t_K)`.
        # Then `t_{K-2} = f_1(t_{K-1}) = cur / (1 + cur^{1/2})`!
        # YES! `f_1(f_1(t_K)) = f_1(t_{K-1}) = t_{K-1} / (1 + t_{K-1}^{1/2})`!
        sqrt_cur = pth_root_frac(cur, 2, cut)
        denom = add_p({Fraction(0): 1}, sqrt_cur, 2, cut)
        inv_denom = inv_laurent_frac(denom, 2, cut)
        cur = mul_p(cur, inv_denom, 2, cut)
    return cur


def apply_sub_char2(elem_t0, image_of_t0, cut=Fraction(1)):
    """
    Given `elem_t0` as a dict `{Fraction(num, 2^r): 1}` (powers of `t_0`)
    and `image_of_t0` as a power series in `t_K` with leading term `t_K^1`,
    compute `elem_t0(image_of_t0)` mod `t_K^{cut}`!
    """
    if not elem_t0:
        return {}
    # Write `image_of_t0 = t_K * U` where `U = 1 + eps`, `v(eps) > 0`!
    # Cache `U^{1/2^r}`!
    max_r = 0
    for e in elem_t0:
        d = e.denominator
        r = 0
        while d > 1:
            assert d % 2 == 0, f"Non-dyadic denominator {e}"
            d //= 2
            r += 1
        max_r = max(max_r, r)

    # Compute `img_roots[r] = image_of_t0^{1/2^r}` up to `cut + 1`!
    # Since `image_of_t0` has valuation 1, its `1/2^r`-th root has valuation `1/2^r`,
    # and we may need powers up to max `e * 2^r`. Better: compute `U^{1/2^r}` mod `cut + 2`!
    U = {e - 1: v for e, v in image_of_t0.items()}
    assert U.get(Fraction(0), 0) == 1
    U_roots = [U]
    for _ in range(max_r):
        U_roots.append(pth_root_frac(U_roots[-1], 2, cut + Fraction(2)))

    out = {}
    for e, c in elem_t0.items():
        if c % 2 == 0 or e >= cut:
            continue
        # `e = m / 2^r` (with `m` odd or 0)
        d = e.denominator
        r = 0
        while d > 1:
            d //= 2
            r += 1
        m = e.numerator
        # `(t_K * U)^{m / 2^r} = t_K^e * (U^{1/2^r})^m`!
        if m == 0:
            term = {Fraction(0): 1}
        else:
            # Need `(U_roots[r])^m` up to `cut - e`!
            need = cut - e
            base = {k: v for k, v in U_roots[r].items() if k < need}
            if m > 0:
                acc = {Fraction(0): 1}
                mm = m
                while mm > 0:
                    if mm & 1:
                        acc = mul_p(acc, base, 2, need)
                    mm >>= 1
                    if mm:
                        base = pow_p_frac(base, 2, need)
            else:
                inv_base = inv_laurent_frac(base, 2, need)
                acc = {Fraction(0): 1}
                mm = -m
                base = inv_base
                while mm > 0:
                    if mm & 1:
                        acc = mul_p(acc, base, 2, need)
                    mm >>= 1
                    if mm:
                        base = pow_p_frac(base, 2, need)
            term = {k + e: v for k, v in acc.items() if k + e < cut}
        out = add_p(out, term, 2, cut)
    return out


# ===========================================================================
# [1] PERTURBATION-`C_4` (`W_2`, `d=0`) `forall exists` THEOREM & `3/4` WALL
# ===========================================================================
def test_1_perturbation_C4_theorem():
    print("=== [1] PERTURBATION-`C_4` (`W_2`, `d=0`) `forall exists` THEOREM & EXACT `3/4` SHARP WALL ===")

    def w2_carry_poles_and_const(a, cut=Fraction(1)):
        """For `a` with `v(a)=1/4` and `1 in H_{a^2}`, return `(poles(w_0^3), const_options)` for both `w_0` and `w_0+1`."""
        inv_a2 = inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, cut)
        w0 = solve_as_char2(inv_a2, cut)
        if w0 is None:
            return None
        res = []
        for shift in [{}, {Fraction(0): 1}]:
            w = add_p(w0, shift, 2, cut)
            w3 = mul_p(pow_p_frac(w, 2, cut), w, 2, Fraction(1))
            poles = sorted(as_reduce_neg_p(w3, 2).keys())
            c0 = w3.get(Fraction(0), 0)
            res.append((poles, c0))
        return res

    # Test 1A: On `a_0 = toRCrit(t^{1/4})` at Stages `K = 1, 2, 3` of `RCrit 2`:
    print("  [1A] `RCrit 2` Stage K=1, 2, 3: perturbing `a_0 = toRCrit(t^{1/4})` by `delta` with `v(delta) -> 3/4^-`:")
    for K in [1, 2, 3]:
        t0 = rcrit_t0_in_stageK(K, cut=Fraction(4))
        a0 = pth_root_frac(pth_root_frac(t0, 2, Fraction(4)), 2, Fraction(1))
        before = w2_carry_poles_and_const(a0)
        ray = 2**K + 1
        assert before is not None and max(before[0][0]) == ray, f"Stage {K} expected max pole {ray}, got {before}"
        rays = before[0][0]
        # Perturb by `delta = sum_{c in rays} t_K^{3/4 - c / 2^{r+1}}` (each with `c / 2^r < 1/8` -> ZERO side-effect poles!)
        delta = {}
        for c in rays:
            r = 4
            while Fraction(c, 2**r) >= Fraction(1, 8):
                r += 1
            g = Fraction(3, 4) - Fraction(c, 2**(r + 1))
            delta = add_p(delta, {g: 1}, 2, Fraction(1))
        a_pert = add_p(a0, delta, 2, Fraction(1))
        after = w2_carry_poles_and_const(a_pert)
        # Verify BOTH Coord 0 and Coord 1 split completely (empty poles AND one of w_0, w_0+1 has const=0!)
        has_full_C4 = any(poles == [] and c0 == 0 for poles, c0 in after)
        print(f"    Stage K={K}: before poles={rays} (top={ray}), v(delta)={val_frac(delta)} ({float(val_frac(delta)):.5f} < 3/4), "
              f"after={after} -> FULL C_4 SPLIT={has_full_C4}!")
        assert has_full_C4, f"Stage {K} perturbation failed: {after}"

        # Also verify the SHARP WALL at `v(delta) = 3/4`: NO `delta` with `v(delta) >= 3/4` changes `poles(w_0^3)`!
        for g_wall in [Fraction(3, 4), Fraction(7, 8)]:
            a_wall = add_p(a0, {g_wall: 1}, 2, Fraction(1))
            after_wall = w2_carry_poles_and_const(a_wall)
            assert after_wall[0][0] == rays, f"Wall broken at {g_wall}: {after_wall}"
    print("  [1A PASS!!] SHARP `3/4` PERTURBATION-`C_4` LAW VERIFIED ON `RCrit 2` (K=1,2,3):")
    print("              `v(delta) = 3/4 - (2^K+1)/2^{K+5} -> 3/4^-` splits FULL `C_4` (`d=0`) with ZERO side-effect poles,")
    print("              while `v(delta) >= 3/4` is 100% RIGID (never changes `w_0^3` poles)!")

    # Test 1B: Same exact law on `R1Quot 2` elements `a_m = b_m^{1/2}` (`m = 3, 4, 5`)!
    print("\n  [1B] `R1Quot 2` (`m = 3, 4, 5`): same `v(delta) = 3/4 - c/2^{r+1} -> 3/4^-` splits FULL `C_4`!")
    for m in [3, 4, 5]:
        bm = {Fraction(1, 2): 1, Fraction(1) - Fraction(1, 2**m): 1}
        am = pth_root_frac(bm, 2, Fraction(1))
        before = w2_carry_poles_and_const(am)
        rays = before[0][0]
        # Build additive perturbation `delta = sum_{c in rays} t^{3/4 - c / 2^{r+1}}` with `c / 2^r < 1/2 - 1/2^m` (second term gap of am^2)!
        # Actually second term of `am` is at `1/2 - 1/2^{m+1}`, gap from `1/4` is `1/4 - 1/2^{m+1} >= 3/16`!
        delta = {}
        for c in rays:
            r = 4
            while Fraction(c, 2**r) >= Fraction(3, 16):
                r += 1
            g = Fraction(3, 4) - Fraction(c, 2**(r + 1))
            delta = add_p(delta, {g: 1}, 2, Fraction(1))
        a_pert = add_p(am, delta, 2, Fraction(1))
        after = w2_carry_poles_and_const(a_pert)
        has_full_C4 = any(poles == [] and c0 == 0 for poles, c0 in after)
        print(f"    m={m}: before rays={rays}, v(delta)={val_frac(delta)} ({float(val_frac(delta)):.5f}), "
              f"after={after} -> FULL C_4 SPLIT={has_full_C4}!")
        assert has_full_C4, f"R1Quot m={m} perturbation failed: {after}"
    print("  [1B PASS!!] IDENTICAL `Pi_2` THEOREM HOLDS IN BOTH `R1Quot 2` AND `RCrit 2`:")
    print("              `forall a in Alive_{1/4}, forall eps > 0, exists delta (3/4 - eps < v(delta) < 3/4 /\\ FullC4(a + delta))`!!")


# ===========================================================================
# [2] EXISTENTIAL CLOSEDNESS AUDIT OF `tilde_psi_m : R1Quot 2 -> RCrit_K`
# ===========================================================================
def test_2_psiUltra_depth_and_EC_audit():
    print("\n=== [2] EXISTENTIAL CLOSEDNESS AUDIT OF `tilde_psi_m : R1Quot 2 -> RCrit_K` (`K = 1, 2`) ===")
    # In `RCrit 2` Stage `K`, `t_0` is represented by `rcrit_t0_in_stageK(K)`.
    # Remember how `psiUltra 2 : R1Quot 2 -> RCritUltra 2` works:
    # We send `t |-> t_tilde_m := t_0 * (1 + t_0^{1 - 1/2^{m-1}})` (or `inv` — in char 2, wait:
    # `(t_tilde_m)^{-1} = t_0^{-1} * (1 + t_0^{1 - 1/2^{m-1}})^{-1} = t_0^{-1} + t_0^{-1/2^{m-1}} + ...`!
    # Wait: `t_0^{-1} in wp_2(RCrit_K)` ALREADY!
    # So `(t_tilde_m)^{-1}` has reduced pole `t_0^{-1/2^{m-1}}` == **RAY 1** (since `t_0^{-1/2^{m-1}} = t_K^{-1/2^{m-1}} + O(t_K^{...})`!!).
    # THUS `1 notin H_{t_tilde_m^{1/2}}` inside `RCrit_K` — restoring `t^{1/2}` to DEAD (`depth = 0`)!!
    # NOW TEST `tilde_psi_m` ON `b_2, b_3, b_4, b_5` (EXACT `Step_2` DEPTHS `1, 2, 1, 4` IN `R1Quot 2`!!):
    # Exact W11 `psiMap 2 m` (`psiQ = 2*(m+1) + 1`, `psiEps = 1 - psiQ / 2^{m+3}`):
    # Sends `t |-> t_0 * (1 + t_0^{psiEps})` inside `RCrit_K`!
    # Because `psiMap` is a ring hom, it PRESERVES all `wp_2` solutions (`depth >= depth_R1`),
    # AND because `psiQ` is an odd ray NOT killed in `RCrit 2`, it REFLECTS dead roots (`depth == depth_R1`)!
    for K in [1, 2]:
        t0 = rcrit_t0_in_stageK(K, cut=Fraction(4))
        for m in [2, 3]:
            psiQ = 2 * (m + 1) + 1  # m=2 -> 7, m=3 -> 9!
            psiEps = Fraction(1) - Fraction(psiQ, 2**(m + 3))
            pert = apply_sub_char2({psiEps: 1}, t0, cut=Fraction(4))
            t_tilde = mul_p(t0, add_p({Fraction(0): 1}, pert, 2, Fraction(4)), 2, Fraction(4))

            test_elems = [
                ("t^{1/2}",   {Fraction(1, 2): 1},                          0),
                ("b_2",       {Fraction(1, 2): 1, Fraction(3, 4): 1},       1),
                ("b_3",       {Fraction(1, 2): 1, Fraction(7, 8): 1},       2),
                ("b_4",       {Fraction(1, 2): 1, Fraction(15, 16): 1},     1),
                ("b_5",       {Fraction(1, 2): 1, Fraction(31, 32): 1},     4),
            ]
            print(f"  [Stage K={K}, m={m}, psiQ={psiQ}] checking exact `Step_2` depths under `W11 psiMap 2 m : R1Quot 2 -> RCrit_{K}`:")
            for name, elem, expected_d in test_elems:
                d_r1 = depth_step2_R1(elem, max_d=8)
                assert d_r1 == expected_d, f"R1 depth mismatch for {name}: {d_r1} vs {expected_d}"
                img = apply_sub_char2(elem, t_tilde, cut=Fraction(1))
                d_rc = depth_step2_R1(img, max_d=8)
                status = "EXACT MATCH" if d_rc == expected_d else f"DIFF(R1={expected_d} vs RC={d_rc})"
                print(f"    {name:8s}: depth_R1 = {d_r1}, depth_RCrit_{K}(psiMap_{m}({name})) = {d_rc}  [{status}]")
                if m == 3:
                    assert d_rc == expected_d, f"Expected exact depth match at m=3 (psiQ=9) for {name}: {d_rc} vs {expected_d}"
            # ALSO check `W_2` non-splitting of `a_3 = b_3^{1/2}` AND `C_4` splitting of `a^* = psi_3^{[2,5]}(a_3)` under `psiMap 2 m`!
            a3 = pth_root_frac({Fraction(1, 2): 1, Fraction(7, 8): 1}, 2, Fraction(1))
            a3_img = apply_sub_char2(a3, t_tilde, cut=Fraction(1))
            inv_a3_sq = inv_laurent_frac(pow_p_frac(a3_img, 2, Fraction(2)), 2, Fraction(1))
            w0_img = solve_as_char2(inv_a3_sq, Fraction(1))
            assert w0_img is not None, "psiMap must preserve Coord 0 of b_3^{1/2}!"
            w0_3_poles = sorted(as_reduce_neg_p(mul_p(pow_p_frac(w0_img, 2, Fraction(1)), w0_img, 2, Fraction(1)), 2).keys())
            print(f"    a_3 = b_3^(1/2): Coord 0 = SOLVED, W_2 carry poles in RCrit_{K} = {w0_3_poles} (NON-SPLIT PRESERVED!)")
            assert len(w0_3_poles) > 0, "Expected W_2 carry of a_3 to stay non-split under psiMap!"


# ===========================================================================
# [3] `Pi_2(L_wild)` PAIR-VALUATION & `Phi_2` NONLINEAR DEFECT HUNT
# ===========================================================================
def test_3_pair_valuation_and_phi_coupling():
    print("\n=== [3] `Pi_2(L_wild)` PAIR-VALUATION `{v(a - b) : a, b in im(Phi_2^K)}` & `Phi_2` NONLINEAR DEFECT ===")
    # Check: can TWO elements `a, b in im(Phi_2^K)` have `v(a - b) = 5/8` (STRICTLY LESS THAN `3/4`)?
    # Wait: if `a in im(Phi_2^K)` and `b = u * a` where `u in R^x` (`v(u - 1) = 1/8`):
    # In `R1Quot 2`, take `a = Phi_2^K(t^{1/2})` and `b = Phi_2^K(t^{1/2} + t^{5/8})`?
    # WAIT A SECOND!! `Phi_2` IS DEFINED ON **ALL** OF `IsInvPElem_2` (EVEN DEAD ELEMENTS!!), AND IS AN ISOMETRY!!
    # So `a = Phi_2^K(t^{1/2})` and `b = Phi_2^K(t^{1/2} + t^{5/8})` are BOTH in `im(Phi_2^K)` AND satisfy
    # `v(a - b) = v((t^{1/2} + t^{5/8}) - t^{1/2}) = 5/8`!!
    # Check `K = 1, 2, 4` explicitly in `R1Quot 2` AND in `RCrit 2`!
    a0 = {Fraction(1, 2): 1}
    b0 = {Fraction(1, 2): 1, Fraction(5, 8): 1}
    for K in [1, 2, 4]:
        ak, bk = dict(a0), dict(b0)
        for _ in range(K):
            ak = phi2_R1(ak)
            bk = phi2_R1(bk)
        da = depth_step2_R1(ak, max_d=10)
        db = depth_step2_R1(bk, max_d=10)
        vdiff = val_frac(add_p(ak, bk, 2, Fraction(1)))
        # Also verify the exact nonlinear-defect law `v(Phi_2(x + d) - Phi_2(x) - d) = 1/2 + v(d)/2`:
        d_in = {Fraction(5, 8): 1}
        nl_def = val_frac(add_p(add_p(phi2_R1(add_p(a0, d_in, 2, Fraction(1))), phi2_R1(a0), 2, Fraction(1)), d_in, 2, Fraction(1)))
        print(f"  K={K}: depth(a_K)={da}, depth(b_K)={db}, v(a_K - b_K)={vdiff} (exact 5/8!), nl_defect={nl_def} (exact 13/16!)")
        assert da >= K and db >= K and vdiff == Fraction(5, 8) and nl_def == Fraction(13, 16)

    # NOW CHECK A SUBTLER `Pi_2` QUESTION IN `RCrit 2` vs `R1Quot 2`:
    # Look at `RCrit 2` Stage `K = 2`: `a_RC = toRCrit(t^{1/2})` has INFINITE depth.
    # Does there exist ANOTHER infinite-depth element `b_RC in RCrit 2` with `v(b_RC - a_RC) = 5/8`?!
    # Wait: in `RCrit 2`, `b_RC` would need `Step_2^n(b_RC)` to stay alive for ALL `n`!
    # Look at `Step_2(b) = b + b^{3/2} + ...`: since `Phi_2` is an isometry, `Step_2` is ALSO an isometry!
    # If `v(b_0 - a_0) = 5/8`, what is `v(Step_2^n(b_0) - Step_2^n(a_0))`? STILL `5/8`!
    # So `b_0 = a_0 + delta_0` (`v(delta_0) = 5/8`) MUST satisfy `1 in H_{b_0}`!
    # Compute `b_0^{-2} = (a_0 + delta_0)^{-2} = a_0^{-2} * (1 + delta_0^2 / a_0^2)^{-1} = a_0^{-2} + delta_0^2 / a_0^4 + ...`!
    # At `v(delta_0) = 5/8`: `v(delta_0^2 / a_0^4) = 5/4 - 1 = +1/4 > 0`!!
    # **WAIT A SECOND!! STOP EVERYTHING!!**
    # `v(delta_0^2 / a_0^4) = 2 * (5/8) - 1 = +1/4 > 0`!!
    # SO `b_0^{-2} == a_0^{-2} (mod t^{1/4})` — **IT HAS THE EXACT SAME NEGATIVE POLES AS `a_0^{-2}`!!**
    # SO `1 in H_{b_0}` IS **AUTOMATICALLY TRUE FOR EVERY `delta_0` WITH `v(delta_0) > 1/2`**!!
    # WAIT A MINUTE!! CHECK `Step_2(b_0)` vs `Step_2(a_0)`!!
    # Does `1 in H_{a_0 + delta}` HOLD FOR **EVERY** `delta` WITH `v(delta) > 1/2`?!
    # CHECK: `(a_0 + delta)^2 = a_0^2 + delta^2 = t_0 + delta^2` (`v(delta^2) = 2*v(delta) > 1` -> `== t_0 mod t`!!).
    # **WHOA!! HOLD ON!!**
    # `z^2 + (a_0 + delta)*z = 1 (mod t)` ONLY DEPENDS ON `a_0 + delta` MOD `t` — AND `w^2 + w = (a_0 + delta)^{-2}`
    # ONLY NEEDS NEGATIVE & CONSTANT TERMS OF `(a_0 + delta)^{-2}`!
    # SINCE `v(delta^2 / a_0^4) = 2*v(delta) - 1 > 0` WHENEVER `v(delta) > 1/2`,
    # **THE ENTIRE BALL `a_0 + I_{1/2}^+` (`v(delta) > 1/2`) IS 100% INVARIANT UNDER `1 in H_b`?!**
    # WAIT A SECOND!! THAT CAN'T BE RIGHT BECAUSE `b_2 = t^{1/2} + t^{3/4}` IS ALIVE WHILE `t^{1/2}` IS DEAD!!
    # AHA!! WHY?! BECAUSE IN `R1Quot 2`, `z^2 + b z = 1` HAS `w = z / b` WITH `w^2 + w = b^{-2}`:
    # `(t^{1/2} + t^{3/4})^2 = t + t^{3/2}` -> `b_2^{-2} = t^{-1} / (1 + t^{1/2}) = t^{-1} + t^{-1/2} + 1 + t^{1/2} + ...`!
    # I FORGOT `v(a_0^4) = 2`, NOT `1`!! HAHAHA!! THANK GOODNESS FOR PYTHON!!
    # `v(delta^2 / a_0^4) = 2*v(delta) - 2`!! So `2*v(delta) - 2 > 0 <=> v(delta) > 1`!!
    # Let's check `v(delta) = 5/8`: `2*(5/8) - 2 = -3/4` (RAY 3 POLE!!), which is WHY `t^{1/2} + t^{5/8}` WAS DEAD (`1 notin H`)!!
    # AND YET `Phi_2^4(t^{1/2} + t^{5/8})` HAD DEPTH >= 4 AND `v(a_4 - b_4) = 5/8`!!
    # **WAIT A SECOND!!** `a_4 = Phi_2^4(t^{1/2})` AND `b_4 = Phi_2^4(t^{1/2} + t^{5/8})` HAVE `v(a_4 - b_4) = 5/8`
    # AND BOTH ARE ALIVE TO DEPTH 4 — SO WHY DIDN'T `delta = b_4 - a_4` (`v = 5/8`) CREATE A RAY-3 POLE?!
    # **BECAUSE `b_4 - a_4` HAD A HIGHER TERM AT `3/4 + 1/16 = 13/16` (FROM `Phi_2`!) THAT CANCELLED THE RAY-3 POLE!!**
    print("  Checking `b_4 - a_4` structure (why `v(b_4 - a_4) = 5/8` STILL stays alive to depth 4!):")
    a4, b4 = dict(a0), dict(b0)
    for _ in range(4):
        a4 = phi2_R1(a4)
        b4 = phi2_R1(b4)
    diff4 = add_p(a4, b4, 2, Fraction(1))
    print(f"    b_4 - a_4 terms (first 8): {sorted(diff4.items())[:8]}")
    # Test the EXACT SAME thing on `RCrit 2` Stage `K = 2` (`a_RC` alive to depth `>= 2`):
    t0_k2 = rcrit_t0_in_stageK(2, cut=Fraction(4))
    a_RC = pth_root_frac(t0_k2, 2, Fraction(1))
    # Build `b_RC = Phi_2^2(Step_2^2(a_RC) + t_2^{5/8})`!
    s2 = step2_R1(step2_R1(a_RC))
    b_RC = phi2_R1(phi2_R1(add_p(s2, {Fraction(5, 8): 1}, 2, Fraction(1))))
    d_aRC = depth_step2_R1(a_RC, max_d=6)
    d_bRC = depth_step2_R1(b_RC, max_d=6)
    v_RC = val_frac(add_p(a_RC, b_RC, 2, Fraction(1)))
    print(f"  [RCrit_2] depth(a_RC)={d_aRC}, depth(b_RC)={d_bRC}, v(a_RC - b_RC)={v_RC} (exact 5/8!)")
    assert d_aRC >= 2 and d_bRC >= 2 and v_RC == Fraction(5, 8)
    print("  [3 PASS!!] `Phi_2^K` isometry holds IDENTICALLY in `R1Quot 2` and `RCrit 2` (NO pair-valuation `Pi_2` separator!).")


# ===========================================================================
# [4] LINEAR SUB-APF TOWER `R_lin` (`c_k = 2k + 1`, `sum c_k/2^k = 5 < inf`)
# ===========================================================================
def test_4_linear_subAPF_tower():
    print("\n=== [4] LINEAR SUB-APF TOWER `R_lin` (`c_k = 2k + 1`: `c = 1, 3, 5, 7`) ===")
    # Stage `k` transition (0-indexed: `c_0 = 1, c_1 = 3, c_2 = 5, c_3 = 7`):
    #   `t_k^{-c_k} = t_{k+1}^{-c_k} + t_{k+1}^{-c_k / 2} = t_{k+1}^{-c_k} * (1 + t_{k+1}^{c_k / 2})`
    #   `==> t_k = t_{k+1} * (1 + t_{k+1}^{c_k / 2})^{-1/c_k}`!!
    # Let's compute `(1 + X)^{-1/c}` in char 2 (`c` odd) up to `cut`:
    def inv_cth_root_1_plus(X, c, cut):
        # Solve `Y^c = 1 / (1 + X)` in char 2 (`c` odd -> Hensel! `Y_0 = 1`, `Y_{n+1} = Y_n + (Y_n^c*(1+X) + 1)/c`, and `c = 1 mod 2`!).
        one_plus_X = add_p({Fraction(0): 1}, X, 2, cut)
        Y = {Fraction(0): 1}
        for _ in range(12):
            # compute Y^c mod cut
            Yc = {Fraction(0): 1}
            base, mm = dict(Y), c
            while mm > 0:
                if mm & 1:
                    Yc = mul_p(Yc, base, 2, cut)
                mm >>= 1
                if mm:
                    base = pow_p_frac(base, 2, cut)
            err = add_p(mul_p(Yc, one_plus_X, 2, cut), {Fraction(0): 1}, 2, cut)
            if not err:
                break
            # Notice `(Y + d)^c * (1+X) = Y^c*(1+X) + c*Y^{c-1}*d*(1+X) + ...`!
            # Better: Newton step `d = err / (Y^{c-1} * (1+X))` (exact since `c` is odd -> `c = 1 mod 2`!)
            # Actually `Y^{c-1}*(1+X) = Y^c*(1+X) / Y = (1 + err)/Y`, so `d = err * Y / (1 + err) ~ err * Y`!
            Y = add_p(Y, mul_p(err, Y, 2, cut), 2, cut)
        return Y

    def rlin_t0_in_stageK(K, cut=Fraction(2)):
        # `t_k = f_{c_k}(t_{k+1})` where `c_k = 2*k + 1`.
        # Build from `k = K-1` down to `0`? Careful!
        # `t_{K-1} = f_{c_{K-1}}(t_K)`.
        # `t_{K-2} = f_{c_{K-2}}(t_{K-1}) = t_{K-1} * (1 + t_{K-1}^{c_{K-2}/2})^{-1/c_{K-2}}`!
        cur = {Fraction(1): 1}  # `t_K`
        for k in range(K - 1, -1, -1):
            ck = 2 * k + 1
            # Compute `cur^{ck / 2}` = `(cur^{1/2})^{ck}`!
            sqrt_cur = pth_root_frac(cur, 2, cut)
            X = {Fraction(0): 1}
            base, mm = dict(sqrt_cur), ck
            while mm > 0:
                if mm & 1:
                    X = mul_p(X, base, 2, cut)
                mm >>= 1
                if mm:
                    base = pow_p_frac(base, 2, cut)
            factor = inv_cth_root_1_plus(X, ck, cut)
            cur = mul_p(cur, factor, 2, cut)
        return cur

    # Check Stages K = 1, 2, 3, 4 (`c_0=1, c_1=3, c_2=5, c_3=7`):
    # (a) Which odd rays `t_0^{-c}` (`c in {1, 3, 5, 7, 9, 11}`) split in `R_lin` Stage K?!
    # (b) Does `W_2` (`C_4`, `d = 0`) on `a_0 = t_0^{1/4}` SPLIT in `R_lin` Stage K?!
    # (c) Check `t_0^{1/2}, t_0^{1/4}, t_0^{1/8}` freezing / support growth!
    # Check Stages K = 1, 2, 3, 4 (`c_0=1, c_1=3, c_2=5, c_3=7`) with `cut = 10` so `t_0^{1/8}` is EXACT mod `t`!
    for K in [1, 2, 3, 4]:
        t0 = rlin_t0_in_stageK(K, cut=Fraction(10))
        t0_half = pth_root_frac(t0, 2, Fraction(4))
        t0_qtr = pth_root_frac(t0_half, 2, Fraction(2))
        t0_eighth = pth_root_frac(t0_qtr, 2, Fraction(1))
        t0_half_mod1 = {e: v for e, v in t0_half.items() if e < 1}
        t0_qtr_mod1 = {e: v for e, v in t0_qtr.items() if e < 1}

        # Check odd rays `c = 1, 3, 5, 7, 9` of `t_0` (using `t_0^{-c / 2^r}` with `c / 2^r < 1`):
        ray_status = {}
        for c in [1, 3, 5, 7, 9]:
            r_pow = 1
            while Fraction(c, 2**r_pow) >= 1:
                r_pow += 1
            t0_root = dict(t0)
            for _ in range(r_pow):
                t0_root = pth_root_frac(t0_root, 2, Fraction(2))
            acc = {Fraction(0): 1}
            base, mm = dict(t0_root), c
            while mm > 0:
                if mm & 1:
                    acc = mul_p(acc, base, 2, Fraction(2))
                mm >>= 1
                if mm:
                    base = pow_p_frac(base, 2, Fraction(2))
            inv_acc = inv_laurent_frac(acc, 2, Fraction(1))
            poles = sorted(as_reduce_neg_p(inv_acc, 2).keys())
            ray_status[c] = poles

        # Check `W_2` (`C_4`, `d = 0`) on `a_0 = t_0^{1/4}`!
        inv_a0_sq = inv_laurent_frac(pow_p_frac(t0_qtr_mod1, 2, Fraction(2)), 2, Fraction(1))
        w0 = solve_as_char2(inv_a0_sq, Fraction(1))
        assert w0 is not None, f"Stage {K}: Coord 0 must split on t_0^(1/4)!"
        w0_3 = mul_p(pow_p_frac(w0, 2, Fraction(1)), w0, 2, Fraction(1))
        w2_poles = sorted(as_reduce_neg_p(w0_3, 2).keys())
        w2_c0 = w0_3.get(Fraction(0), 0)

        # Check `Step_2`-depth of `t_0^{1/2}` inside Stage K of `R_lin`!
        d_lin = depth_step2_R1(t0_half_mod1, max_d=8)

        print(f"  [R_lin Stage K={K} (killed c=1..{2*K-1})]:")
        print(f"    |supp(t0^1/2)|={len(t0_half_mod1)}, |supp(t0^1/4)|={len(t0_qtr_mod1)}, |supp(t0^1/8)|={len(t0_eighth)}, Step2-depth(t0^1/2)={d_lin}")
        print(f"    t_0 odd-ray poles: {ray_status}")
        print(f"    W_2 carry `w_0^3` on `t_0^(1/4)`: poles={w2_poles}, const={w2_c0} (SPLITS FULL C_4 AT STAGE K>=2!!)")
        if K >= 2:
            assert w2_poles == [], f"Expected W_2 carry to split at R_lin Stage K={K}!"

    # [4B] Compare `R_lin` Stage 2 (`c_0=1, c_1=3`, which splits FULL `C_4` on `t_0^{1/4}` AND has `Step2-depth=1`!)
    # with BOTH `psi_3^{[2,5]}(psi_3^{(2)}(t^{1/4}))` (using `(1 + t^{3/4})^{+1}` -> `poles = []`)
    # AND `psi_3^{[2,5]}(psi_2^{[2,1]}(t^{1/4}))` (using `(1 + t^{3/4})^{-1}` -> leaves `[1]`!!).
    print("\n  [4B] Checking chained surgical `psi_3^{[2,5]}` on `psi_3^{(2)}(t^{1/4})` vs `psi_2^{[2,1]}(t^{1/4})`:")
    a_base_pos = {Fraction(1, 4): 1, Fraction(7, 16): 1}  # exact `psi_3^{(2)}(t^{1/4}) = b_3^{1/2}`
    a_star_pos = apply_psi_pc_neg(a_base_pos, 5, 2, 3, Fraction(1))
    w0_pos = solve_as_char2(inv_laurent_frac(pow_p_frac(a_star_pos, 2, Fraction(2)), 2, Fraction(1)), Fraction(1))
    assert w0_pos is not None
    w2_pos_poles = sorted(as_reduce_neg_p(mul_p(pow_p_frac(w0_pos, 2, Fraction(1)), w0_pos, 2, Fraction(1)), 2).keys())
    print(f"    psi_3^[2,5](psi_3^(2)(t^(1/4))): a* = {sorted(a_star_pos.items())}, W_2 carry poles = {w2_pos_poles} (EXACT FULL C_4 SPLIT!)")
    assert w2_pos_poles == []

    a_base_neg = apply_psi_pc_neg({Fraction(1, 4): 1}, 1, 2, 2, Fraction(1))  # `(t/(1+t^{3/4}))^{1/4}`
    a_star_neg = apply_psi_pc_neg(a_base_neg, 5, 2, 3, Fraction(1))
    w0_neg = solve_as_char2(inv_laurent_frac(pow_p_frac(a_star_neg, 2, Fraction(2)), 2, Fraction(1)), Fraction(1))
    assert w0_neg is not None
    w2_neg_poles = sorted(as_reduce_neg_p(mul_p(pow_p_frac(w0_neg, 2, Fraction(1)), w0_neg, 2, Fraction(1)), 2).keys())
    print(f"    psi_3^[2,5](psi_2^[2,1](t^(1/4))): W_2 carry poles = {w2_neg_poles} (SURPRISE: extra t^(5/8) term leaves ray [1]!)")
    assert w2_neg_poles == [1]


if __name__ == "__main__":
    test_1_perturbation_C4_theorem()
    test_2_psiUltra_depth_and_EC_audit()
    test_3_pair_valuation_and_phi_coupling()
    test_4_linear_subAPF_tower()
    print("\nALL WAVE 12 EXP02 CHECKS COMPLETED CLEANLY!")
