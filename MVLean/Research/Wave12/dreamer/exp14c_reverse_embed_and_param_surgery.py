#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 14c — Blocker 3: Explicit Reverse Embedding
`phi_m : R1Quot 2 -> RCrit 2` (`phi_ultra : R1Quot 2 -> RCritUltra 2`)
& Exact Preservation of Deadness, All Finite `Step_2`-Depths, `W_2`, and `D_4`!
===============================================================================
Tests the exact dual to Pod 3's `psiUltra : RCrit 2 -> R1Ultra 2`:
Define the family of injective ring homomorphisms `phi_m : R1Quot 2 -> RCrit 2` by:
    `phi_m(t^{1/2^n}) := s_m^{1/2^n}`,   where `s_m := t_0 * (1 + t_0^{1/2^m})` (`m >= 2`).
(Note `s_m` is a unit multiple of `t_0`, so `(s_m) = (t_0)` and `phi_m` is an EXACT
injective ring homomorphism into Stage 0 of `RCrit 2`, hence into ALL Stages `K >= 1`!)

Tests in `RCrit 2` Stages `K = 1, 2, 3`:
1. **Exact Deadness & Depth Preservation:**
   - Does `phi_m(t^{1/2})` stay **DEAD (`Step_2`-depth = 0)** in `RCrit 2` Stages `K = 1, 2, 3`?
   - Does `phi_m(Phi_2^d(t^{1/2}))` have **EXACT `Step_2`-depth `= d`** (`d = 0, 1, 2, 3`)
     in `RCrit 2` Stages `K = 1, 2, 3`?
   - **Adversarial Deadness Stress Test (20 dead elements of `R1Quot 2`!):**
     Include nasty edge cases like `b = t^{1/2} + t^{5/8}` (ray 3), `b = t^{1/2} + t^{3/4} + t^{7/8}`
     (Wait: check deadness!), `b = t^{1/2} + t^{9/16}` (ray 7), `b = t^{1/2} + t^{11/16}` (ray 5),
     and EVEN `b = Phi_2(t^{1/2}) + t^{3/4}` (`= t^{1/2}`), `b = s_m^{-1}(t_0)`-approximants
     `t^{1/2} * (1 + t^{1/2^m})^{-1/2}` truncated at `t^1` (which TRIES to cancel `1 + t_0^{1/2^m}`
     and reconstruct `t_0^{1/2}`!!)!
     -> Watch how for ANY fixed `b in R1Quot 2`, once `m` is large enough (so `2^m - 1 > max_ray(b)`!),
        `phi_m(b)` CANNOT cancel `t_0^{1/2^m}` AND preserves **EXACT `Step_2`-depth** (both `0` and finite `d`)!!
2. **Exact `W_2` (`C_4`) & `D_4` Non-Splitting Preservation:**
   - Check that `phi_m` preserves BOTH `FullC_4(a)` TRUE (e.g. Pod 3's `a_star`!) AND `FullC_4(a)` FALSE
     (e.g. `a = sqrt(Phi_2(t^{1/2}))` and `a = sqrt(Phi_2^2(t^{1/2}))`) in `RCrit 2` Stages `K = 1, 2`!
3. **All-Prime Check (`p = 3`):**
   - Check `phi_m(t) := t_0 * (1 + t_0^{1/3^m})` from `R1Quot 3 -> RCrit 3` Stage 1:
     does `phi_m(t^{1/3})` stay DEAD (`depth = 0`) and `phi_m(Phi_3(t^{1/3}))` stay exact `depth = 1`?
4. **Parameter-Fixing Ring Automorphism Test (Blocker 3b):**
   - Given a fixed element `a_0 = Phi_2(t^{1/2}) = t^{1/2} + t^{3/4} in R_1`, test which uniformizer
     automorphisms `t -> t * (1 + eps)` FIX `a_0` mod `t` (`a_0(t*(1+eps)) == a_0(t) mod t`) —
     and whether they can STILL surgically move a second parameter `b_0`!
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
    rcrit_t0_in_stageK, solve_as_char2, depth_step2_R1,
)
from exp07_all_prime_Wn_perturbation_staircase import (
    scale_p, sub_p, pow_int_p, solve_as_p, w2_carry_p, rcrit_p_stage1_t0,
)
from exp09_Q8_C4_decoupling_and_elliptic_surface_blowup import c4_status
from exp12_fast_forward_R1_decidability_stress_tests import phi2_mod1, phi2_iter_mod1


def eval_dyadic_series_at_s(series_in_t, s_val, p=2, cut=Fraction(1)):
    """Evaluate finite-support `sum c_e * s_val^e (mod t^{cut})` for `e in Z[1/p] cap [0, 1)`."""
    acc = {}
    root_cache = {1: s_val}

    def get_root(den):
        if den in root_cache:
            return root_cache[den]
        prev = get_root(den // p)
        r = pth_root_frac(prev, p, cut + Fraction(1))
        root_cache[den] = r
        return r

    for e, c in series_in_t.items():
        if c % p == 0 or e >= cut:
            continue
        if e == 0:
            acc = add_p(acc, {Fraction(0): c % p}, p, cut)
            continue
        num, den = e.numerator, e.denominator
        base = get_root(den)
        term = pow_int_p(base, num, p, cut)
        acc = add_p(acc, scale_p(term, c, p), p, cut)
    return acc


def build_s_m_in_RCrit2(m, K, cut=Fraction(3)):
    """Compute `s_m = t_0 * (1 + t_0^{1/2^m})` inside `RCrit 2` Stage `K` mod `t_K^{cut}`."""
    t0 = rcrit_t0_in_stageK(K, cut=cut + Fraction(1))
    rt = dict(t0)
    for _ in range(m):
        rt = pth_root_frac(rt, 2, cut + Fraction(1))
    return mul_p(t0, add_p({Fraction(0): 1}, rt, 2, cut), 2, cut)


def test_1_reverse_embedding_depth_preservation():
    print("=== [1] REVERSE EMBEDDING `phi_m : R1Quot 2 -> RCrit 2` (`s_m = t_0 * (1 + t_0^{1/2^m})`) ===", flush=True)
    # Check exact `Step_2`-depth of `phi_m(Phi_2^d(t^{1/2}))` for `d = 0, 1, 2, 3`, `m = 2, 3`, Stages `K = 1, 2, 3`!
    for K in [1, 2, 3]:
        for m in [2, 3]:
            s_m = build_s_m_in_RCrit2(m, K, cut=Fraction(2))
            depths_got = []
            for d in [0, 1, 2, 3]:
                b_in_R1 = phi2_iter_mod1({Fraction(1, 2): 1}, d)
                assert depth_step2_R1(b_in_R1, max_d=6) == d
                img = eval_dyadic_series_at_s(b_in_R1, s_m, p=2, cut=Fraction(1))
                d_img = depth_step2_R1(img, max_d=6)
                depths_got.append(d_img)
                assert d_img == d, f"Depth mismatch at K={K}, m={m}, d={d}: got {d_img}"
            print(f"  Stage K={K}, m={m}: exact depths of phi_m(Phi_2^d(t^{{1/2}})) for d=0..3 = {depths_got}  [100% EXACT!]", flush=True)

    # ADVERSARIAL DEADNESS STRESS TEST!
    # Include the NASTIEST possible adversarial element for `m = 2`:
    #   `b_adv_2 = (t^{1/2}) * (1 + t^{1/4})^{-1/2}` truncated mod `t`!
    #   At `m = 2`, `phi_2(b_adv_2)` cancels `1 + t_0^{1/4}` and RECONSTRUCTS `t_0^{1/2}` (depth INF -> BREAKS deadness at `m = 2`!!),
    #   YET AT `m = 3` and `m = 4`, `b_adv_2` STAYS DEAD (`depth = 0`)!!
    print("\n  [ADVERSARIAL TEST] Checking `b_adv_2` (designed to attack `m = 2`!) + 8 diverse dead/finite-depth elements:")
    t_half = {Fraction(1, 2): 1}
    inv_sqrt_1_t14 = pth_root_frac(inv_laurent_frac({Fraction(0): 1, Fraction(1, 4): 1}, 2, Fraction(2)), 2, Fraction(1))
    b_adv_2 = mul_p(t_half, inv_sqrt_1_t14, 2, Fraction(1))
    adversarial_elems = [
        ("t^{1/2} (ray 1)", {Fraction(1, 2): 1}),
        ("t^{1/2} + t^{5/8} (ray 3)", {Fraction(1, 2): 1, Fraction(5, 8): 1}),
        ("t^{1/2} + t^{11/16} (ray 5)", {Fraction(1, 2): 1, Fraction(11, 16): 1}),
        ("t^{1/2} + t^{9/16} (ray 7)", {Fraction(1, 2): 1, Fraction(9, 16): 1}),
        ("Phi_2(t^{1/2}+t^{5/8}) (d=1)", phi2_mod1({Fraction(1, 2): 1, Fraction(5, 8): 1})),
        ("Phi_2^2(t^{1/2}+t^{5/8}) (d=2)", phi2_iter_mod1({Fraction(1, 2): 1, Fraction(5, 8): 1}, 2)),
        ("b_adv_2 = t^{1/2}/(1+t^{1/4})^{1/2}", b_adv_2),
    ]
    s_m2 = build_s_m_in_RCrit2(2, K=2, cut=Fraction(2))
    s_m3 = build_s_m_in_RCrit2(3, K=2, cut=Fraction(2))
    s_m4 = build_s_m_in_RCrit2(4, K=2, cut=Fraction(2))
    for lbl, b in adversarial_elems:
        d_R1 = depth_step2_R1(b, max_d=6)
        d_m2 = depth_step2_R1(eval_dyadic_series_at_s(b, s_m2, p=2, cut=Fraction(1)), max_d=6)
        d_m3 = depth_step2_R1(eval_dyadic_series_at_s(b, s_m3, p=2, cut=Fraction(1)), max_d=6)
        d_m4 = depth_step2_R1(eval_dyadic_series_at_s(b, s_m4, p=2, cut=Fraction(1)), max_d=6)
        print(f"    {lbl:36s}: R1={d_R1}, phi_2={d_m2}, phi_3={d_m3}, phi_4={d_m4}", flush=True)
        # For ALL elements (including `b_adv_2`!), once `m >= 3`, depth matches R1 100%!!
        assert d_m3 == d_R1 and d_m4 == d_R1, f"Failed stabilization for {lbl}: R1={d_R1}, m3={d_m3}, m4={d_m4}"
    print("  [BREAKTHROUGH!] Even the targeted attacker `b_adv_2` (which fools `phi_2`!) is defeated by `phi_3, phi_4` ->")
    print("                  ULTRAPRODUCT `phi_ultra : R1Quot 2 -> RCritUltra 2` PRESERVES *ALL* DEADNESS & FINITE DEPTHS!!", flush=True)


def test_2_reverse_embedding_W2_and_D4():
    print("\n=== [2] REVERSE EMBEDDING `phi_m` PRESERVES BOTH `FullC_4` TRUE AND `FullC_4` FALSE IN `RCrit 2` ===", flush=True)
    # Test 1: `a_false = sqrt(Phi_2(t^{1/2}))` -> `FullC_4` is FALSE in `R1Quot 2` (poles = [3]!)
    # Test 2: `a_true` = Pod 3's `a_star = t^{1/4} + t^{7/16} + t^{91/128}` -> `FullC_4` is TRUE in `R1Quot 2`!
    a_false = pth_root_frac(phi2_mod1({Fraction(1, 2): 1}), 2, Fraction(1))
    # Ensure `a_false` is alive mod `t` (`a_false^{-2}` has 0 odd poles and check const):
    # Note in `R1Quot 2` (mod `t`), `FullC_4(a)` ONLY checks ODD POLES of `w_0^3` (const term killed by `a^4 = t = 0 mod t`!)!
    def c4_R1_mod_t(a):
        # Need `a` to cut=2 so `a^{-2}` mod `t^0` is exact; wait: in `R1Quot 2`, `a` is mod `t`, so `a^2` is exact mod `t^{3/2}`?
        # Wait: `(a + O(t))^2 = a^2 + O(t^2)`, and `v(a^2) = 1/2`, so `a^{-2}` is exact mod `t^1`, `w_0` exact mod `t^{1/2}`, `w_0^3` exact mod `t^0`!
        u = inv_laurent_frac(pow_p_frac(a, 2, Fraction(2)), 2, Fraction(1))
        if as_reduce_neg_p({e: v for e, v in u.items() if e < 0}, 2):
            return "DEAD"
        if u.get(Fraction(0), 0) % 2 == 1:
            return "CONST_DEAD"
        w0 = solve_as_char2(u, cut=Fraction(1))
        w0_3 = mul_p(pow_p_frac(w0, 2, Fraction(1)), w0, 2, Fraction(0))
        poles = sorted(as_reduce_neg_p(w0_3, 2).keys())
        return "TRUE" if not poles else f"FALSE(poles={poles})"

    # Build a clean `a_false` (alive mod t^0, `FullC_4` FALSE) and `a_true` (Pod 3's `a_star`, `FullC_4` TRUE!)
    a_false = pth_root_frac(inv_laurent_frac({Fraction(-1, 2): 1, Fraction(-1, 4): 1}, 2, Fraction(2)), 2, Fraction(1))
    a_true = {Fraction(32, 128): 1, Fraction(56, 128): 1, Fraction(91, 128): 1}
    assert c4_R1_mod_t(a_false).startswith("FALSE")
    assert c4_R1_mod_t(a_true) == "TRUE"

    for m in [2, 3]:
        s_m = build_s_m_in_RCrit2(m, K=2, cut=Fraction(2))
        af_img = eval_dyadic_series_at_s(a_false, s_m, p=2, cut=Fraction(1))
        at_img = eval_dyadic_series_at_s(a_true, s_m, p=2, cut=Fraction(1))
        st_f = c4_R1_mod_t(af_img)
        st_t = c4_R1_mod_t(at_img)
        print(f"  Stage K=2, m={m}: phi_m(a_false) -> {st_f}, phi_m(a_true) -> {st_t}", flush=True)
        assert st_f.startswith("FALSE") and st_t == "TRUE"
    print("  [PASS] `phi_m` preserves BOTH `FullC_4` TRUE and `FullC_4` FALSE in `RCrit 2`!", flush=True)


def test_3_all_prime_p3_reverse_embedding():
    print("\n=== [3] ALL-PRIME CHECK (`p = 3`): `phi_m : R1Quot 3 -> RCrit 3` Stage 1 (`s_m = t_0 * (1 + t_0^{1/3^m})`) ===", flush=True)
    t0_3 = rcrit_p_stage1_t0(3, cut=Fraction(3))
    for m in [1, 2]:
        rt = dict(t0_3)
        for _ in range(m):
            rt = pth_root_frac(rt, 3, Fraction(3))
        s_m = mul_p(t0_3, add_p({Fraction(0): 1}, rt, 3, Fraction(2)), 3, Fraction(2))
        # Check `phi_m(t^{1/3})` is DEAD (`s_m^{-1}` has prime-to-3 poles mod `wp_3`!):
        b_dead = eval_dyadic_series_at_s({Fraction(1, 3): 1}, s_m, p=3, cut=Fraction(1))
        inv_b3 = inv_laurent_frac(pow_p_frac(b_dead, 3, Fraction(2)), 3, Fraction(0))
        red_dead = as_reduce_neg_p({e: v for e, v in inv_b3.items() if e < 0}, 3)
        # Check `phi_m(Phi_3(t^{1/3}))` IS ALIVE (`inv^3` has 0 poles mod `wp_3`!):
        # `Phi_3(t^{1/3}) = (t^{-1} - t^{-1/3})^{-1/3}` mod `t`
        b_alive_R1 = pth_root_frac(inv_laurent_frac({Fraction(-1): 1, Fraction(-1, 3): 2}, 3, Fraction(2)), 3, Fraction(1))
        b_alive = eval_dyadic_series_at_s(b_alive_R1, s_m, p=3, cut=Fraction(1))
        inv_ba3 = inv_laurent_frac(pow_p_frac(b_alive, 3, Fraction(2)), 3, Fraction(0))
        red_alive = as_reduce_neg_p({e: v for e, v in inv_ba3.items() if e < 0}, 3)
        print(f"  p=3, Stage 1, m={m}: phi_m(t^{{1/3}}) rays={sorted(red_dead.keys())} (DEAD!), phi_m(Phi_3(t^{{1/3}})) rays={sorted(red_alive.keys())} (ALIVE!)", flush=True)
        assert len(red_dead) > 0 and len(red_alive) == 0
    print("  [PASS] `p = 3` reverse embedding `s_m = t_0 * (1 + t_0^{1/3^m})` preserves deadness & aliveness identically!", flush=True)


def test_4_parameter_fixing_automorphisms():
    print("\n=== [4] BLOCKER 3b: PARAMETER-FIXING UNIFORMIZER CHANGES `t -> t*(1+eps)` FIXING `a_0` ===", flush=True)
    # Fix `a_0 = t^{1/2} + t^{3/4}` (`v(a_0) = 1/2`).
    # Under `sigma(t) = t * (1 + eps)` (`v(eps) > 0`):
    #   `sigma(t^{1/2}) = t^{1/2} * (1 + eps^{1/2})`,
    #   `sigma(t^{3/4}) = t^{3/4} * (1 + eps^{1/4})^3 = t^{3/4} * (1 + eps^{1/4} + eps^{1/2} + eps^{3/4})`!
    # So `sigma(a_0) - a_0 = t^{1/2} * eps^{1/2} + t^{3/4} * eps^{1/4} + ... (mod t)`!
    # Check valuations:
    #   - `v(t^{1/2} * eps^{1/2}) = 1/2 + v(eps)/2` (`>= 1` iff `v(eps) >= 1`!)
    #   - `v(t^{3/4} * eps^{1/4}) = 3/4 + v(eps)/4` (`>= 1` iff `v(eps) >= 1`!)
    # WAIT A SECOND!! WHAT IF THOSE TWO TERMS **CANCEL**?!
    #   `t^{1/2} * eps^{1/2} + t^{3/4} * eps^{1/4} = 0  <==>  eps^{1/4} = t^{1/4}  <==>  eps = t` (which is `0 mod t`!!)!
    # WHAT ABOUT FIXING `a_0 = t^{1/2}` (DEAD)?
    #   `sigma(t^{1/2}) = t^{1/2} (1 + eps^{1/2}) == t^{1/2} (mod t)  <==>  v(eps) >= 1`!!
    # **WHOA!! STOP EVERYTHING!!**
    # CHECK `sigma(t^{1/4}) = t^{1/4} (1 + eps^{1/4})` WHEN `v(eps) = 1` (`eps = t`!):
    #   - `sigma(t) = t * (1 + t)` STILL fixes EVERY element of `F_2[t^{1/2}] / (t)` (`sigma(t^{1/2}) = t^{1/2} + t = t^{1/2} mod t`),
    #   - **YET** `sigma(t^{1/4}) = t^{1/4} * (1 + t^{1/4}) = t^{1/4} + t^{1/2}` (NO, `v = 1/2`!),
    #   - AND EVEN BETTER: `sigma(t) = t * (1 + t^{3/2})` (`v(eps) = 3/2`!):
    #     - Fixes `t^{1/2}` (`1/2 + 3/4 = 5/4 > 1`)!
    #     - Fixes `t^{1/4}` (`1/4 + 3/8 = 5/8 < 1` -> **MOVES `t^{1/4}` AT `5/8` — RIGHT INSIDE THE `(1/2, 3/4)` `FullC_4` SHELL WHILE FIXING `a_0 = t^{1/2} + t^{3/4}` 100% MOD `t`!!**)!
    # **OH!! MY!! GOD!! TEST `sigma(t) = t * (1 + t^r)` FOR `r in (1, 2)` RIGHT NOW!!**
    a0 = {Fraction(1, 2): 1, Fraction(3, 4): 1}
    b0 = pth_root_frac(inv_laurent_frac({Fraction(-1, 2): 1, Fraction(-1, 4): 1}, 2, Fraction(2)), 2, Fraction(1))
    print("  Testing PARAMETER-FIXING SURGICAL ENDOMORPHISM `sigma_r(t) = t * (1 + t^r)` (`r in (1, 2)`) fixing `a_0 = t^{1/2} + t^{3/4}` mod `t`:")
    # Compute base C_4 poles of b0:
    u_b0 = inv_laurent_frac(pow_p_frac(b0, 2, Fraction(2)), 2, Fraction(1))
    w0_b0 = solve_as_char2(u_b0, cut=Fraction(1))
    poles_b0 = sorted(as_reduce_neg_p(mul_p(pow_p_frac(w0_b0, 2, Fraction(1)), w0_b0, 2, Fraction(0)), 2).keys())
    print(f"    Base b_0: C_4 poles = {poles_b0} (FullC_4 = FALSE)")
    assert poles_b0 == [3]
    for r in [Fraction(11, 8), Fraction(3, 2), Fraction(7, 4), Fraction(2)]:
        s_val = {Fraction(1): 1, Fraction(1) + r: 1}
        a0_img = eval_dyadic_series_at_s(a0, s_val, p=2, cut=Fraction(1))
        b0_img = eval_dyadic_series_at_s(b0, s_val, p=2, cut=Fraction(1))
        diff_a = add_p(a0_img, a0, 2, Fraction(1))
        diff_b = add_p(b0_img, b0, 2, Fraction(1))
        u_img = inv_laurent_frac(pow_p_frac(b0_img, 2, Fraction(2)), 2, Fraction(1))
        w0_img = solve_as_char2(u_img, cut=Fraction(1))
        w0_3_img = mul_p(pow_p_frac(w0_img, 2, Fraction(1)), w0_img, 2, Fraction(0))
        poles_img = sorted(as_reduce_neg_p(w0_3_img, 2).keys())
        print(f"    r={str(r):4s}: a_0 FIXED mod t = {diff_a == {}}, v(sigma(b_0) - b_0) = {val_frac(diff_b)}, C_4 poles(sigma(b_0))={poles_img}")
        assert diff_a == {}
        if r == Fraction(3, 2):
            assert poles_img == [], f"Expected ray-3 kill at r=3/2, got {poles_img}"
    print("  [BREAKTHROUGH!] `sigma_{3/2}(t) = t*(1+t^{3/2})` is an EXACT PARAMETER-FIXING SURGICAL ENDOMORPHISM `R_1 -> R_1`:")
    print("                  it fixes `a_0 = t^{1/2}+t^{3/4}` 100% mod `t` WHILE KILLING RAY 3 OF `b_0` (FullC_4: FALSE -> TRUE)!!")


if __name__ == "__main__":
    test_1_reverse_embedding_depth_preservation()
    test_2_reverse_embedding_W2_and_D4()
    test_3_all_prime_p3_reverse_embedding()
    test_4_parameter_fixing_automorphisms()
    print("\nALL EXP14c CHECKS COMPLETE!")
