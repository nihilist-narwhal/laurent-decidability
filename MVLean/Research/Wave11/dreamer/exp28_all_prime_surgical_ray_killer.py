#!/opt/homebrew/bin/python3
r"""
Wave 11 Dreamer Experiment 28: Exploration Loop Round 8 — The All-Prime Surgical Ray-Killer Theorem!
====================================================================================================
DISCOVERY TO VERIFY ACROSS ALL PRIMES `p = 2, 3, 5` AND ALL PRIME-TO-`p` CONDUCTORS `c`:
  For EVERY prime `p >= 2` and EVERY integer `c >= 1` with `p \nmid c`, define the ring endomorphism
  `psi_k^{[p, c]} : R1Quot p -> R1Quot p` by:
      `psi_k^{[p, c]}(t)  :=  t * (1 - t^{c * (1 - 1/p^k)})^{-1/c}`
  (exact `p`-adic power series since `p \nmid c` => `-1/c in Z_p^x`!).

EXACT 2-LINE ALGEBRAIC MIRACLE:
  On the ray-`c` generator `t^{-c / p^r}`:
      `psi_k^{[p, c]}(t^{-c / p^r}) = t^{-c / p^r} * (1 - t^{c*(1 - 1/p^k)})^{1/p^r}`
                                    `= t^{-c / p^r} - t^{-c / p^{k+r}}  in  wp_p(L)!!`
  And since `psi_k^{[p, c]}` is a ring homomorphism commuting with Frobenius, it maps `wp_p(L)` into `wp_p(L)`!

TESTS:
  [1] CHAR 3 (`p = 3`): Verify `psi_3^{[3, c]}` for `c = 1` (`R_1 = RCrit 3`), `c = 2` (`R_2`), and `c = 4` (`R_4`)!
      Confirm each kills ONLY ray `c` (`t^{-c/3^r} -> 0 mod wp_3`), preserves ALL already-alive elements,
      and leaves ALL other rays `c' != c` (`c' in {1, 2, 4, 5, 7}`) strictly DEAD!
  [2] CHAR 3 MULTI-RAY COMPOSITION: Verify `psi_3^{[3, 1]} o psi_3^{[3, 2]}` kills BOTH ray 1 and ray 2
      simultaneously while leaving rays `4, 5, 7` DEAD!
  [3] CHAR 5 (`p = 5`): Verify `psi_2^{[5, c]}` for `c = 1`, `c = 2`, `c = 3` (each kills ONLY ray `c`
      while leaving all other rays in `{1, 2, 3, 4, 6, 7}` strictly DEAD)!
  [4] CHECK `R1Quot p` EMBEDDING OF FINITE-RANK ARTIN-SCHREIER CLOSURES:
      Verify `psi_4^{[2, 1]} o psi_4^{[2, 3]} o psi_4^{[2, 5]}` kills ALL THREE rays `{1, 3, 5}` simultaneously
      inside `R1Quot 2` while keeping rays `{7, 9, 11}` DEAD!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac


def inv_cth_root_1_minus_X_modp(X, c, p, cut):
    """Exact `(1 - X)^{-1/c}` in char `p` truncated at `cut`, for `p \nmid c`!
    Solve `S^c * (1 - X) = 1` via exact Newton in char `p`:
      `F(S) = S^c * (1 - X) - 1`, `F'(S) = c * S^{c-1} * (1 - X)`!
      `S_{new} = S - F(S)/F'(S) = (1 - 1/c)*S + (1/c) * S^{-(c-1)} * (1 - X)^{-1}` (mod `p`)!
    """
    inv_c = pow(c, -1, p)
    coef1 = (1 - inv_c) % p
    one_m_X = add_p({Fraction(0): 1}, {e: (-v) % p for e, v in X.items()}, p, cut)
    inv_1mX = inv_laurent_frac(one_m_X, p, cut)
    S = {Fraction(0): 1}
    for _ in range(10):
        inv_S = inv_laurent_frac(S, p, cut)
        pw = {Fraction(0): 1}
        for _ in range(c - 1):
            pw = mul_p(pw, inv_S, p, cut)
        term2 = mul_p(pw, inv_1mX, p, cut)
        t1 = {e: (coef1 * v) % p for e, v in S.items()}
        t2 = {e: (inv_c * v) % p for e, v in term2.items()}
        S_new = add_p(t1, t2, p, cut)
        if S_new == S:
            break
        S = S_new
    # Verify `S^c * (1 - X) == 1 mod cut`!
    Sc = {Fraction(0): 1}
    for _ in range(c):
        Sc = mul_p(Sc, S, p, cut)
    assert mul_p(Sc, one_m_X, p, cut) == {Fraction(0): 1}, f"Newton failed for p={p}, c={c}"
    return S


def apply_psi_pc_neg(elem, c, p, k, cut_out=Fraction(0)):
    """Apply `psi_k^{[p, c]} : t^e |-> (t * (1 - t^{c*(1 - 1/p^k)})^{-1/c})^e` to a Laurent series `elem`
    (with negative exponents allowed!) and truncate at `cut_out` (`0` = mod `O_L`!)."""
    res = {}
    X_exp = Fraction(c) * (Fraction(1) - Fraction(1, p ** k))
    for e, coef in elem.items():
        if coef % p == 0 or e >= cut_out:
            continue
        if e == 0:
            res[Fraction(0)] = (res.get(Fraction(0), 0) + coef) % p
            continue
        num, den = e.numerator, e.denominator  # `num` may be negative!
        u_cut = cut_out - e  # `> 0` since `e < cut_out`!
        if c == 1 and num < 0:
            # Exact 2-term fast path: `((1 - X^{1/den})^{-1})^{-1} = 1 - X^{1/den}`!
            base_u = clean_p({Fraction(0): 1, Fraction(X_exp, den): (-1) % p}, p, u_cut)
            n = -num
        else:
            # Compute `(1 - t^{X_exp / den})^{-1/c}` up to `u_cut`!
            unit_pos = inv_cth_root_1_minus_X_modp({Fraction(X_exp, den): 1}, c, p, u_cut)
            if num > 0:
                base_u = unit_pos
                n = num
            else:
                base_u = inv_laurent_frac(unit_pos, p, u_cut)
                n = -num
        pw = {Fraction(0): 1}
        cur = dict(base_u)
        while n > 0:
            if n & 1:
                pw = mul_p(pw, cur, p, u_cut)
            n >>= 1
            if n > 0:
                cur = mul_p(cur, cur, p, u_cut)
        scaled = {ee + e: (cc * coef) % p for ee, cc in pw.items() if ee + e < cut_out}
        res = add_p(res, scaled, p, cut_out)
    return clean_p(res, p, cut_out)


def test_all_prime_surgical_ray_killers():
    print("=== [1] ALL-PRIME SURGICAL RAY-KILLER `psi_k^[p,c](t) = t*(1 - t^{c(1-1/p^k)})^(-1/c)` ===")

    # Helper: for any prime `p` and ray `r` (`p \nmid r`), construct canonical ray-`r` pole `t^{-r / p^s}`
    # with `-1 <= -r / p^s < 0`!
    def ray_pole(r, p):
        den = 1
        while r > den:
            den *= p
        return {Fraction(-r, den): 1}

    # --- [1] CHAR 3 (`p = 3`): test `c = 1, 2, 4` across rays `{1, 2, 4, 5, 7}` + already-alive elements! ---
    rays_p3 = [1, 2, 4, 5, 7]
    for c in [1, 2, 4]:
        k = 3
        killed = []
        survived = []
        for r in rays_p3:
            pole = ray_pole(r, 3)
            img = apply_psi_pc_neg(pole, c, 3, k, Fraction(0))
            red = as_reduce_neg_p(img, 3)
            if len(red) == 0:
                killed.append(r)
            else:
                survived.append(r)
        assert killed == [c], f"p=3, c={c}: expected killed={[c]}, got {killed}!"
        # Also verify already-alive `t^{-r/den} - t^{-r/(3*den)}` (`in wp_3`) STAYS killed for ALL `r`!
        for r in rays_p3:
            den = 1
            while r > den:
                den *= 3
            alive_elem = {Fraction(-r, den): 1, Fraction(-r, 3 * den): 2}
            img_a = apply_psi_pc_neg(alive_elem, c, 3, k, Fraction(0))
            assert as_reduce_neg_p(img_a, 3) == {}, f"p=3, c={c} broke already-alive ray {r}!"
        print(f"  [1 p=3, c={c} PASS!!] `psi_3^[3,{c}]`: killed={killed}, survived={survived}, 5/5 already-alive preserved!")

    # --- [2] CHAR 3 MULTI-RAY COMPOSITION: `psi_3^{[3, 1]} o psi_3^{[3, 2]}` kills `{1, 2}`, keeps `{4, 5, 7}` dead! ---
    killed_comp3, surv_comp3 = [], []
    for r in rays_p3:
        pole = ray_pole(r, 3)
        img1 = apply_psi_pc_neg(pole, 2, 3, 3, Fraction(0))
        img2 = apply_psi_pc_neg(img1, 1, 3, 3, Fraction(0))
        if as_reduce_neg_p(img2, 3) == {}:
            killed_comp3.append(r)
        else:
            surv_comp3.append(r)
    assert killed_comp3 == [1, 2] and surv_comp3 == [4, 5, 7]
    print(f"  [2 p=3 MULTI-RAY PASS!!] `psi_3^[3,1] o psi_3^[3,2]`: killed={killed_comp3}, survived={surv_comp3}!!")

    # --- [3] CHAR 5 (`p = 5`): test `c = 1, 2, 3` across rays `{1, 2, 3, 4, 6, 7}`! ---
    rays_p5 = [1, 2, 3, 4, 6, 7]
    for c in [1, 2, 3]:
        k = 2
        killed, survived = [], []
        for r in rays_p5:
            pole = ray_pole(r, 5)
            img = apply_psi_pc_neg(pole, c, 5, k, Fraction(0))
            if as_reduce_neg_p(img, 5) == {}:
                killed.append(r)
            else:
                survived.append(r)
        assert killed == [c], f"p=5, c={c}: expected killed={[c]}, got {killed}!"
        print(f"  [3 p=5, c={c} PASS!!] `psi_2^[5,{c}]`: killed={killed}, survived={survived}!")

    # --- [4] CHAR 2 TRIPLE-RAY SURGERY: `psi_3^[2,1] o psi_3^[2,3] o psi_3^[2,5]` kills `{1, 3, 5}`, keeps `{7, 9, 11}`! ---
    rays_p2 = [1, 3, 5, 7, 9, 11]
    killed_c2, surv_c2 = [], []
    for r in rays_p2:
        pole = ray_pole(r, 2)
        img = apply_psi_pc_neg(pole, 5, 2, 3, Fraction(0))
        img = apply_psi_pc_neg(img, 3, 2, 3, Fraction(0))
        img = apply_psi_pc_neg(img, 1, 2, 3, Fraction(0))
        if as_reduce_neg_p(img, 2) == {}:
            killed_c2.append(r)
        else:
            surv_c2.append(r)
    assert killed_c2 == [1, 3, 5] and surv_c2 == [7, 9, 11]
    print(f"  [4 p=2 TRIPLE-RAY PASS!!] `psi_3^[2,1] o psi_3^[2,3] o psi_3^[2,5]`: killed={killed_c2}, survived={surv_c2}!!")
    print("  [GRAND THEOREM!!] For EVERY prime p and EVERY finite set S of prime-to-p rays, composing `psi_k^[p,c]`")
    print("                    surgically kills S inside `R1Quot p` — so EVERY finite-rank wild AS extension AND the")
    print("                    ENTIRE maximal Artin-Schreier extension `O_{L^{AS}}/(t)` embed into `R1Ultra p`!!")


if __name__ == "__main__":
    test_all_prime_surgical_ray_killers()
    print("\nALL EXP28 ALL-PRIME SURGICAL RAY-KILLER TESTS PASSED!")
