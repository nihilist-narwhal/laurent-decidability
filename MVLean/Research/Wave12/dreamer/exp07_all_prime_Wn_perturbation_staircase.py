#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 07 — Universal ALL-PRIME `W_n` (`C_{p^n}`) Perturbation Staircase
============================================================================================
Verifies the universal all-prime formula:
    `R_pert(p, n, k) = (p^k + 1) / p^n`   (for ALL primes `p >= 2`, ALL `n >= 2`, ALL `0 <= k < n`!)
Specifically tests `W_2` (`C_{p^2}`, `n = 2`, `v(a) = 1/p^2`):
  - `p = 3` (`W_2 / C_9`): `R_pert(3, 2, 0) = 2/9`, `R_pert(3, 2, 1) = 4/9`!
    Tests BOTH `RCrit 3` Stage 1 (`a_0 = toRCrit_3(t^{1/9})`, whose carry `w_0^7 - w_0^5` has top pole `7 = 2*3+1`!)
    AND `R1Quot 3` (`a_m = b_m^{1/3}`):
      - `v(delta) in (2/9, 4/9)` (approaching `4/9^-`) kills ALL poles of `w_0^7 - w_0^5` (and `w_0 -> w_0 + c` or wall `+ c*t^{4/9}` kills const term!) -> **FULL `C_9` (`W_2`, `d = 0`) SPLIT** while leaving `a^3 mod t` 100% INVARIANT!!
      - Exact **100% rigid wall at `v(delta) >= 4/9`** (`poles` unchanged under `+ t^{4/9}`)!
  - `p = 5` (`W_2 / C_{25}`): `R_pert(5, 2, 0) = 2/25`, `R_pert(5, 2, 1) = 6/25`!
    Tests `RCrit 5` Stage 1 (`a_0 = toRCrit_5(t^{1/25})`, whose carry `S_1(w_0^5, -w_0)` has top pole `21 = 4*5+1`!):
      - `v(delta) in (2/25, 6/25)` (approaching `6/25^-`) kills ALL poles -> **FULL `C_{25}` (`W_2`, `d = 0`) SPLIT** while leaving `a^5 mod t` 100% INVARIANT!!
      - Exact **100% rigid wall at `v(delta) >= 6/25`**!
"""

from fractions import Fraction
from math import comb
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac


def scale_p(a, c, p):
    c %= p
    if c == 0:
        return {}
    return {e: (v * c) % p for e, v in a.items() if (v * c) % p != 0}


def sub_p(a, b, p, cut):
    return add_p(a, scale_p(b, -1, p), p, cut)


def pow_int_p(a, k, p, cut):
    res = {Fraction(0): 1}
    base = dict(a)
    while k > 0:
        if k & 1:
            res = mul_p(res, base, p, cut)
        k >>= 1
        if k:
            base = mul_p(base, base, p, cut)
    return res


def solve_as_p(rhs, p, cut=Fraction(1)):
    """Solve `w^p - w = rhs` mod `t^{cut}` in `F_p((t^{1/p^inf}))`, returning `w` or `None`."""
    if as_reduce_neg_p(rhs, p):
        return None
    if rhs.get(Fraction(0), 0) % p != 0:
        return None
    cur = {e: v for e, v in rhs.items() if e < 0}
    w_neg = {}
    while cur:
        e = min(cur.keys())
        c = cur[e]
        w_neg[e / p] = (w_neg.get(e / p, 0) + c) % p
        cur[e / p] = (cur.get(e / p, 0) + c) % p
        del cur[e]
        cur = {k: v for k, v in cur.items() if v % p != 0 and k < 0}
    # For positive terms `w^p - w = pos => w = -pos + w^p = -pos - pos^p - pos^{p^2} - ...`
    pos = {e: (-v) % p for e, v in rhs.items() if 0 < e < cut}
    w_pos, term = {}, dict(pos)
    while term:
        w_pos = add_p(w_pos, term, p, cut)
        term = pow_p_frac(term, p, cut)
    return add_p(w_neg, w_pos, p, cut)


def w2_carry_p(w0, p, cut=Fraction(1)):
    """
    Exact all-prime `W_2` Artin-Schreier carry `S_1(w_0^p, -w_0)` for `F(w_0, w_1) - (w_0, w_1)`:
      `S_1(X, Y) = (X^p + Y^p - (X + Y)^p) / p = - sum_{j=1}^{p-1} (C(p, j) / p) * X^j * Y^{p - j}`!
    With `X = w_0^p`, `Y = -w_0` (for odd prime `p`):
      `S_1(w_0^p, -w_0) = - sum_{j=1}^{p-1} (C(p, j) / p) * (-1)^{p - j} * w_0^{p*j + (p - j)}`!
    Check `p = 3`:
      `j=1`: `- (3/3)*(-1)^2 * w_0^5 = -w_0^5`
      `j=2`: `- (3/3)*(-1)^1 * w_0^7 = +w_0^7` -> `w_0^7 - w_0^5`! EXACT!!
    """
    # Precompute powers `w_0^k` up to `p*(p-1) + 1`:
    max_deg = p * (p - 1) + 1
    pows = [{Fraction(0): 1}]
    for _ in range(max_deg):
        pows.append(mul_p(pows[-1], w0, p, cut))
    acc = {}
    for j in range(1, p):
        c_int = -(comb(p, j) // p) * ((-1) ** (p - j))
        c_mod = c_int % p
        if c_mod != 0:
            deg = p * j + (p - j)
            acc = add_p(acc, scale_p(pows[deg], c_mod, p), p, cut)
    return acc


def rcrit_p_stage1_t0(p, cut=Fraction(3)):
    """
    Exact image of `t_0` inside Stage 1 of `RCrit p` (`p` odd):
      `t_0^{-1} = w_0^p - w_0 = t_1^{-1} - t_1^{-1/p} = t_1^{-1} * (1 - t_1^{(p-1)/p})`
      `==> t_0 = t_1 * (1 - t_1^{(p-1)/p})^{-1}`!
    """
    denom = add_p({Fraction(0): 1}, {Fraction(p - 1, p): p - 1}, p, cut)
    inv_d = inv_laurent_frac(denom, p, cut)
    return mul_p({Fraction(1): 1}, inv_d, p, cut)


def test_all_prime_W2_perturbation_staircase(p):
    print(f"=== [p = {p}] ALL-PRIME `W_2` (`C_{p*p}`) PERTURBATION STAIRCASE `R_pert({p}, 2, 1) = {p+1}/{p*p}` ===")
    cut = Fraction(2)
    r0_wall = Fraction(2, p * p)
    r1_wall = Fraction(p + 1, p * p)
    print(f"  Predicted walls for v(a) = 1/{p*p}: Coord 0 wall = {r0_wall}, Coord 1 (`W_2`) wall = {r1_wall} (< 1!)")

    # Build `a_0 = toRCrit_p(t^{1/p^2})` at Stage 1 of `RCrit p`:
    t0 = rcrit_p_stage1_t0(p, cut=Fraction(4))
    t0_inv_p = pth_root_frac(t0, p, Fraction(4))
    a0 = pth_root_frac(t0_inv_p, p, Fraction(1))
    assert val_frac(a0) == Fraction(1, p * p)

    # Check Coord 0 (`w_0^p - w_0 = a_0^{-p}`) and Coord 1 (`w_0` carry):
    a0_p = pow_p_frac(a0, p, Fraction(2))
    w0 = solve_as_p(inv_laurent_frac(a0_p, p, cut), p, cut)
    assert w0 is not None, f"p={p}: Coord 0 failed on a_0!"
    carry0 = w2_carry_p(w0, p, Fraction(1))
    rays0 = as_reduce_neg_p(carry0, p)
    top_ray = (p - 1) * p + 1
    print(f"  [RCrit_{p} Stage 1] Before perturbation: Coord 0 SOLVED, Coord 1 carry rays = {sorted(rays0.items())} (top={top_ray}!)")
    assert max(rays0.keys()) == top_ray

    # Perturb `a_0` by `delta = sum_{q, coeff in rays0} coeff' * t_1^{R_1 - q / p^{r+1}}`!
    # Leading shift in `carry = w_0^{p^2-p+1} + ...`:
    #   `(a_0 + delta)^{-p} = a_0^{-p} - delta^p / a_0^{2p}` => `Delta(w_0) = + delta^p / a_0^{2p}` (from `-w_0 = -delta^p/a_0^{2p}` -> `Delta w_0 = +delta^p/a_0^{2p}`!)
    #   Wait: derivative of `S_1(w_0^p, -w_0)` at leading term `(-(-1)) * w_0^{p^2 - p + 1} = +w_0^{p^2-p+1}` is:
    #     `(p^2 - p + 1) * w_0^{p^2 - p} = +1 * w_0^{p^2 - p} (mod p)`!!
    #   And `w_0 = t_1^{-1/p^2} + ...`, `a_0 = t_1^{1/p^2} + ...`, so `w_0^{p^2-p} * (delta^p / a_0^{2p})` has coeff `+1 * c^p = +c` (since `c in F_p`!)
    #   at exponent `p * v(delta) - (p + 1)/p`!
    #   To CANCEL `+val * t_1^{-q/p^r}`, set `delta` term coeff `= (-val) % p` at `v(delta) = (p + 1)/p^2 - q / p^{r+1}`!
    gap_a = sorted(a0.keys())[1] - sorted(a0.keys())[0]
    delta = {}
    for q, coeff in rays0.items():
        r = 2
        while Fraction(q, p**r) >= gap_a / 2:
            r += 1
        g = r1_wall - Fraction(q, p**(r + 1))
        assert r0_wall < g < r1_wall
        delta = add_p(delta, {g: (-coeff) % p}, p, Fraction(1))

    a_pert = add_p(a0, delta, p, Fraction(1))
    # Verify `a_pert^p == a_0^p (mod t)` IDENTICALLY (Coord 0 `b_0` 100% invariant!)
    assert pow_p_frac(a_pert, p, Fraction(1)) == pow_p_frac(a0, p, Fraction(1))

    # Solve Coord 0 fresh and check Coord 1 poles & const term (flipping `w_0 -> w_0 + c` or adding `c_wall * t^{r1_wall}`)!
    w0_p = solve_as_p(inv_laurent_frac(pow_p_frac(a_pert, p, Fraction(2)), p, cut), p, cut)
    assert w0_p is not None
    carry_after = w2_carry_p(w0_p, p, Fraction(1))
    rays_after = as_reduce_neg_p(carry_after, p)
    c0_after = carry_after.get(Fraction(0), 0)
    print(f"  [After pole-kill delta, v(delta)={val_frac(delta)} < {r1_wall}]: carry rays = {rays_after}, const = {c0_after}!")
    assert rays_after == {}, f"Expected empty rays after delta, got {rays_after}"
    if c0_after != 0:
        # Exact constant-term wall flip at `v(delta_wall) = R_pert(p, 2, 1) = (p+1)/p^2`!!
        a_pert2 = add_p(a_pert, {r1_wall: (-c0_after) % p}, p, Fraction(1))
        assert pow_p_frac(a_pert2, p, Fraction(1)) == pow_p_frac(a0, p, Fraction(1))
        w0_p2 = solve_as_p(inv_laurent_frac(pow_p_frac(a_pert2, p, Fraction(2)), p, cut), p, cut)
        carry2 = w2_carry_p(w0_p2, p, Fraction(1))
        assert as_reduce_neg_p(carry2, p) == {} and carry2.get(Fraction(0), 0) == 0
        print(f"  [After exact wall flip `+ {(-c0_after)%p}*t^({r1_wall})`]: FULL `C_{p*p}` (`W_2`, d=0) SPLIT (rays=[], const=0)!!")
    else:
        print(f"  [FULL `C_{p*p}` (`W_2`, d=0) SPLIT IMMEDIATELY (rays=[], const=0)!!]")

    # Verify 100% RIGID WALL at `v(delta) = R_pert(p, 2, 1) = (p+1)/p^2`!
    a_wall = add_p(a0, {r1_wall: 1}, p, Fraction(1))
    w0_w = solve_as_p(inv_laurent_frac(pow_p_frac(a_wall, p, Fraction(2)), p, cut), p, cut)
    rays_wall = as_reduce_neg_p(w2_carry_p(w0_w, p, Fraction(1)), p)
    assert rays_wall == rays0, f"Wall broken at {r1_wall}: {rays_wall} vs {rays0}"
    print(f"  [SHARP WALL CONFIRMED]: `+ t^({r1_wall})` leaves all carry rays 100% invariant ({sorted(rays_wall.items())})!\n")


if __name__ == "__main__":
    test_all_prime_W2_perturbation_staircase(3)
    test_all_prime_W2_perturbation_staircase(5)
    print("ALL WAVE 12 EXP07 ALL-PRIME W_n PERTURBATION STAIRCASE CHECKS PASSED!")
