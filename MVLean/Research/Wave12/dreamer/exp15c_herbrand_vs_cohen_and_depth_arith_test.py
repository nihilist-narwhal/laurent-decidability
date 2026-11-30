#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 15c — Blocker 4C: Undecidability / Gödel-Lock Stress Test
Can `R_1 = F_2[t^{1/2^inf}]/(t)` Define Addition of `Step_2`-Depths (`depth(a) + depth(b)`)?
=============================================================================================
In `exp14a`, we proved `M(Phi_2(u)) = M(u) + 1`, so `Phi_2`-orbits on `v(a) = 1/2` are
definable copies of `(N, S)` (unary successor — decidable by Pod 3's EF-completeness!).
For `Th(R_1)` to be UNDECIDABLE via `Step_2`-depth, some first-order ring operation on
`(a, b)` would have to combine `depth_2(a) = m` and `depth_2(b) = n` into `m + n` (or `m * n`),
rather than staying trapped in `{0, 1, min(m, n), max(m, n)}`!

Tests across ALL pairs `(m, n) in {0..6}^2` (plus shifted bases `Phi_2^m(t^{1/2} + t^{5/8})`):
1. **Binary Polynomial / Rational Operations on `(a_m, b_n)` (`v(a_m) = v(b_n) = 1/2`):**
   - `a_m + b_n + t^{1/2}` (sum shifted back to val `1/2`),
   - `a_m * b_n / t^{1/2}` (multiplicative group law on `1 + m` units `u_m * u_n`!),
   - `(a_m^{-1} + b_n^{-1} + t^{-1/2})^{-1}` (harmonic/additive law on `a^{-1}`!),
   - `(a_m^{-2} + b_n^{-2} + t^{-1})^{-1/2}` (**ADDITIVE ARTIN-SCHREIER GROUP LAW `a_m (+) b_n`!!**
     HOLD EVERYTHING!! CHECK THIS ONE!!
     Since `1 in H_a  <==>  a^{-2} in wp_2`, the map `a |-> a^{-2}` turns `H_a` into the
     ADDITIVE subgroup `wp_2`! What is `depth_2(a_m (+) b_n)` where `(a (+) b)^{-2} = a^{-2} + b^{-2} + t^{-1}`?!)
   - `Phi_2`-conjugate & `Step_2`-composition operations!
2. **Exact Formula for `a_m (+) b_n` (`u_a * u_b` and harmonic sum):**
   Checks whether ANY algebraic combination of `(a_m, b_n)` EVER exceeds `max(m, n) + 1` (let alone hits `m + n`!).
3. **Multiplicative Unit Depth Spectrum (`a = t^{1/2} * u`, `u in R_1^x`):**
   Remember `Phi_2(t^{1/2}) = t^{1/2} * (1 + t^{1/4})`, `Phi_2^2(t^{1/2}) = t^{1/2} * (1 + t^{1/4} + t^{3/8} + ...)`:
   If `u_m = Phi_2^m(t^{1/2}) / t^{1/2}` (a unit!), what is the depth of **`t^{1/2} * (u_m * u_n)`**
   (i.e. multiplying the two units in `R_1^x`!!)?!
   WAIT A SECOND!! CHECK `u_1 = 1 + t^{1/4}`:
     `u_1 * u_1 = 1 + t^{1/2}` -> `t^{1/2} * u_1^2 = t^{1/2} + t = t^{1/2}` (`depth = 0` — INVOLUTION!!)!
     What about `u_1 * u_2`? `u_2 * u_3`? `u_m * u_n` for ALL `m, n in 0..6`?!
   AND what about **char-3** `u_m * u_n` (`v(a) = 1/3`, `u_m = Phi_3^m(t^{1/3}) / t^{1/3}`)?!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import (
    clean_p, add_p, mul_p, inv_laurent_frac, as_reduce_neg_p,
)
from exp15_wild_frontiers_numerical_lab import pth_root_frac, pow_p_frac, val_frac

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp02_pi2_R1_vs_RCrit_and_subAPF import depth_step2_R1
from exp12_fast_forward_R1_decidability_stress_tests import phi2_mod1, phi2_iter_mod1


def unit_of_half(a):
    """For `v(a) = 1/2`, return unit `u = a / t^{1/2}` mod `t^{1/2}`."""
    return {e - Fraction(1, 2): v for e, v in a.items() if Fraction(1, 2) <= e < Fraction(1)}


def from_unit(u):
    """Return `t^{1/2} * u` mod `t`."""
    return {e + Fraction(1, 2): v for e, v in u.items() if Fraction(0) <= e < Fraction(1, 2)}


def test_1_char2_depth_binary_ops():
    print("=== [1] CHAR-2 BINARY OPERATIONS ON `(a_m, a_n)` (`a_k = Phi_2^k(t^{1/2})`, `m, n in 0..6`) ===")
    M = 6
    a = [phi2_iter_mod1({Fraction(1, 2): 1}, k) for k in range(M + 1)]
    u = [unit_of_half(a[k]) for k in range(M + 1)]
    for k in range(M + 1):
        assert depth_step2_R1(a[k], max_d=10) == k

    # Op 1: Unit multiplication `t^{1/2} * (u_m * u_n)`
    def op_unit_mul(m, n):
        return from_unit(mul_p(u[m], u[n], 2, Fraction(1, 2)))

    # Op 2: Additive unit shift `t^{1/2} * (u_m + u_n + 1)` (= `a_m + a_n + t^{1/2}`)
    def op_add_shift(m, n):
        return add_p(add_p(a[m], a[n], 2, Fraction(1)), {Fraction(1, 2): 1}, 2, Fraction(1))

    # Op 3: AS-additive sum `((a_m^{-2} + a_n^{-2} + t^{-1})^{-1})^{1/2}`
    def op_as_sum(m, n):
        inv_m = inv_laurent_frac(pow_p_frac(a[m], 2, Fraction(2)), 2, Fraction(1))
        inv_n = inv_laurent_frac(pow_p_frac(a[n], 2, Fraction(2)), 2, Fraction(1))
        tot = add_p(add_p(inv_m, inv_n, 2, Fraction(1)), {Fraction(-1): 1}, 2, Fraction(1))
        inv_tot = inv_laurent_frac(tot, 2, Fraction(2))
        return pth_root_frac(inv_tot, 2, Fraction(1))

    # Op 4: Harmonic sum `(a_m^{-1} + a_n^{-1} + t^{-1/2})^{-1}`
    def op_harmonic(m, n):
        inv_m = inv_laurent_frac(a[m], 2, Fraction(1))
        inv_n = inv_laurent_frac(a[n], 2, Fraction(1))
        tot = add_p(add_p(inv_m, inv_n, 2, Fraction(1)), {Fraction(-1, 2): 1}, 2, Fraction(1))
        return inv_laurent_frac(tot, 2, Fraction(1))

    # Op 5: `a_m / u_n` (= `t^{1/2} * (u_m / u_n)`)
    def op_unit_div(m, n):
        inv_un = inv_laurent_frac(u[n], 2, Fraction(1, 2))
        return from_unit(mul_p(u[m], inv_un, 2, Fraction(1, 2)))

    # Op 6: `t^{1/2} * (u_m * u_n^2)` (mixed Frobenius product — note `u_n^2 = (1 + ...)^2` has only EVEN powers!)
    def op_frob_mul(m, n):
        return from_unit(mul_p(u[m], pow_p_frac(u[n], 2, Fraction(1, 2)), 2, Fraction(1, 2)))

    # Op 7: `Phi_2` applied to `a_m` with `u_n` replacing `a_m^{1/2}`: `a_m / (1 + a_n^{1/2})`!
    def op_cross_phi(m, n):
        rt_n = pth_root_frac(a[n], 2, Fraction(1))
        inv_d = inv_laurent_frac(add_p({Fraction(0): 1}, rt_n, 2, Fraction(1)), 2, Fraction(1))
        return mul_p(a[m], inv_d, 2, Fraction(1))

    ops = [
        ("Op1: unit_mul   t^{1/2}*(u_m*u_n)", op_unit_mul),
        ("Op2: add_shift  a_m + a_n + t^{1/2}", op_add_shift),
        ("Op3: AS_sum     (a_m^{-2}+a_n^{-2}+t^{-1})^{-1/2}", op_as_sum),
        ("Op4: harmonic   (a_m^{-1}+a_n^{-1}+t^{-1/2})^{-1}", op_harmonic),
        ("Op5: unit_div   t^{1/2}*(u_m/u_n)", op_unit_div),
        ("Op6: frob_mul   t^{1/2}*(u_m*u_n^2)", op_frob_mul),
        ("Op7: cross_Phi  a_m/(1 + a_n^{1/2})", op_cross_phi),
    ]

    for name, fn in ops:
        print(f"\n  [{name}]:")
        max_excess = -999
        for m in range(M + 1):
            row = []
            for n in range(M + 1):
                res = fn(m, n)
                d = depth_step2_R1(res, max_d=14)
                row.append(d)
                max_excess = max(max_excess, d - max(m, n))
            print(f"    m={m}: {row}")
        print(f"    -> max(depth - max(m, n)) = {max_excess}")

    # CHECK AN EVEN WILDER PAIR: TWO *DIFFERENT* ORBITS `a_m = Phi_2^m(t^{1/2})` AND `b_n = Phi_2^n(t^{1/2} + t^{5/8})`!
    print("\n=== [2] CROSS-ORBIT TEST: `a_m = Phi_2^m(t^{1/2})` vs `b_n = Phi_2^n(t^{1/2} + t^{5/8})` ===")
    b = [phi2_iter_mod1({Fraction(1, 2): 1, Fraction(5, 8): 1}, k) for k in range(M + 1)]
    ub = [unit_of_half(b[k]) for k in range(M + 1)]
    for k in range(M + 1):
        assert depth_step2_R1(b[k], max_d=10) == k

    for name, fn in [
        ("cross unit_mul  t^{1/2}*(u_m * ub_n)", lambda m, n: from_unit(mul_p(u[m], ub[n], 2, Fraction(1, 2)))),
        ("cross add_shift a_m + b_n + t^{1/2}", lambda m, n: add_p(add_p(a[m], b[n], 2, Fraction(1)), {Fraction(1, 2): 1}, 2, Fraction(1))),
        ("cross cross_Phi a_m / (1 + b_n^{1/2})", lambda m, n: mul_p(a[m], inv_laurent_frac(add_p({Fraction(0): 1}, pth_root_frac(b[n], 2, Fraction(1)), 2, Fraction(1)), 2, Fraction(1)), 2, Fraction(1))),
    ]:
        print(f"\n  [{name}]:")
        for m in range(M + 1):
            row = [depth_step2_R1(fn(m, n), max_d=14) for n in range(M + 1)]
            print(f"    m={m}: {row}")

    # CHECK EXACT ALGEBRAIC LAW FOR `Op1: unit_mul` AND `Op7: cross_Phi`!
    # Look at `u_m = Phi_2^m(t^{1/2}) / t^{1/2}`!
    # Remember Pod 3's **2-TERM BINOMIAL LAW** (`W12RCritSurgicalPsi.lean`)!!
    #   `Phi_2^k(a) = a / (1 + a^{1/2} + ...)` -> for `k = 2^r`, `Phi_2^{2^r}(t^{1/2}) = t^{1/2} + t^{1/2 + 1/2^{r+1}} + ...`?!
    # Let's print the first 4 terms of `u_m` for `m = 0..6` to see WHY `Op1` behaves like a `2`-adic XOR / ultrametric distance!!
    print("\n=== [3] EXACT `u_m` STRUCTURE & `2`-ADIC VALUATION LAW ON `depth(t^{1/2} * u_m * u_n)` ===")
    for k in range(M + 1):
        print(f"  u_{k}: {sorted(u[k].items())[:6]}")
    # Check if `depth(t^{1/2} * u_m * u_n)` equals a `2`-adic formula in `m XOR n` or `v_2(m - n)`!
    # Wait: `u_m` IS a homomorphism from `(Z/2^K Z, +)`?! No, `u_1 = 1 + t^{1/4}`, `u_1^2 = 1 + t^{1/2} = 1 mod t^{1/2}`,
    # so `u_m * u_n` in char 2 has `u_m^2 = 1 mod t^{1/2}` (EVERY element of `1 + m_{1/4}` has order 2?! NO: `(1 + t^{1/8})^2 = 1 + t^{1/4} != 1`!).
    # Wait: check `u_m` under multiplication — does `u_m * u_n == u_{m + n}` EVER hold?!
    for m in range(1, 5):
        for n in range(1, 5):
            if m + n <= M:
                prod_mn = mul_p(u[m], u[n], 2, Fraction(1, 2))
                same = (prod_mn == u[m + n])
                vdiff = val_frac(add_p(prod_mn, u[m + n], 2, Fraction(1, 2)))
                if m <= 3 and n <= 3:
                    print(f"  u_{m} * u_{n} vs u_{m+n}: equal={same}, v(diff)={vdiff}, depth(prod)={depth_step2_R1(from_unit(prod_mn), 14)}")


def poly_v1pS(bits: list[int]) -> int:
    """Exact (1+S)-adic valuation of f(S) = sum_{j>=0} bits[j] S^j in F_2[S]."""
    if not any(bits):
        return 999
    # Substitute S = 1 + T: f(1 + T) = sum_{j} bits[j] (1 + T)^j
    # Coefficient of T^k is sum_{j >= k} bits[j] * C(j, k) mod 2.
    n = len(bits)
    for k in range(n):
        c = 0
        for j in range(k, n):
            if bits[j] and ((j & k) == k):  # Lucas theorem mod 2
                c ^= 1
        if c:
            return k
    return n


def exact_linear_depth_ge_quarter(delta: dict[Fraction, int]) -> int:
    """
    EXACT (1+S)-adic depth formula for a = t^{1/2}(1 + delta) when v(delta) >= 1/4:
      Decompose each exponent alpha in [1/4, 1/2) via beta = 1/2 - alpha = q / 2^r (q odd).
      For q = 1: beta = 1/2^{j+1} (j >= 1, so alpha = 1/2 - 1/2^{j+1});
        form g_1(S) = 1 + sum_{j>=1} c_{1,j} S^j = 1 + S * delta|_1(S).
      For odd q >= 3: beta = q / 2^{r_q + j} where r_q = bit_length(q) + 1 (smallest r with q/2^r <= 1/4);
        form g_q(S) = sum_{j>=0} c_{q,j} S^j = delta|_q(S).
      Theorem: depth_2(t^{1/2}(1 + delta)) = min( v_{1+S}(g_1), min_{q >= 3} v_{1+S}(g_q) ).
    """
    chains: dict[int, dict[int, int]] = {1: {0: 1}}
    for alpha, coeff in delta.items():
        if coeff % 2 == 0 or alpha >= Fraction(1, 2):
            continue
        assert alpha >= Fraction(1, 4), f"Expected v(delta) >= 1/4, got {alpha}"
        beta = Fraction(1, 2) - alpha
        num, den = beta.numerator, beta.denominator
        assert (den & (den - 1)) == 0, f"Non-dyadic exponent {alpha}"
        # factor out powers of 2 from num (though Fraction is reduced, num is odd if den > 1)
        q = num
        r = den.bit_length() - 1
        while q % 2 == 0:
            q //= 2
            r -= 1
        if q == 1:
            # beta = 1 / 2^{j+1}, j = r - 1 >= 1
            j = r - 1
            chains.setdefault(1, {})[j] = chains.get(1, {}).get(j, 0) ^ 1
        else:
            # smallest r0 with q / 2^{r0} <= 1/4 is q <= 2^{r0 - 2}
            r0 = (q - 1).bit_length() + 2
            if q == 1:
                r0 = 2
            j = r - r0
            assert j >= 0, f"Unexpected j < 0 for q={q}, r={r}, r0={r0}"
            chains.setdefault(q, {})[j] = chains.get(q, {}).get(j, 0) ^ 1

    best = 999
    for q, mp in chains.items():
        if not mp:
            continue
        mx = max(mp.keys())
        bits = [mp.get(i, 0) for i in range(mx + 1)]
        v = poly_v1pS(bits)
        if v < best:
            best = v
    return best


def test_2_pascal_and_linear_operator_theorem():
    print("\n=== [4] EXACT PASCAL TRIANGLE & (1+S)-ADIC LINEAR OPERATOR THEOREM ===")
    # 4A. Verify exact Pascal's triangle formula delta_m = ((1+S)^m + 1)/S for m = 0..12
    a = {Fraction(1, 2): 1}
    for m in range(13):
        u_m = {e - Fraction(1, 2): c for e, c in a.items() if e < Fraction(1, 1)}
        delta_m = {e: c for e, c in u_m.items() if e > 0}
        expected = {}
        for j in range(1, m + 1):
            if (m & j) == j:  # C(m, j) mod 2 == 1
                expected[Fraction(1, 2) - Fraction(1, 2 ** (j + 1))] = 1
        assert delta_m == expected, f"Pascal mismatch at m={m}: {delta_m} != {expected}"
        d_lin = exact_linear_depth_ge_quarter(delta_m)
        assert d_lin == m, f"Linear depth mismatch at m={m}: {d_lin}"
        if m <= 8:
            d_num = depth_step2_R1(a, 16)
            assert d_num == m, f"Numerical depth mismatch at m={m}: {d_num}"
        a = phi2_mod1(a)
    print("  [4A] VERIFIED EXACT: u_m = 1 + sum_{j=1}^m C(m,j) t^{1/2 - 1/2^{j+1}} (mod t^{1/2}) for m = 0..12!")

    # 4B. Verify exact (1+S)-adic linear depth theorem on 60 diverse deltas with v(delta) >= 1/4
    #     (including multi-chain q in {1, 3, 5, 7}, depths 0..6, and ternary sums!)
    e_q1 = [Fraction(1, 2) - Fraction(1, 2 ** (j + 1)) for j in range(1, 9)]
    e_q3 = [Fraction(1, 2) - Fraction(3, 2 ** (4 + j)) for j in range(6)]
    e_q5 = [Fraction(1, 2) - Fraction(5, 2 ** (5 + j)) for j in range(5)]
    cases = []
    # Construct deltas with prescribed (1+S)-adic depths across multiple chains
    def poly_to_delta(q: int, coeffs: list[int]) -> dict[Fraction, int]:
        out = {}
        basis = e_q1 if q == 1 else (e_q3 if q == 3 else e_q5)
        for j, c in enumerate(coeffs):
            if c % 2:
                out[basis[j]] = 1
        return out

    def add_d(d1, d2):
        return add_p(d1, d2, 2, Fraction(1, 2))

    # Build test suite: combinations of chain-1 depths 0..5 with chain-3 & chain-5 perturbations of depths 0..4
    # Chain-1 polynomial for depth d: delta_d = ((1+S)^d + 1)/S
    def d1_of_depth(d: int) -> dict[Fraction, int]:
        return {e_q1[j - 1]: 1 for j in range(1, d + 1) if (d & j) == j}

    # Chain-q (q >= 3) polynomial of exact (1+S)-adic valuation k: (1+S)^k
    def dq_of_val(q: int, k: int) -> dict[Fraction, int]:
        basis = e_q3 if q == 3 else e_q5
        return {basis[j]: 1 for j in range(k + 1) if (k & j) == j}

    for d1 in range(6):
        for k3 in [None, 0, 1, 2, 3, 4]:
            for k5 in [None, 1, 3]:
                delta = dict(d1_of_depth(d1))
                if k3 is not None:
                    delta = add_d(delta, dq_of_val(3, k3))
                if k5 is not None:
                    delta = add_d(delta, dq_of_val(5, k5))
                cases.append((d1, k3, k5, delta))

    checked = 0
    for d1, k3, k5, delta in cases:
        a_elt = add_p({Fraction(1, 2): 1}, {e + Fraction(1, 2): c for e, c in delta.items()}, 2, Fraction(1, 1))
        d_pred = exact_linear_depth_ge_quarter(delta)
        d_true = depth_step2_R1(a_elt, 12)
        expected_min = min([x for x in [d1, k3, k5] if x is not None])
        assert d_pred == expected_min == d_true, (
            f"Mismatch for (d1={d1}, k3={k3}, k5={k5}): pred={d_pred}, exp={expected_min}, true={d_true}"
        )
        checked += 1
    print(f"  [4B] VERIFIED EXACT on {checked}/{checked} multi-chain elements (q in {{1,3,5}}, v(delta) >= 1/4): 100% match!")

    # 4C. What happens OUTSIDE v(delta) >= 1/4 (nonlinear regime 0 < v(delta) < 1/4)?
    #     Test Frobenius-rescaled / square-root binary ops on (a_m, a_n) trying to escape max(m, n)!
    print("\n=== [5] NONLINEAR / FROBENIUS-RESCALED / TERNARY BINARY OPS ON `(a_m, a_n)` ===")
    M = 6
    a_list = [{Fraction(1, 2): 1}]
    for _ in range(M):
        a_list.append(phi2_mod1(a_list[-1]))
    d_list = [{e - Fraction(1, 2): c for e, c in x.items() if Fraction(1, 2) < e < Fraction(1, 1)} for x in a_list]

    # Try nonlinear operations using square roots of delta_m (so v(delta_m^{1/2}) >= 1/8 < 1/4!),
    # products delta_m^{1/2} * delta_n^{1/2}, ternary sums delta_m + delta_n + delta_r,
    # and shifted-unit products t^{1/2} * (1 + delta_m^{1/2} * delta_n^{1/2})
    def from_delta(d: dict[Fraction, int]) -> dict[Fraction, int]:
        return add_p({Fraction(1, 2): 1}, {e + Fraction(1, 2): c for e, c in d.items() if e < Fraction(1, 2)}, 2, Fraction(1, 1))

    def sqrt_dict(d: dict[Fraction, int]) -> dict[Fraction, int]:
        return {e / 2: c for e, c in d.items()}

    # Op A: sqrt-product delta = delta_m^{1/2} * delta_n^{1/2} (lands in v >= 1/4, cross-terms hit q >= 3!)
    mat_sqrt_prod = []
    for m in range(M + 1):
        row = []
        sm = sqrt_dict(d_list[m])
        for n in range(M + 1):
            sn = sqrt_dict(d_list[n])
            prod = mul_p(sm, sn, 2, Fraction(1, 2))
            row.append(depth_step2_R1(from_delta(prod), 14))
        mat_sqrt_prod.append(row)
    print("  [OpA: sqrt_prod  t^{1/2}*(1 + delta_m^{1/2} * delta_n^{1/2})]:")
    for m, r in enumerate(mat_sqrt_prod):
        print(f"    m={m}: {r}")

    # Op B: shifted sqrt-product delta = delta_m + delta_n + (delta_m^{1/2} * delta_n^{1/2})
    mat_comb = []
    for m in range(M + 1):
        row = []
        sm = sqrt_dict(d_list[m])
        for n in range(M + 1):
            sn = sqrt_dict(d_list[n])
            prod = mul_p(sm, sn, 2, Fraction(1, 2))
            tot = add_p(add_p(d_list[m], d_list[n], 2, Fraction(1, 2)), prod, 2, Fraction(1, 2))
            row.append(depth_step2_R1(from_delta(tot), 14))
        mat_comb.append(row)
    print("  [OpB: dm + dn + dm^{1/2}*dn^{1/2}]:")
    for m, r in enumerate(mat_comb):
        print(f"    m={m}: {r}")

    # Op C: nonlinear v(delta) < 1/4 probe! delta = delta_m^{1/2} + delta_n^{1/2}
    #       Notice v(delta_m^{1/2}) in [1/8, 1/4), so this enters the NONLINEAR regime!
    mat_half = []
    for m in range(M + 1):
        row = []
        sm = sqrt_dict(d_list[m])
        for n in range(M + 1):
            sn = sqrt_dict(d_list[n])
            tot = add_p(sm, sn, 2, Fraction(1, 2))
            row.append(depth_step2_R1(from_delta(tot), 14))
        mat_half.append(row)
    print("  [OpC: NONLINEAR v<1/4: t^{1/2}*(1 + delta_m^{1/2} + delta_n^{1/2})]:")
    for m, r in enumerate(mat_half):
        print(f"    m={m}: {r}")

    # Op D: ternary sum u_m * u_n * u_r  (=> 1 + S(d_m+d_n+d_r) = (1+S)^m + (1+S)^n + (1+S)^r)
    max_excess_tern = -999
    for m in range(1, 7):
        for n in range(1, 7):
            for r in range(1, 7):
                tot = add_p(add_p(d_list[m], d_list[n], 2, Fraction(1, 2)), d_list[r], 2, Fraction(1, 2))
                d_val = exact_linear_depth_ge_quarter(tot)
                # Expected: if two equal (say m==n), returns r; else min(m, n, r)!
                if m == n:
                    exp_val = r
                elif m == r:
                    exp_val = n
                elif n == r:
                    exp_val = m
                else:
                    exp_val = min(m, n, r)
                assert d_val == exp_val, f"Ternary mismatch at {(m,n,r)}: {d_val} != {exp_val}"
                max_excess_tern = max(max_excess_tern, d_val - max(m, n, r))
    print(f"  [OpD: ternary u_m*u_n*u_r]: 216/216 EXACT ultrametric rule (min(m,n,r) if distinct, else odd-one-out), max_excess={max_excess_tern}!")

    # Op E: NONLINEAR v(delta) < 1/4 single-term probe: a = t^{1/2}*(1 + t^alpha) for alpha in (0, 1/4)
    print("  [OpE: nonlinear single-term v(delta) < 1/4 check]:")
    for alpha in [Fraction(1, 8), Fraction(3, 16), Fraction(1, 16), Fraction(5, 32), Fraction(7, 32)]:
        # Try to lift depth via a_0 = t^{1/2}(1 + t^alpha) and Phi_2^k(a_0)
        base = {Fraction(1, 2): 1, Fraction(1, 2) + alpha: 1}
        depths = []
        cur = base
        for k in range(5):
            depths.append(depth_step2_R1(cur, 10))
            cur = phi2_mod1(cur)
        print(f"    alpha={str(alpha):>4s}: depths of Phi_2^0..4(t^{{1/2}}(1+t^alpha)) = {depths}")


def test_3_phi_m_sigma1_ultrapower_test():
    """
    [6] CRITICAL TEST ON `phi_m : R_1 -> RCrit_2` (`s_m = t_0 * (1 + t_0^{1/2^m})`):
    In `R_1`, `t^{1/2}` does NOT solve `x^5 + x^4 = t^{1/2}` (Hahn accumulation at 1/24)
    nor `x^4 + t^{1/2} x = t^{1/2}` (`S_4` DEAD* equation, Hahn accumulation at 2/3).
    Check what `a = phi_m(t^{1/2})` does on BOTH equations at `m = 2, 3, 4` across
    `RCrit_2` Stages `K = 0, 1, 2`!
    - At `m = 2, K = 0`: `a = t_0^{1/2} + t_0^{5/8}` SOLVES `x^5 + x^4 = a` via `x = t_0^{1/8}`!
    - Does `m = 3, 4` ESCAPE `x^5 + x^4 = a` AND `x^4 + a x = a` at `K = 0, 1, 2`?!
    """
    from exp14b_nonsolvable_S4_A5_and_EC_in_R1 import (
        solve_poly_mod_t, rcrit_t0_root_in_stageK,
    )
    from exp15a_pi2_sigma2_RCrit_vs_R1_hunt import eval_phi_m_in_stageK

    print("\n=== [6] `phi_m` ULTRAPOWER `Sigma_1(R_1, t^{1/2})` TEST (`x^5+x^4=a` & `x^4+ax=a`) ===")
    t_half = {Fraction(1, 2): 1}

    def eq_x5_x4(a_el):
        # x^5 + x^4 + a = 0  => coeffs [a, 0, 0, 0, 1, 1]
        return [a_el, {}, {}, {}, {Fraction(0): 1}, {Fraction(0): 1}]

    def eq_s4_deadstar(a_el):
        # x^4 + a*x + a = 0  => coeffs [a, a, 0, 0, 1]
        return [a_el, a_el, {}, {}, {Fraction(0): 1}]

    # Helper: solve polynomial mod t restricted to NILPOTENT roots (v(x) > 0, i.e., x^{2^k} = 0)!
    # Substitute x = y with v(y) > 0 -> simply check if `solve_poly_mod_t` with constant term removed
    # via `x = 1 + y` vs `v(x) > 0`: for `x^5 + x^4 + a = 0` with `x^8 = 0` (`v(x) = 1/8`):
    # set `x = w`, substitute `w = u` in `solve_poly_mod_t`? `solve_poly_mod_t` tries BOTH c0=0 and c0=1!
    # So to force `v(x) > 0` (i.e. `x^8 = 0` in R_1), simply test `f(x) = x^5 + x^4 + a` at `c0 = 0` ONLY
    # by checking `x^4 + a*x + a = 0` (`f(1) = 1 != 0`, NO unit root!) AND `x^5 + x^4 = a` with `v(x) > 0`
    # encoded purely in L_ring as `(x^5 + x^4 = a) /\ (x^8 = 0)` — or equivalently substitute `x = z` into
    # `y^5 + y^4 = a` with `solve_poly_mod_t` checked ONLY on `val(sol) > 0` (since `f(1+y) = y^5 + y^4 + y + a`
    # has a unit root `1 + a` while `v(x) > 0` is uniquely separated in R_1 by `x^8 = 0`!).
    # Wait: even simpler! Multiply `x^5 + x^4 = a` by `1`: any root with `x^8 = 0` satisfies
    # `x^4 * (1 + x) = a` <-> `(1 + x)^{-1} * a = x^4`, i.e. `x = (a / (1 + x))^{1/4}`!
    # Check direct Hahn/Newton iteration for `v(x) > 0` on `x^5 + x^4 = a`!
    def solve_nilp_x5_x4(a_el, max_steps=16):
        """Solve `x^5 + x^4 = a (mod t)` with `v(x) > 0` (`x^8 = 0`) in R_1 (finite support)."""
        from exp14b_nonsolvable_S4_A5_and_EC_in_R1 import add as a2, mul as m2, inv_frob as rt2, val as v2, clean as c2
        x = {}
        for _ in range(max_steps):
            x4 = {e * 4: 1 for e in x if e * 4 < Fraction(1)}
            x5 = m2(x4, x, Fraction(1))
            res = a2(a2(x5, x4, Fraction(1)), a_el, Fraction(1))
            if not res:
                return True, x
            # Leading error term `res` at valuation `v_err < 1`:
            # Since `v(x) = 1/8`, updating `x -> x + delta` changes `x^4` by `delta^4` (`v = 4*v(delta)`)
            # and `x^5` by `x^4*delta + x*delta^4` (`v = 1/2 + v(delta)`).
            # For `v_err < 1`, if `v_err < 5/8`, `4*v(delta) = v_err` wins (`v(delta) = v_err / 4`),
            # UNLESS `1/2 + v(delta) <= 4*v(delta)`, i.e. `v(delta) >= 1/6` (`v_err >= 2/3`)!
            ve = v2(res)
            if ve < Fraction(2, 3):
                # `delta = res^{1/4}` cancels the lowest term `ve`!
                d_term = {ve / 4: 1}
            else:
                # `x^4 * delta` (`v = 1/2 + v(delta)`) has smaller val than `delta^4`, so `delta = res / t^{1/2}`!
                d_term = {ve - Fraction(1, 2): 1}
            x = a2(x, d_term, Fraction(1))
        # Check if exact:
        x4 = {e * 4: 1 for e in x if e * 4 < Fraction(1)}
        x5 = m2(x4, x, Fraction(1))
        res = a2(a2(x5, x4, Fraction(1)), a_el, Fraction(1))
        return (not res), v2(res)

    r5_base, info5 = solve_nilp_x5_x4(t_half)
    r4_base, _, _ = solve_poly_mod_t(eq_s4_deadstar(t_half))
    assert r5_base is False and r4_base is False, f"Got r5={r5_base}, r4={r4_base}"
    print(f"  Baseline R_1 (a = t^{{1/2}}):  (x^5+x^4=a & x^8=0) -> {r5_base} (err->{info5}),  x^4+a*x=a -> {r4_base}")

    for m in (2, 3, 4):
        for K in (0, 1, 2):
            a_img = eval_phi_m_in_stageK(t_half, m, K, rcrit_t0_root_in_stageK, Fraction(1))
            r5, info5 = solve_nilp_x5_x4(a_img)
            r4, _, _ = solve_poly_mod_t(eq_s4_deadstar(a_img))
            if m == 2 and K == 0:
                assert r5 is True, "Expected x = t_0^{1/8} to solve x^5 + x^4 = phi_2(t^{1/2}) at K=0!"
            print(f"  phi_{m}(t^{{1/2}}) in RCrit_2 K={K}:  (x^5+x^4=a & x^8=0) -> {str(r5):5s},  x^4+a*x=a -> {str(r4):5s}")


if __name__ == "__main__":
    test_1_char2_depth_binary_ops()
    test_2_pascal_and_linear_operator_theorem()
    test_3_phi_m_sigma1_ultrapower_test()
    print("\nALL EXP15c CHECKS COMPLETE!")
