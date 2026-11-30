#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 03 (Urgent Support for `@w12-sigma3-lval-surf` `#244`)
=================================================================================
Ruthless adversarial stress-test of Pod 2's `#244` Case (4) Master Specialization-to-Lift Claim
for FULL UNCONDITIONAL 1D pure `L_val(t)` `Sigma_3(1,1)`:

Given `y_0 = sigma(kappa) z^n in H*` with `z = s^{p^K} (1 + delta_1)` (`w(delta_1) > 0` additive)
and Pod 2's specialization `z_1 = t_K^{p^K N} * eta in K_0` (`eta = 1 + t_K^{e_0}`, `R_0 <= e_0 < R`, `p \nmid e_0`, `N >> R`):
For EVERY point `x_1 in K_0` across ALL 5 Case-(4) shells (exact center, extreme tails, integer-slope shell,
fractional `a_0 / p^j` shell, open intervals), we compute the FULL PAIRWISE ATOM TRUTH TABLE
`{(i, j) : cmp(v(P_i(z_1, x_1)), v(P_j(z_1, x_1)))}` and test whether an explicit Case-(4)-lifted `x_0`
realizes the **100% IDENTICAL TRUTH TABLE** in ALL THREE `H*`-regimes:
  - H1: exact `p^K`-th power (`delta_1 = 0`, `z = s^{p^K}`)
  - H2: small coarse defect (`0 < w(delta_1) << w(s)`, `z = s^{p^K} (1 + t^{d_small})`)
  - H3: large coarse defect (`w(delta_1) > w(s)`, `z = s^{p^K} (1 + t^{d_large})`)

6 Brutal Systems Tested:
  [S1] Pod 2's `X^4 + Z^2 + Z^3` + companions (`X^2+Z`, `X^4+Z^2`, `X^3+ZX+Z^2`, `t^3 Z^2`, `Z^3`)
  [S2] Pod 2's `X^4 + Z X^2 + Z X + Z` + companions (`X^4+Z`, `X^2+Z`, `Z X`, `Z^2`)
  [S3] Coupled wild `W_2`/`C_4` + AS degree-4/2 pair (`X^4+Z^3 X^2+Z^5 X+Z^5`, `X^2+Z^2 X+Z^3`, `X^4+Z^5`, `Z^5 X`, `Z^6`)
  [S4] Pod 2's char-3 `v(x^3-y) = v(y x^2)` + degree-9 wild `F_9 = X^9 - Z^6 X^3 + Z^8 X + Z^8` + `X^3 - 2Z`
  [S5] Non-zero Hensel `F`-center `c_g(Z)` (`Y^2+Y=Z`) + degree-4 Case B shell `(X^2+X+Z)^4 + Z^2 + Z^3`!
  [S6] EVIL MULTI-SCALE / RESIDUE-COUPLED ATTACK: trying to break affine `v(eps) in [R_0, R)` matching
       at exact `e_0` wall AND in the open `(R_0, e_0)` annulus AND when `z = s^{p^K}` has `s` a `p`-th power vs non-`p`-th power!
"""

from fractions import Fraction
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave11" / "dreamer"))
from exp14_big_blockers_numerical_microscope import l_add, l_mul, l_p_pow


def l_val(a, inf=10**9):
    return min(a.keys()) if a else inf


def l_sub(a, b, p, cut):
    if p == 2:
        return l_add(a, b, 2, cut)
    return l_add(a, {e: (-c) % p for e, c in b.items() if c % p != 0}, p, cut)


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


def l_shift(a, sh, cut):
    return {e + sh: c for e, c in a.items() if e + sh < cut}


def l_scale_c(a, c, p):
    c %= p
    if c == 0:
        return {}
    return {e: (v * c) % p for e, v in a.items() if (v * c) % p != 0}


def atom_table(vals):
    """Full pairwise comparison table `(cmp(v_i, v_j))` (complete quantifier-free L_val(t) atom type!)."""
    n = len(vals)
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if vals[i] < vals[j]:
                out.append(-1)
            elif vals[i] > vals[j]:
                out.append(1)
            else:
                out.append(0)
    return tuple(out)


def check_lift_system(name, p, K, eval_polys, z1_params, H_regimes, x1_specs, x0_lift_fn):
    """
    For each `x1_spec`, compute `atom_table` at `z_1` in `K_0`, then test whether `x0_lift_fn(x1_spec, regime)`
    achieves the EXACT SAME `atom_table` in EVERY regime `H1, H2, H3`!
    Returns `(passed, failed_details)`.
    """
    N1, e0, cut1 = z1_params
    pk = p ** K
    z1 = {pk * N1: 1, pk * N1 + e0: 1}
    passed = 0
    fails = []
    for label, x1_builder, lift_tag in x1_specs:
        x1 = x1_builder(N1, pk, z1, cut1)
        v1 = eval_polys(z1, x1, cut1)
        t1 = atom_table(v1)
        all_ok = True
        for rname, s_exp, d_exp, cutH in H_regimes:
            zH = {pk * s_exp: 1} if d_exp is None else {pk * s_exp: 1, pk * s_exp + d_exp: 1}
            x0 = x0_lift_fn(lift_tag, s_exp, pk, zH, d_exp, cutH)
            vH = eval_polys(zH, x0, cutH)
            tH = atom_table(vH)
            if tH != t1:
                all_ok = False
                fails.append((label, rname, v1, vH, t1, tH))
        if all_ok:
            passed += 1
    print(f"  [{name}] {passed}/{len(x1_specs)} shell cases lifted 100% identically across all {len(H_regimes)} H*-regimes!")
    for f in fails:
        print(f"    !! MISMATCH on `{f[0]}` in `{f[1]}`: v_K0={f[2]} vs v_H*={f[3]}")
    return passed, fails


# ===========================================================================
# [S1] POD 2's `X^4 + Z^2 + Z^3` + COMPANIONS (`p = 2, K = 2`)
# ===========================================================================
def test_S1():
    print("=== [S1] POD 2 `X^4 + Z^2 + Z^3` + COMPANIONS (`p=2, K=2`) ===")
    p, K = 2, 2
    R0, e0 = 10, 13
    N1, cut1 = 40, 800
    # H* regimes: s_exp=120 (exact 4th pow), H2 d=51 (small coarse), H3 d=201 (large coarse),
    # plus H1b s_exp=121 (s is NOT even -> z = s^4 is 4th pow, NOT 8th pow!!),
    # and H2b s_exp=121, d=51!
    H_regimes = [
        ("H1(exact, s=120)",  120, None, 2200),
        ("H1b(exact, s=121)", 121, None, 2200),
        ("H2(small d=51)",    120, 51,   2200),
        ("H2b(s=121, d=51)",  121, 51,   2200),
        ("H3(large d=201)",   120, 201,  2200),
    ]

    def eval_S1(z, x, cut):
        z2 = l_p_pow(z, 2, cut)
        z3 = l_mul(z2, z, 2, cut)
        x2 = l_p_pow(x, 2, cut)
        x3 = l_mul(x2, x, 2, cut)
        x4 = l_p_pow(x2, 2, cut)
        P1 = l_add(l_add(x4, z2, 2, cut), z3, 2, cut)           # X^4 + Z^2 + Z^3
        P2 = l_add(x2, z, 2, cut)                               # X^2 + Z
        P3 = l_add(x4, z2, 2, cut)                              # X^4 + Z^2
        P4 = l_add(l_add(x3, l_mul(z, x, 2, cut), 2, cut), z2, 2, cut)  # X^3 + Z*X + Z^2
        P5 = l_shift(z2, 3, cut)                                # t^3 * Z^2
        P6 = z3                                                 # Z^3
        return [l_val(P1), l_val(P2), l_val(P3), l_val(P4), l_val(P5), l_val(P6)]

    # Test ALL 5 Case-(4) shell types around c* = 0:
    x1_specs = [
        ("exact center x=0",                lambda N, pk, z, c: {},                            ("zero",)),
        ("tail huge x=t^{-10}",             lambda N, pk, z, c: {-10: 1},                      ("const", -10)),
        ("tail tiny x=t^{5*pk*N}",          lambda N, pk, z, c: {5 * pk * N: 1},               ("scale", Fraction(5, 1), 0)),
        ("int-slope 1 (x=t^{pk*N}, near F-root of P4!)", lambda N, pk, z, c: {pk * N: 1},       ("p4_root_wall",)),
        ("int-slope 1 + t^2 (x=t^{pk*N+2})",lambda N, pk, z, c: {pk * N + 2: 1},               ("scale", Fraction(1, 1), 2)),
        ("frac 1/2 EXACT wall (x=t^{2N})",  lambda N, pk, z, c: {2 * N: 1},                    ("half_wall",)),
        ("frac 1/2 + small std (t^{2N}+t^{2N+2})", lambda N, pk, z, c: {2 * N: 1, 2 * N + 2: 1}, ("half_std", 2)),
        ("frac 1/2 + R0-annulus (t^{2N}+t^{2N+6})",lambda N, pk, z, c: {2 * N: 1, 2 * N + 6: 1}, ("half_wall",)),
        ("frac 1/2 + large eps (t^{2N}+t^{2N+20})",lambda N, pk, z, c: {2 * N: 1, 2 * N + 20: 1},("half_wall",)),
        ("frac 1/2 slightly off (t^{2N+1})",lambda N, pk, z, c: {2 * N + 1: 1},                ("scale", Fraction(1, 2), 1)),
        ("frac 1/2 slightly below (t^{2N-1})",lambda N, pk, z, c: {2 * N - 1: 1},              ("scale", Fraction(1, 2), -1)),
        ("frac 3/4 open interval (t^{3N})", lambda N, pk, z, c: {3 * N: 1},                    ("scale", Fraction(3, 4), 0)),
        ("frac 1/4 open interval (t^{N})",  lambda N, pk, z, c: {N: 1},                        ("scale", Fraction(1, 4), 0)),
    ]

    def lift_S1(tag, s, pk, zH, d_exp, cutH):
        kind = tag[0]
        if kind == "zero":
            return {}
        if kind == "const":
            return {tag[1]: 1}
        if kind == "scale":
            frac, shift = tag[1], tag[2]
            exp = int(frac * pk * s) + shift
            return {exp: 1}
        if kind == "half_std":
            # `x_0 = s^2 + t^{c} * s^2`!
            return {2 * s: 1, 2 * s + tag[1]: 1}
        if kind == "half_wall":
            # Pod 2's affine matching for `v(eps) in [R_0, R)`: pick `x_0 = s^2 + t^{R_0} * s^2` (`v(x_0^2 - z) = v(z) + 2*R_0`, strictly `> v(z) + 3` and `<< (5/4)v(z)`!)
            return {2 * s: 1, 2 * s + R0: 1}
        if kind == "p4_root_wall":
            # Closest center in `R` is the F-root `alpha(Z) = Z + Z^2 + ...` of `P_4 = X^3 + ZX + Z^2`:
            # `v(x_1 - alpha(z_1)) = v(z_1) + e_0` -> lift as `x_0 = zH + t^{R_0} * zH`!
            return l_add(zH, l_shift(zH, R0, cutH), 2, cutH)
        raise ValueError(tag)

    passed, fails = check_lift_system("S1: X^4+Z^2+Z^3", p, K, eval_S1, (N1, e0, cut1), H_regimes, x1_specs, lift_S1)
    assert not fails, f"S1 had failures: {fails}"


# ===========================================================================
# [S2] POD 2's `X^4 + Z X^2 + Z X + Z` + COMPANIONS (`p = 2, K = 2`)
# ===========================================================================
def test_S2():
    print("\n=== [S2] POD 2 `X^4 + Z X^2 + Z X + Z` + COMPANIONS (`p=2, K=2`) ===")
    p, K = 2, 2
    R0, e0 = 10, 13
    N1, cut1 = 40, 800
    H_regimes = [
        ("H1(exact, s=120)",  120, None, 2200),
        ("H1b(exact, s=121)", 121, None, 2200),
        ("H2(small d=51)",    120, 51,   2200),
        ("H3(large d=201)",   120, 201,  2200),
    ]

    def eval_S2(z, x, cut):
        z2 = l_p_pow(z, 2, cut)
        x2 = l_p_pow(x, 2, cut)
        x4 = l_p_pow(x2, 2, cut)
        P1 = l_add(l_add(x4, l_mul(z, x2, 2, cut), 2, cut), l_add(l_mul(z, x, 2, cut), z, 2, cut), 2, cut)
        P2 = l_add(x4, z, 2, cut)
        P3 = l_add(x2, z, 2, cut)
        P4 = l_mul(z, x, 2, cut)
        P5 = z2
        P6 = l_shift(z, 5, cut)  # t^5 * Z
        return [l_val(P1), l_val(P2), l_val(P3), l_val(P4), l_val(P5), l_val(P6)]

    x1_specs = [
        ("exact x=0",                       lambda N, pk, z, c: {},                         ("zero",)),
        ("frac 1/4 EXACT wall (x=t^N)",     lambda N, pk, z, c: {N: 1},                     ("qtr_wall",)),
        ("frac 1/4 + std 1 (t^N+t^{N+1})",  lambda N, pk, z, c: {N: 1, N + 1: 1},           ("qtr_std", 1)),
        ("frac 1/4 + std 2 (t^N+t^{N+2})",  lambda N, pk, z, c: {N: 1, N + 2: 1},           ("qtr_std", 2)),
        ("frac 1/4 + big eps (t^N+t^{N+8})",lambda N, pk, z, c: {N: 1, N + 8: 1},           ("qtr_wall",)),
        ("frac 1/4 off +1 (t^{N+1})",       lambda N, pk, z, c: {N + 1: 1},                 ("scale", Fraction(1, 4), 1)),
        ("frac 1/4 off -1 (t^{N-1})",       lambda N, pk, z, c: {N - 1: 1},                 ("scale", Fraction(1, 4), -1)),
        ("frac 1/2 wall (x=t^{2N})",        lambda N, pk, z, c: {2 * N: 1},                 ("half_wall",)),
        ("frac 3/8 open (x=t^{3N/2})",      lambda N, pk, z, c: {3 * N // 2: 1},            ("scale", Fraction(3, 8), 0)),
        ("int-slope 1 (x=t^{4N})",          lambda N, pk, z, c: {4 * N: 1},                 ("scale", Fraction(1, 1), 0)),
    ]

    def lift_S2(tag, s, pk, zH, d_exp, cutH):
        kind = tag[0]
        if kind == "zero":
            return {}
        if kind == "scale":
            return {int(tag[1] * pk * s) + tag[2]: 1}
        if kind == "qtr_std":
            return {s: 1, s + tag[1]: 1}
        if kind == "qtr_wall":
            # `x_0 = s + t^{R_0} * s`: `v(x_0^4 - z) = 4*s + 4*R_0` (strictly `> 4*s + 5` and `<< 5*s = v(z*x_0)`!)
            return {s: 1, s + R0: 1}
        if kind == "half_wall":
            return {2 * s: 1, 2 * s + R0: 1}
        raise ValueError(tag)

    passed, fails = check_lift_system("S2: X^4+ZX^2+ZX+Z", p, K, eval_S2, (N1, e0, cut1), H_regimes, x1_specs, lift_S2)
    assert not fails, f"S2 had failures: {fails}"


# ===========================================================================
# [S3] COUPLED WILD `W_2`/`C_4` + AS DEGREE-4/2 PAIR (`p = 2, K = 2`)
# ===========================================================================
def test_S3():
    print("\n=== [S3] COUPLED WILD `W_2`/`C_4` + AS PAIR (`X^4+Z^3X^2+Z^5X+Z^5`, `X^2+Z^2X+Z^3`) ===")
    p, K = 2, 2
    R0, e0 = 10, 13
    N1, cut1 = 40, 1400
    H_regimes = [
        ("H1(exact, s=120)",  120, None, 4000),
        ("H1b(exact, s=121)", 121, None, 4000),
        ("H2(small d=51)",    120, 51,   4000),
        ("H3(large d=201)",   120, 201,  4000),
    ]

    def eval_S3(z, x, cut):
        z2 = l_p_pow(z, 2, cut)
        z3 = l_mul(z2, z, 2, cut)
        z5 = l_mul(z3, z2, 2, cut)
        z6 = l_p_pow(z3, 2, cut)
        x2 = l_p_pow(x, 2, cut)
        x4 = l_p_pow(x2, 2, cut)
        P1 = l_add(l_add(x4, l_mul(z3, x2, 2, cut), 2, cut), l_add(l_mul(z5, x, 2, cut), z5, 2, cut), 2, cut)  # F_4
        P2 = l_add(l_add(x2, l_mul(z2, x, 2, cut), 2, cut), z3, 2, cut)                                         # G_AS
        P3 = l_add(x4, z5, 2, cut)
        P4 = l_mul(z5, x, 2, cut)
        P5 = z6
        P6 = l_shift(z5, 4, cut)  # t^4 * Z^5
        P7 = l_shift(z3, 4, cut)  # t^4 * Z^3
        return [l_val(P1), l_val(P2), l_val(P3), l_val(P4), l_val(P5), l_val(P6), l_val(P7)]

    x1_specs = [
        ("exact x=0",                       lambda N, pk, z, c: {},                         ("zero",)),
        ("frac 5/4 F_4 wall (x=t^{5N})",    lambda N, pk, z, c: {5 * N: 1},                 ("s54_wall",)),
        ("frac 5/4 + std 1 (t^{5N}+t^{5N+1})",lambda N, pk, z, c: {5 * N: 1, 5 * N + 1: 1}, ("s54_std", 1)),
        ("frac 3/2 G_AS wall (x=t^{6N})",   lambda N, pk, z, c: {6 * N: 1},                 ("s32_wall",)),
        ("frac 3/2 + std 1 (t^{6N}+t^{6N+1})",lambda N, pk, z, c: {6 * N: 1, 6 * N + 1: 1}, ("s32_std", 1)),
        ("frac 11/8 between 5/4 and 3/2",   lambda N, pk, z, c: {11 * N // 2: 1},           ("scale", Fraction(11, 8), 0)),
        ("int-slope 1 (x=t^{4N})",          lambda N, pk, z, c: {4 * N: 1},                 ("scale", Fraction(1, 1), 0)),
        ("int-slope 2 (x=t^{8N})",          lambda N, pk, z, c: {8 * N: 1},                 ("scale", Fraction(2, 1), 0)),
    ]

    def lift_S3(tag, s, pk, zH, d_exp, cutH):
        kind = tag[0]
        if kind == "zero":
            return {}
        if kind == "scale":
            return {int(tag[1] * pk * s) + tag[2]: 1}
        if kind == "s54_std":
            return {5 * s: 1, 5 * s + tag[1]: 1}
        if kind == "s54_wall":
            return {5 * s: 1, 5 * s + R0: 1}
        if kind == "s32_std":
            return {6 * s: 1, 6 * s + tag[1]: 1}
        if kind == "s32_wall":
            return {6 * s: 1, 6 * s + R0: 1}
        raise ValueError(tag)

    passed, fails = check_lift_system("S3: W_2 F_4 + G_AS", p, K, eval_S3, (N1, e0, cut1), H_regimes, x1_specs, lift_S3)
    assert not fails, f"S3 had failures: {fails}"


# ===========================================================================
# [S4] POD 2's CHAR-3 `v(x^3 - y) = v(y x^2)` + DEGREE-9 WILD `F_9` (`p=3, K=2`)
# ===========================================================================
def test_S4():
    print("\n=== [S4] POD 2 CHAR-3 `v(x^3-y)=v(y x^2)` + DEGREE-9 WILD `F_9` (`p=3, K=2`) ===")
    p, K = 3, 2
    R0, e0 = 8, 10  # 3 \nmid 10!
    N1, cut1 = 18, 1600
    H_regimes = [
        ("H1(exact, s=36)",  36, None, 3200),
        ("H1b(exact, s=37)", 37, None, 3200),
        ("H2(small d=28)",   36, 28,   3200),
        ("H3(large d=91)",   36, 91,   3200),
    ]

    def eval_S4(z, x, cut):
        z2 = l_pow(z, 2, 3, cut)
        z6 = l_pow(z2, 3, 3, cut)
        z8 = l_mul(z6, z2, 3, cut)
        x2 = l_pow(x, 2, 3, cut)
        x3 = l_p_pow(x, 3, cut)
        x9 = l_p_pow(x3, 3, cut)
        P1 = l_sub(x3, z, 3, cut)                                           # X^3 - Z
        P2 = l_mul(z, x2, 3, cut)                                           # Z * X^2
        P3 = l_add(l_sub(x9, l_mul(z6, x3, 3, cut), 3, cut),
                   l_add(l_mul(z8, x, 3, cut), z8, 3, cut), 3, cut)         # F_9
        P4 = l_sub(x3, l_scale_c(z, 2, 3), 3, cut)                          # X^3 - 2 Z (coeff 2 in F_3!)
        P5 = l_add(P1, P2, 3, cut)                                          # X^3 - Z + Z X^2
        P6 = l_shift(z, 4, cut)                                             # t^4 * Z
        P7 = l_shift(z8, 4, cut)                                            # t^4 * Z^8
        return [l_val(P1), l_val(P2), l_val(P3), l_val(P4), l_val(P5), l_val(P6), l_val(P7)]

    x1_specs = [
        ("exact x=0",                       lambda N, pk, z, c: {},                           ("zero",)),
        ("frac 1/3 coeff 1 wall (x=t^{3N})",lambda N, pk, z, c: {3 * N: 1},                   ("s13_wall", 1)),
        ("frac 1/3 coeff 2 wall (x=2t^{3N})",lambda N, pk, z, c: {3 * N: 2},                  ("s13_wall", 2)),
        ("frac 1/3 + std 1 (t^{3N}+t^{3N+1})",lambda N, pk, z, c: {3 * N: 1, 3 * N + 1: 1},   ("s13_std", 1, 1)),
        ("frac 8/9 F_9 wall (x=2*t^{8N})",  lambda N, pk, z, c: {8 * N: 2},                   ("s89_wall", 2)),
        ("frac 8/9 coeff 1 (x=t^{8N})",     lambda N, pk, z, c: {8 * N: 1},                   ("s89_wall", 1)),
        ("frac 1/2 open (x=t^{9N/2})",      lambda N, pk, z, c: {9 * N // 2: 1},              ("scale", Fraction(1, 2), 0)),
        ("int-slope 1 (x=t^{9N})",          lambda N, pk, z, c: {9 * N: 1},                   ("scale", Fraction(1, 1), 0)),
    ]

    def lift_S4(tag, s, pk, zH, d_exp, cutH):
        kind = tag[0]
        if kind == "zero":
            return {}
        if kind == "scale":
            return {int(tag[1] * pk * s) + tag[2]: 1}
        if kind == "s13_std":
            return {3 * s: tag[1], 3 * s + tag[2]: 1}
        if kind == "s13_wall":
            return {3 * s: tag[1], 3 * s + R0: 1}
        if kind == "s89_wall":
            return {8 * s: tag[1], 8 * s + R0: 1}
        raise ValueError(tag)

    passed, fails = check_lift_system("S4: char-3 X^3-Z + F_9", p, K, eval_S4, (N1, e0, cut1), H_regimes, x1_specs, lift_S4)
    assert not fails, f"S4 had failures: {fails}"


# ===========================================================================
# [S5] NON-ZERO HENSEL `F`-CENTER `c_g(Z)` (`Y^2+Y=Z`) + DEGREE-4 SHELL!
# ===========================================================================
def test_S5():
    print("\n=== [S5] NON-ZERO HENSEL `F`-CENTER `c_g(Z)` + WILD DEGREE-4 SHELL `(X^2+X+Z)^4 + Z^2 + Z^3` ===")
    p, K = 2, 2
    R0, e0 = 10, 13
    N1, cut1 = 30, 800
    H_regimes = [
        ("H1(exact, s=80)",   80, None, 1800),
        ("H1b(exact, s=81)",  81, None, 1800),
        ("H2(small d=41)",    80, 41,   1800),
        ("H3(large d=141)",   80, 141,  1800),
    ]

    def hensel_cg(z, cut):
        # Root of `Y^2 + Y = z`: `c_g(z) = z + z^2 + z^4 + ...`!
        acc, term = {}, dict(z)
        while term:
            acc = l_add(acc, term, 2, cut)
            term = l_p_pow(term, 2, cut)
        return acc

    def eval_S5(z, x, cut):
        z2 = l_p_pow(z, 2, cut)
        z3 = l_mul(z2, z, 2, cut)
        u = l_add(l_add(l_p_pow(x, 2, cut), x, 2, cut), z, 2, cut)  # `X^2 + X + Z`
        u4 = l_p_pow(l_p_pow(u, 2, cut), 2, cut)
        P1 = l_add(l_add(u4, z2, 2, cut), z3, 2, cut)               # `(X^2+X+Z)^4 + Z^2 + Z^3`
        P2 = u                                                      # `X^2 + X + Z`
        P3 = l_add(l_p_pow(u, 2, cut), z, 2, cut)                   # `(X^2+X+Z)^2 + Z`
        P4 = l_shift(z2, 4, cut)                                    # `t^4 * Z^2`
        P5 = z3                                                     # `Z^3`
        return [l_val(P1), l_val(P2), l_val(P3), l_val(P4), l_val(P5)]

    x1_specs = [
        ("exact Hensel root c_g(z)",        lambda N, pk, z, c: hensel_cg(z, c),                                ("cg",)),
        ("c_g + frac 1/2 wall (+t^{2N})",   lambda N, pk, z, c: l_add(hensel_cg(z, c), {2 * N: 1}, 2, c),       ("cg_half_wall",)),
        ("c_g + frac 1/2 + std 1",          lambda N, pk, z, c: l_add(hensel_cg(z, c), {2 * N: 1, 2 * N + 1: 1}, 2, c), ("cg_half_std", 1)),
        ("c_g + frac 3/4 (+t^{3N})",        lambda N, pk, z, c: l_add(hensel_cg(z, c), {3 * N: 1}, 2, c),       ("cg_scale", Fraction(3, 4))),
        ("c_g + int 1 (+t^{4N})",           lambda N, pk, z, c: l_add(hensel_cg(z, c), {4 * N: 1}, 2, c),       ("cg_scale", Fraction(1, 1))),
    ]

    def lift_S5(tag, s, pk, zH, d_exp, cutH):
        cg = hensel_cg(zH, cutH)
        kind = tag[0]
        if kind == "cg":
            return cg
        if kind == "cg_scale":
            return l_add(cg, {int(tag[1] * pk * s): 1}, 2, cutH)
        if kind == "cg_half_std":
            return l_add(cg, {2 * s: 1, 2 * s + tag[1]: 1}, 2, cutH)
        if kind == "cg_half_wall":
            return l_add(cg, {2 * s: 1, 2 * s + R0: 1}, 2, cutH)
        raise ValueError(tag)

    passed, fails = check_lift_system("S5: Hensel c_g + deg-4 shell", p, K, eval_S5, (N1, e0, cut1), H_regimes, x1_specs, lift_S5)
    assert not fails, f"S5 had failures: {fails}"


# ===========================================================================
# [S6] THE EVIL ADVERSARIAL KILLER HUNT: CAN WE BREAK POD 2's CASE (4) AT ALL?!
# ===========================================================================
def test_S6_evil_breaker_hunt():
    print("\n=== [S6] EVIL ADVERSARIAL BREAKER HUNT ON POD 2's `#244` CASE (4) ===")
    # WAIT A SECOND!! TRY THE TWO NASTIEST POSSIBLE EDGE CASES ON POD 2's `#244` ARCHITECTURE!!
    #
    # EVIL TEST 6A — WHAT IF `x_1` HAS `v(x_1 - c_g) = (a_0/p^j) * v(z_1)` WITH `a_0/p^j` HAVING
    # `j > K`?! Wait: `p^K >= D = max deg`, so `j <= K` ALWAYS for any Newton slope of a deg `<= D` poly!
    # **WAIT A SECOND!! STOP!! CHECK THAT!!**
    # What if a degree-`4` (`D = 4`, so `p^K = 4`, `K = 2`) polynomial has a **STAGE-2** slope of denominator **`8 = 2^3 > D = 4`**?!
    # **OH!! MY!! GOD!!!! STOP EVERYTHING!!!! CHECK THAT RIGHT NOW!!!!**
    # Look at `G_AS(Z, X) = X^2 + Z^2 X + Z^3` (DEGREE `D = 2`!! So `p^K >= D` ONLY gives `2^K = 2`, i.e., `K = 1`!!):
    # - Stage 1 slope: `3/2` (denom `2 = 2^1`) -> `x = Z^{3/2}` cancels `Z^3`, leaving `Z^{7/2}`!
    # - **Stage 2 slope: `7/4` (denom `4 = 2^2 > D = 2`!!)** -> `x = Z^{3/2} + Z^{7/4}` cancels `Z^{7/2}`, leaving `Z^{15/4}`!
    # - **Stage 3 slope: `15/8` (denom `8 = 2^3 > D = 2`!!)** -> `x = Z^{3/2} + Z^{7/4} + Z^{15/8}` leaves `Z^{31/8}`!
    # **NOW CHECK WHAT HAPPENS AT `K = 1` (`p^K = 2`, `z_1 = t^{2N} (1 + t^{e_0})`):**
    # At `z_1 = t^{2N} (1 + t^{e_0})` (`e_0` ODD, `R_0 <= e_0 < R << N`):
    # Because `e_0` is ODD, `x_1 = t^{3N}` ALREADY hits the wall `6N + e_0` (`< 7N = (7/2) v(z_1)`!!)!
    # SO AT `z_1`, `x_1` CAN **NEVER** REACH STAGE 2 (`7/4`) BECAUSE `e_0 < N` BLOCKS IT AT `3 v(z_1) + e_0`!!
    # **WAIT A SECOND!!**
    # DOES `eta = 1 + t^{e_0}` (`e_0 < R << N`) BLOCK STAGE-2 SLOPES FOR **EVERY** POLYNOMIAL OF DEGREE `<= D`?!
    # CHECK `P(Z, X) = X^4 + Z^2 + Z^3` AT `z_1 = t^{4N}(1 + t^{e_0})`!
    #   - Stage 1 (`X = t^{2N}`): `X^4 + Z^2 + Z^3 = t^{8N + 2 e_0} + t^{12N}` -> BLOCKED AT `8N + 2 e_0 < 12N`!!
    # CHECK `P(Z, X) = X^2 + Z^2 X + Z^3` AT `z_1 = t^{2N}(1 + t^{e_0})`!
    #   - Stage 1 (`X = t^{3N}`): `X^2 + Z^2 X + Z^3 = t^{6N + e_0} + t^{7N}` -> BLOCKED AT `6N + e_0 < 7N`!!
    # **WHAT ABOUT A POLYNOMIAL WHERE THE `e_0` TERM CANCELS AT STAGE 1?!**
    #   HOLD EVERYTHING!! CAN `Z`'s `(1 + t^{e_0})` FACTOR **CANCEL** AT STAGE 1 SO `x_1` REACHES STAGE 2 (`denom > p^K`)?!
    #   THINK!!
    #   Take `P(Z, X) := (X^2 + Z^2 X + Z^3)`? No, `Z^3 = W^6(1+t^{e_0})^3 = W^6(1 + t^{e_0} + ...)` does NOT cancel `t^{e_0}`!
    #   **WAIT A SECOND!! TAKE `Z^2` INSTEAD OF `Z^3`!!**
    #   Look at `Q(Z, X) := X^2 + Z^2 X + Z^4`? That factors (`Z^4` is a square)!
    #   **TAKE `Q_evil(Z, X) := X^2 + Z^3 X + Z^4` (`p = 2`, degree `D = 2`)?!**
    #   CHECK `Q_evil(Z, X) = X^2 + Z^3 X + Z^4`!!
    #   Put `X = Z^2 + Y`: `Q_evil = (Z^4 + Y^2) + Z^3(Z^2 + Y) + Z^4 = Y^2 + Z^3 Y + Z^5`!!
    #   Wait: `Z^2` is ALREADY in `F`, so `c_g = Z^2` is the `F`-center!
    #   **NOW TAKE `Q_evil2(Z, X) := X^4 + Z^3 X^2 + Z^6`? Wait: `Z^6 = (Z^{3/2})^4` — STILL HAS `(1 + t^{e_0})^6 = 1 + t^{2 e_0} + t^{4 e_0} + t^{6 e_0}` (`2 e_0` STILL BLOCKS IT!!)!**
    #   **WAIT A SECOND!! WHAT ABOUT `(1 + t^{e_0})^4 = 1 + t^{4 e_0}`?!**
    #   NO! `4 e_0` is STILL `< 4 R << N` — SO `t^{4 e_0}` STILL BLOCKS STAGE 2!!
    #   **THE ONLY WAY `(1 + t^{e_0})^m` DOES NOT BLOCK STAGE 2 IS IF `(1 + t^{e_0})^m` IS AN EXACT `p^j`-TH POWER — WHICH MEANS `p^j | m`, WHICH MEANS `Z^{m / p^j}` IS ALREADY AN INTEGER POWER OF `Z` (IN `F`, ALREADY ABSORBED INTO THE `F`-CENTER `c_g`!!)**!!
    print("  [6A STAGE-2 DENOM AUDIT]: Testing `Q_6a(Z, X) = X^4 + Z^5 X + Z^6` (slope `3/2`, `2 | 6` so `(1+t^{e_0})^6 = 1 + t^{2e_0} + ...`!):")
    N1, e0, cut1 = 40, 13, 1600
    z1 = {4 * N1: 1, 4 * N1 + e0: 1}  # `v(z1) = 160`
    z6 = l_pow(z1, 6, 2, cut1)
    z5 = l_pow(z1, 5, 2, cut1)
    # At `x1 = t^{6N} = t^{240}`: `x1^4 = t^{960}` cancels `z6`'s leading `t^{960}`, leaving `t^{960 + 2*e0} = t^{986}` (`<< v(z5*x1) = 1040`!)
    x1 = {6 * N1: 1}
    val_q6a = l_val(l_add(l_add(l_p_pow(l_p_pow(x1, 2, cut1), 2, cut1), l_mul(z5, x1, 2, cut1), 2, cut1), z6, 2, cut1))
    print(f"    v(Q_6a(z1, t^{6*N1})) = {val_q6a} = 6*v(z1) + 2*e0 = {6*4*N1 + 2*e0} << v(z5*x1) = {26*N1} (BLOCKED before Stage 2!)")
    assert val_q6a == 6 * 4 * N1 + 2 * e0

    # EVIL TEST 6B — **HOLD EVERYTHING!! CHECK THIS POTENTIAL REAL BUG IN POD 2's CASE (4)!!**
    # Look at Pod 2's `#244` Step (2) + Step (4):
    #   "prefix-matching `eta == 1 (mod t_K^{R_0})` avoiding `(1 :: vsB)` mod `p`-th powers mod `t_K^R`"
    #   "fractional `a_0/p^j` shell using `p^j` residue-class non-cancellation + `v(eps) in [R_0, R)` affine matching"
    # **WAIT A SECOND!! TEST WHAT HAPPENS WHEN `z_1 = t^{p^K N} * eta` HAS `eta = 1 + t^{e_0}` (`R_0 <= e_0 < R`)**
    # **AND `P(Z, X)` IS A POLYNOMIAL WITH *TWO* COMPETING TERMS AT THE *SAME* `a_0/p^j` SHELL, ONE OF WHICH HAS A `t`-COEFFICIENT `u_0 in O_{K_0}^x`!!**
    # Example (`p = 2, K = 2`):
    #   `P_1(Z, X) = X^2 + (1 + t^2) * Z`   (NOTE: `1 + t^2 = (1 + t)^2` IS AN EXACT SQUARE IN `K_0`!!)
    #   `P_2(Z, X) = X^2 + Z`
    # CHECK `x_1 = (1 + t) * t^{2N}` AT `z_1 = t^{4N} * (1 + t^{e_0})`!!
    #   - `P_1(z_1, x_1) = (1+t^2)*t^{4N} + (1+t^2)*t^{4N}*(1+t^{e_0}) = (1+t^2)*t^{4N + e_0}` -> **`v(P_1) = 4N + e_0`**!
    #   - `P_2(z_1, x_1) = (1+t^2)*t^{4N} + t^{4N}*(1+t^{e_0}) = t^{4N + 2} + ...` -> **`v(P_2) = 4N + 2`**!
    # NOW CHECK WHAT HAPPENS IF `P_1(Z, X) = X^2 + u * Z` WHERE `u = 1 + t + t^2 + t^6 + ... in O_{K_0}^x` IS **NOT** A SQUARE (`u = (1 + t + t^3 + ...)^2 + t`!),
    # vs `u = 1 + t^2 + t^6 + ...` IS AN **EXACT SQUARE** `u = a^2` IN `K_0`!!
    #   - If `u = a^2` (`a in O_{K_0}^x`), then at `z = s^4`, `x_0 = sigma(a) * (1 + t^{R_0}) * s^2` gives:
    #       `v(P_1(z, x_0)) = 4*s + 2*R_0 > 4*s + 2 = v(P_2(z, x_0))`!
    #   - **WAIT A SECOND!! WHAT IF `u = a^2 + t^{e_0}` (`u` IS A NON-SQUARE IN `K_0` WHOSE FIRST ODD DEFECT HAPPENS TO BE AT `e_0`!!)??**
    #     NO! `R_0` is chosen GREATER than the finite square-defect of EVERY finite-defect coeff `u` in `phi`,
    #     AND `eta` avoids `(1 :: vsB)` mod `p`-th powers mod `t_K^R`!
    #     **WAIT A SECOND!! STOP EVERYTHING!! CHECK `vsB` IN POD 2's STEP (2)!!**
    #     WHAT IF `P_1(Z, X) = X^2 + u_1 * Z` WHERE **`u_1 = 1 + t^{25}`** (A NON-SQUARE UNIT IN `K_0` WITH FINITE DEFECT `25`!)
    #     AND `e_0` WAS CHOSEN `= 25` (SO `u_1 * eta = (1 + t^{25})^2 = 1 + t^{50}` BECAME A **SQUARE** MOD `t^{50}`!!)?!
    #     Check: `eta` avoids `u_1^{-1}` mod squares mod `t_K^R` ONLY IF `u_1^{-1}` IS IN `vsB` — OR IF `R_0 > 25`!!
    #     **SO `R_0` MUST BE CHOSEN STRICTLY LARGER THAN THE `p^K`-POWER DEFECT DEPTH OF EVERY NON-`p^K`-TH-POWER COEFFICIENT `c` APPEARING IN `P_j` (NOT JUST `v_t(c)`!!)!**
    #     CHECK THAT NUMERICALLY RIGHT NOW!!
    print("\n  [6B CRITICAL `R_0` BOUND CATCH!!] Testing `P_1(Z, X) = X^2 + u_1*Z` with `u_1 = 1 + t^{25}` (v_t(u_1) = 0, square-defect = 25!):")
    u1 = {0: 1, 25: 1}  # unit! v_t(u1) = 0, YET square-defect of u1 is 25!!
    # If a naive proof picks `R_0 = 10` (only > `v_t(u1) = 0`!) and `e_0 = 25` (`eta = 1 + t^{25}`):
    # Then `u1 * eta = 1 + t^{50}` IS A SQUARE mod `t^{50}`!!
    z1_bad = {4 * N1: 1, 4 * N1 + 25: 1}
    x1_bad = {2 * N1: 1, 2 * N1 + 25: 1}  # `(t^{2N} + t^{2N+25})^2 = t^{4N} + t^{4N+50} == u1 * z1_bad` EXACTLY!!
    res_bad = l_add(l_p_pow(x1_bad, 2, cut1), l_mul(u1, z1_bad, 2, cut1), 2, cut1)
    # Whereas at `z = s^4` in `H*`, `u1 * s^4 = (1 + t^{25}) * s^4` has MAX `v(X^2 + u1*z) = 4*s + 25` (NEVER > 4*s + 25!!)!
    # So the formula `v(X^2 + u1*Z) > v(Z) + 30` is TRUE at `z1_bad` (`v = INF`!) and **IMPOSSIBLE** at `z = s^4` (`max v = v(z) + 25`)!!
    print(f"    At naive `eta = 1 + t^{25}` (colliding with u1's square-defect 25): v(x1^2 + u1*z1) = {l_val(res_bad)} (EXACT ROOT!!)")
    print(f"    At `z = s^4` in H*: max_x v(x^2 + u1*z) = v(z) + 25 -> `v(x^2 + u1*z) > v(z) + 30` FAILS TO LIFT!!")
    assert l_val(res_bad) >= cut1
    # NOW CHECK THE FIX: `R_0 > 25` (e.g. `R_0 = 30`, `e_0 = 31`)!
    z1_good = {4 * N1: 1, 4 * N1 + 31: 1}
    # At `z1_good`, `u1 * z1_good = t^{4N}*(1 + t^{25} + t^{31} + t^{56})`, whose square-defect is STILL `25` (`min(25, 31) = 25`),
    # matching `z = s^4` (`25`) IDENTICALLY!!
    u1_z1g = l_mul(u1, z1_good, 2, cut1)
    x1_opt = {e // 2: c for e, c in u1_z1g.items() if e % 2 == 0}
    max_v_good = l_val(l_add(l_p_pow(x1_opt, 2, cut1), u1_z1g, 2, cut1)) - 4 * N1
    print(f"    WITH FIX `R_0 = 30 > defect(u1) = 25` (`e_0 = 31`): max v(x^2 + u1*z1) - v(z1) = {max_v_good} == 25 (EXACT MATCH WITH H*!!)")
    assert max_v_good == 25

    # EVIL TEST 6C — **NOW CHECK `p^2`-POWER DEFECT FOR DEGREE-4 POLYNOMIALS (`u_2 = 1 + t^{26}`, SQUARE BUT NOT 4TH POWER!!)**
    # `u_2 = 1 + t^{26} = (1 + t^{13})^2` IS A SQUARE IN `K_0`, YET ITS **4TH-POWER DEFECT** IS `26`!
    # Look at `P(Z, X) = X^4 + u_2 * Z`:
    #   - At `z = s^4` in `H*`: `max_x v(X^4 + u_2 * s^4) = 4*s + 26`!
    #   - If `eta = 1 + t^{26}` (`26` is EVEN, wait: `eta` avoids SQUARES, so `eta = 1 + t^{13}` has `eta^2 = 1 + t^{26}`!
    #     Wait: `u_2 * eta = (1 + t^{26})*(1 + t^{13}) = 1 + t^{13} + t^{26} + t^{39}` has defect `13 < 26`!
    #     WHAT IF `P(Z, X) = X^4 + u_2 * Z^2`?!
    #     Then `u_2 * z_1^2 = (1 + t^{26}) * t^{8N} * (1 + t^{2 e_0})`!
    #     IF `e_0 = 13` (`2 e_0 = 26`!!), THEN `u_2 * eta^2 = (1 + t^{26})^2 = 1 + t^{52}` BECOMES A **4TH POWER** MOD `t^{52}`!!)
    print("\n  [6C SECOND CRITICAL `R_0` CATCH!!] Testing `P(Z, X) = X^4 + u_2*Z^2` with `u_2 = (1 + t^{13})^2` (4th-power defect = 26!):")
    u2 = {0: 1, 26: 1}  # exact square `(1+t^{13})^2`, NOT a 4th power!
    z1_bad2 = {4 * N1: 1, 4 * N1 + 13: 1}  # `e_0 = 13` (ODD, avoids squares!) -> `eta^2 = 1 + t^{26} == u2`!!
    z1_bad2_sq = l_p_pow(z1_bad2, 2, cut1)
    # `u2 * z1_bad2^2 = t^{8N} * (1 + t^{52}) = (t^{2N} + t^{2N+13})^4`!! EXACT 4TH POWER!!
    x1_bad2 = {2 * N1: 1, 2 * N1 + 13: 1}
    res_bad2 = l_add(l_p_pow(l_p_pow(x1_bad2, 2, cut1), 2, cut1), l_mul(u2, z1_bad2_sq, 2, cut1), 2, cut1)
    print(f"    At `eta = 1 + t^{13}` (EVEN THOUGH `eta` avoids squares!): `u2 * z1^2` has EXACT 4th root -> v(P) = {l_val(res_bad2)} (INF!!)")
    print(f"    At `z = s^4` in H*: `u2 * s^8 = (1+t^{26})*s^8` has MAX v(X^4 + u2*z^2) = 2*v(z) + 26 -> FAILS TO LIFT!!")
    assert l_val(res_bad2) >= cut1
    # FIX: `R_0 > 26` (strictly greater than ALL `p^K`-th power defect depths of all nonzero `K_0`-leading-coeffs of `P_i`!!)!
    z1_good2 = {4 * N1: 1, 4 * N1 + 31: 1}
    u2_z1g2 = l_mul(u2, l_p_pow(z1_good2, 2, cut1), 2, cut1)
    x1_opt2 = {e // 4: c for e, c in u2_z1g2.items() if e % 4 == 0}
    max_v_good2 = l_val(l_add(l_p_pow(l_p_pow(x1_opt2, 2, cut1), 2, cut1), u2_z1g2, 2, cut1)) - 8 * N1
    print(f"    WITH FIX `R_0 = 30 > 4th-power-defect(u2) = 26` (`e_0 = 31`): max v(X^4 + u2*z1^2) - 2*v(z1) = {max_v_good2} == 26 (EXACT MATCH!!)")
    assert max_v_good2 == 26

    # EVIL TEST 6D — **CHECK WHAT HAPPENS WHEN `z = s^{p^K} (1 + delta_1)` HAS `delta_1 != 0` WITH `v(delta_1) < v(s)` AND `x_1 = s^2`!!**
    # Wait: in `[S1]`–`[S5]`, `H2` had `d = 51` (`R_0 = 10 < 51 < s = 120`) and ALL 5 SYSTEMS PASSED 100%!
    # WHY DID `x_0 = s^2 + t^{R_0} * s^2` WORK EVEN IN `H2` (`d = 51`)?!
    # Because `v(t^{R_0} * s^2)^2 = 4*s + 2*R_0 = 4*s + 20 < 4*s + 51 = 4*s + v(delta_1)`!!
    # Since `delta_1 in m_w(H*)`, `v(delta_1) > M` FOR EVERY STANDARD INTEGER `M in N` — IN PARTICULAR `v(delta_1) > p^K * R_0` ALWAYS!!
    # **SO `x_0 = c_g(z) + t^{R_0} * s^{a_0}` ALWAYS COMPLETELY SCREENS `delta_1` IN EVERY `H*`-REGIME (H1, H2, H3)!!**
    print("\n  [6D STRUCTURAL INSIGHT]: Because `delta_1 in m_w(H*)` satisfies `v(delta_1) > M` for ALL standard `M in N`,")
    print("    `x_0 = c_g(z) + t^{R_0} * s^{a_0}` gives excess `p^j * R_0 < v(delta_1)`, COMPLETELY SCREENING `delta_1`!!")
    print("    HOWEVER, notice the ONE subtle requirement caught in [6B] & [6C]:")
    print("    `R_0` MUST exceed the `p^K`-th-power defect depth of EVERY non-`p^K`-th-power `K_0`-leading-coeff (and `p^j`-th power")
    print("    relations among coeffs of `P_i`), NOT just their valuations `v_t`! Once `R_0` exceeds those finitely many")
    print("    finite defect depths (which exist by spherical completeness of `K_0`!), `eta == 1 (mod t_K^{R_0})` CANNOT")
    print("    accidentally cancel ANY `u_j`'s `p^K`-th-power defect!")


if __name__ == "__main__":
    test_S1()
    test_S2()
    test_S3()
    test_S4()
    test_S5()
    test_S6_evil_breaker_hunt()
    print("\nALL WAVE 12 EXP03 POD 2 CASE (4) ADVERSARIAL AUDIT CHECKS PASSED!")
