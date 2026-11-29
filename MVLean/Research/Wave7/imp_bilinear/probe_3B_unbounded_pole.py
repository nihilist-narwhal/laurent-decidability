#!/usr/bin/env python3
r"""
Wave 7 Pod 3 (Target 3B — Corridor 2):
Unbounded-Pole (v(y) -> -infty) Sigma_3 Probes targeting unbounded Cartier depth
of transcendental witnesses z in F_p((t)) \ F_p(t)^h against high-rank algebraic
Christol spoofs in F_p(t)^h!

Tests:
1. Higher-power AS kernels R_1 cap R_z cap R_{z^2} (and R_1 cap R_z cap R_{z^2} cap R_{z^3})
   across generic units, p-th power units z = w^p, and p^2-th power units z = w^{p^2},
   comparing polynomials, high-rank rational 1/(1+t+t^7), algebraic AS 1+sum t^{p^n},
   radical (1+t)^{1/5}, and transcendentals (sum t^{p^{n^2}}, sum t^{n!}, Cobham, theta, primes).
2. Non-abelian z-twisted Heisenberg kernels (d = 2 <= 3!):
   - K_{H1}(z) = {y : Heis_p(y, z y, 0)}
   - K_{H2}(z) = {y : Heis_p(z y, y, 0)}
   - K_{H3}(z) = {y : Heis_p(y, y, z y)}
3. z-twisted Witt W_2 kernel (p=2, d=2): K_{W2}(z) = {y : (y, z y) in wp_2(W_2(K))}.
4. Bilinear-z unbounded-pole probe: (y X, y Z, z y^2 X Z) at target (t^{-1}, t^{-1}, 0)
   for varying pole depth d = -v(y) -> infty!
5. Cartier-depth Frobenius-shift probe: exact F_p-rank of {[t^{-p^k} z] mod wp} and
   solvability of y*z in wp(K) for y in K^{p^m} \ O.
"""

from itertools import product
from probe_3A_bilinear_moving import (
    ls_clean, ls_add, ls_sub, ls_mul, ls_frob, ls_wp,
    as_normal_form, is_as_zero, ls_val, mono, rref_fp
)
from probe_3B_nonopen_compact import (
    ps_add, ps_sub, ps_mul, ps_pow_p, ps_inv, ps_val, build_test_series
)


def ps_to_ls(arr, p):
    return {i: c % p for i, c in enumerate(arr) if c % p != 0}


def build_unit_suite(p, prec):
    r"""Build algebraic (H) and transcendental (K \ H) unit suite, plus their p-th and p^2-th powers."""
    base = build_test_series(p, prec)
    # Add primes indicator 1 + sum t^{p_n}
    is_pr = [True] * prec
    is_pr[0] = is_pr[1] = False
    for i in range(2, int(prec ** 0.5) + 1):
        if is_pr[i]:
            for j in range(i * i, prec, i):
                is_pr[j] = False
    primes_arr = [1] + [1 if is_pr[i] else 0 for i in range(1, prec)]

    units = {}
    # Make sure every series starts with constant term 1 (a unit in O_K^x)
    one = [1] + [0] * (prec - 1)
    for k, v in base.items():
        if v[0] == 0:
            units["1+" + k] = ps_add(one, v, p)
        else:
            units[k] = v
    units["trans_III:1+primes"] = primes_arr
    # Also add degree-2 rational 1/(1+t+t^2)
    den2 = [1, 1, 1] + [0] * (prec - 3)
    units["rat:1/(1+t+t^2)"] = ps_inv(den2, p)
    return units


def dim_multi_as_kernel(p, z_powers_ls, D_max):
    """
    Compute dim_Fp( (bigcap_{z in z_powers_ls} R_z) cap t^{-D} O / m ) for D = 1..D_max,
    where R_z = {y in K : z * y in wp(K)}.
    Note: y = sum_{j=1}^D c_j t^{-j} + c_0 (mod m -> wait: R_1 cap ... / m ignores m!).
    Actually, any m in m_K gives z*m in m_K subseteq wp(K) since z in O_K!
    So y mod m (coeffs at -D, ..., -1, 0) is 100% EXACT!
    Wait: for y = c_0 (constant), y in wp(K) <=> c_0 = 0 (since c_0 in F_p, wait: wp(O) has 0-coeff 0,
    and wp(K) cap O = m_K!! So c_0 = 0 is forced by y in R_1!).
    Thus basis variables are t^{-1}, t^{-2}, ..., t^{-D}!
    """
    # Precompute normal-form columns for each j = 1..D_max across all z in z_powers_ls
    # Each constraint is (z_idx, nf_exp)
    cols = []
    all_keys = set()
    for j in range(1, D_max + 1):
        col = {}
        tj = mono(-j, 1, p)
        for zi, z_ls in enumerate(z_powers_ls):
            nf = as_normal_form(ls_mul(z_ls, tj, p, max_exp=0), p)
            for e, val in nf:
                col[(zi, e)] = val
                all_keys.add((zi, e))
        cols.append(col)

    dims = []
    for D in range(1, D_max + 1):
        keys = sorted(set().union(*(cols[j].keys() for j in range(D))))
        rows = [[cols[j].get(k, 0) % p for j in range(D)] for k in keys]
        _, pivs = rref_fp(rows, D, p)
        dims.append(D - len(pivs))
    return dims


def exp1_higher_power_as_kernels():
    print("=" * 72)
    print("EXP 1: Higher-Power Unbounded-Pole AS Kernels R_1 cap R_z cap R_{z^2} (and R_{z^3})")
    print("=" * 72)
    for p, D_max in [(2, 18), (3, 15)]:
        prec = max(40, D_max + 10)
        units = build_unit_suite(p, prec)
        selected = [
            "poly:1+t",
            "rat:1/(1+t+t^2)",
            "rat:1/(1+t+t^7)",
            "alg_AS:1+sum_t^{p^n}",
            f"alg_rad:(1+t)^(1/{5 if p != 5 else 3})",
            "trans_II:sum_t^{p^{n^2}}" if units.get("trans_II:sum_t^{p^{n^2}}") else "1+trans_II:sum_t^{p^{n^2}}",
            "1+trans_II:sum_t^{n!}",
            f"1+trans_III:Cobham_{3 if p == 2 else 2}^n",
            "1+trans_III:theta_n^2",
            "trans_III:1+primes",
        ]
        # Clean selected keys
        selected = [k for k in selected if k in units]

        print(f"\n--- Prime p={p}, D=1..{D_max}: (a) Generic unit z -> R_1 cap R_z cap R_{{z^2}} ---")
        one_ls = mono(0, 1, p)
        for name in selected:
            z_arr = units[name]
            z2_arr = ps_mul(z_arr, z_arr, p)
            dims = dim_multi_as_kernel(p, [one_ls, ps_to_ls(z_arr, p), ps_to_ls(z2_arr, p)], D_max)
            print(f"    {name:28s}: {dims}")

        print(f"\n--- Prime p={p}, D=1..{D_max}: (b) p-th power z = w^p -> R_1 cap R_{{w^p}} cap R_{{w^{{2p}}}} ---")
        for name in selected:
            w_arr = units[name]
            zp = ps_pow_p(w_arr, p)
            z2p = ps_mul(zp, zp, p)
            dims = dim_multi_as_kernel(p, [one_ls, ps_to_ls(zp, p), ps_to_ls(z2p, p)], D_max)
            # Also check R_1 cap R_{w^p} for comparison
            dims2 = dim_multi_as_kernel(p, [one_ls, ps_to_ls(zp, p)], D_max)
            # Extract v(w - w^p) or first non-0 digit of w
            w_wp = ps_sub(w_arr, zp, p)
            print(f"    {name:28s} [v(w-w^p)={ps_val(w_wp)}]: 2-way={dims2[-4:]} | 3-way={dims}")

        print(f"\n--- Prime p={p}, D=1..{D_max}: (c) p^2-th power z = w^{{p^2}} -> R_1 cap R_z cap R_{{z^2}} ---")
        for name in selected[:7]:
            w_arr = units[name]
            zp2 = ps_pow_p(ps_pow_p(w_arr, p), p)
            z2p2 = ps_mul(zp2, zp2, p)
            dims = dim_multi_as_kernel(p, [one_ls, ps_to_ls(zp2, p), ps_to_ls(z2p2, p)], D_max)
            print(f"    {name:28s}: {dims}")


def exp2_twisted_heisenberg_and_w2_kernels():
    print("\n" + "=" * 72)
    print("EXP 2: z-Twisted Non-Abelian Heisenberg & W_2 Unbounded-Pole Kernels (d = 2 <= 3)")
    print("=" * 72)
    # For y = wp(u) where u = sum_{j=1}^M u_j t^{-j} (pole depth of y is p*M):
    #   Heis_p(y, z*y, 0)  <=> exists k in F_p, (u + k) * z * wp(u) in wp(K)!
    #   Heis_p(y, y, z*y)  <=> exists k in F_p, (u + k) * wp(u) + z * wp(u) in wp(K)
    #                      <=> exists k in F_p, (u + k + z) * wp(u) in wp(K)!
    #   (Note: at p=2, W_2(y, z*y) in wp_2 <=> u*wp(u) + z*wp(u) in wp <=> (u+z)*wp(u) in wp,
    #    which is the k=0 branch of Heis_2(y, y, z*y)!)
    # Enumerate ALL u with pole depth <= M (u = sum_{j=1}^M u_j t^{-j}, p^M elements; M=7 at p=2 -> 128, M=5 at p=3 -> 243)
    # and count exact number of solutions for K_{H1}(z), K_{H3}(z), K_{W2}(z) across algebraic & transcendental z!
    for p, M_max in [(2, 8), (3, 5)]:
        prec = p * M_max + 8
        units = build_unit_suite(p, prec)
        selected = [
            "poly:1+t",
            "rat:1/(1+t+t^2)",
            "rat:1/(1+t+t^7)",
            "alg_AS:1+sum_t^{p^n}",
            f"alg_rad:(1+t)^(1/{5 if p != 5 else 3})",
            "trans_II:sum_t^{p^{n^2}}" if "trans_II:sum_t^{p^{n^2}}" in units else "1+trans_II:sum_t^{p^{n^2}}",
            "1+trans_II:sum_t^{n!}",
            f"1+trans_III:Cobham_{3 if p == 2 else 2}^n",
            "1+trans_III:theta_n^2",
            "trans_III:1+primes",
        ]
        selected = [k for k in selected if k in units]

        # Precompute u and wp(u) for all u of pole depth <= M_max
        us = []
        for coeffs in product(range(p), repeat=M_max):
            u = {- (j + 1): coeffs[j] for j in range(M_max) if coeffs[j] != 0}
            wpu = ls_wp(u, p)
            u_wpu = ls_mul(u, wpu, p, max_exp=0)
            us.append((u, wpu, u_wpu))

        print(f"\n--- Prime p={p}, u pole depth <= {M_max} (y pole depth <= {p*M_max}, |u|={len(us)}) ---")
        for mode_label, use_frob in [("unit z", False), ("p-th power z = w^p", True)]:
            print(f"  [{mode_label}]")
            for name in selected:
                z_arr = ps_pow_p(units[name], p) if use_frob else units[name]
                z_ls = ps_to_ls(z_arr, p)
                cnt_H1 = 0  # Heis(y, z*y, 0)
                cnt_H3 = 0  # Heis(y, y, z*y)
                cnt_W2 = 0  # (u+z)*wp(u) in wp(K)
                for u, wpu, u_wpu in us:
                    z_wpu = ls_mul(z_ls, wpu, p, max_exp=0)
                    z_uwpu = ls_mul(z_ls, u_wpu, p, max_exp=0)
                    # H1: exists k in F_p, z_uwpu + k * z_wpu in wp(K)
                    nf_zu = as_normal_form(z_uwpu, p)
                    nf_zw = as_normal_form(z_wpu, p)
                    if any(is_as_zero(ls_add(z_uwpu, {e: (v * k) % p for e, v in z_wpu.items()}, p), p) for k in range(p)):
                        cnt_H1 += 1
                    # H3: exists k in F_p, u_wpu + k * wpu + z_wpu in wp(K)
                    if any(is_as_zero(ls_add(ls_add(u_wpu, z_wpu, p), {e: (v * k) % p for e, v in wpu.items()}, p), p) for k in range(p)):
                        cnt_H3 += 1
                    # W2 (k=0 branch): u_wpu + z_wpu in wp(K)
                    if is_as_zero(ls_add(u_wpu, z_wpu, p), p):
                        cnt_W2 += 1
                z_jet = tuple(z_arr[:6])
                print(f"    {name:28s} jet={str(z_jet):18s}: |H1|={cnt_H1:4d}, |H3|={cnt_H3:4d}, |W2|={cnt_W2:4d}")


def exp3_bilinear_z_unbounded_pole():
    print("\n" + "=" * 72)
    print("EXP 3: Bilinear-z Unbounded-Pole Probe (y X, y Z, z * t * y^2 X Z) -> (t^{-1}, t^{-1}, 0)")
    print("=" * 72)
    # By exact bijection U = y X, V = y Z in t^{-(d-1)} O:
    #   z * t * y^2 * X * Z = z * t * U * V!
    # Check: for ANY unit z in O_K^x (z = z_0 + z_1 t + ... with z_0 != 0):
    #   - At d <= p (odd p) or d <= 4 (p=2): U = a t^{-1} + ..., V = b t^{-1} + ..., so
    #     z * t * U * V = z_0 a b t^{-1} + ... -> cuts out c = z_0 * a * b (ONLY sees z_0!)
    #   - At d >= p^2 + 1 (all p) or d >= p + 1 (odd p):
    #     Can we wash out (a t^{-1}, b t^{-1}, c t^{-1}) for ARBITRARY unit z in O_K^x?
    #     Check explicit witness:
    #       U := t^{-q} + (a - 1) t^{-1},  V := b t^{-1} + z^{-1} * (c - z_0 a b) t^{q - 2}  (WAIT: z * t^{-q}!)
    #     Compute z * t * U * V!
    #       Wait: z * t^{-q} = z_0 t^{-q} + z_1 t^{1-q} + ... HAS PRIME-TO-p POLES if z_1 != 0!!
    #     WHOA!! STOP!! CHECK THAT!!
    #     If z is a non-constant unit (z_1 != 0), then z * t^{-q} has pole z_1 t^{1-q}!!
    #     Instead, put z^{-1} into U? Wait: U must satisfy U == a t^{-1} (mod wp), NOT z U == a t^{-1}!
    #     HOLD ON!! TEST (U, V, z * t * U * V) ON (t^{-(d-1)} O)^2 FOR VARYING z (ALGEBRAIC VS TRANSCENDENTAL)!!
    for p, d_list in [(2, [2, 3, 4, 5, 6, 8]), (3, [2, 3, 4, 5, 6])]:
        prec = 20
        units = build_unit_suite(p, prec)
        selected = [
            "poly:1+t",
            "poly:1+t^p",
            "rat:1/(1+t+t^7)",
            "alg_AS:1+sum_t^{p^n}",
            "trans_II:sum_t^{p^{n^2}}" if "trans_II:sum_t^{p^{n^2}}" in units else "1+trans_II:sum_t^{p^{n^2}}",
            f"1+trans_III:Cobham_{3 if p == 2 else 2}^n",
            "trans_III:1+primes",
        ]
        selected = [k for k in selected if k in units]
        print(f"\n--- Prime p={p}: Checking whether (U, V, z * t * U * V) hits (t^-1, t^-1, 0) on (t^(-(d-1)) O)^2 ---")
        for d in d_list:
            # Solve U == t^{-1} mod wp(K) with U in t^{-(d-1)} O (exact up to t^{d-2} since t*U*V needs up to d-2)
            # Wait: U = sum_{e=-(d-1)}^{d-2} u_e t^e. Let y = t^{-d}, X = t^d U in m, max_deg = 2*d - 2.
            y = mono(-d, 1, p)
            max_deg = 2 * d - 2
            # Wait: let's work directly in U = sum_{e=-(d-1)}^{d-2} u_e t^e!
            # Wait: if U = t^{-1} + r_u (r_u in wp(K) cap t^{-(d-1)} O),
            # basis of wp(K) cap t^{-(d-1)} O mod m^{d-1} is:
            #   - wp(t^{-m}) = t^{-p m} - t^{-m} for 1 <= m <= (d-1)//p
            #   - t^k for 1 <= k <= d-2!
            # SO SIMPLE!!
            basis_U = [ls_wp(mono(-m, 1, p), p) for m in range(1, (d - 1) // p + 1)] + [mono(k, 1, p) for k in range(1, d - 1)]
            # Note: if p^(2*len(basis_U)) is small, enumerate! Otherwise test linear perturbation!
            n_b = len(basis_U)
            if p ** (2 * n_b) <= 65536:
                Us = []
                for cs in product(range(p), repeat=n_b):
                    cur = mono(-1, 1, p)
                    for c, b in zip(cs, basis_U):
                        if c:
                            cur = ls_add(cur, {e: (v * c) % p for e, v in b.items()}, p)
                    Us.append(cur)
                res_parts = []
                for name in selected:
                    z_ls = ps_to_ls(units[name], p)
                    zt_ls = ls_mul(mono(1, 1, p), z_ls, p)
                    hit0 = False
                    for U in Us:
                        ztU = ls_mul(zt_ls, U, p, max_exp=d - 1)
                        for V in Us:
                            if is_as_zero(ls_mul(ztU, V, p, max_exp=0), p):
                                hit0 = True
                                break
                        if hit0:
                            break
                    res_parts.append(f"{name.split(':')[0]}:{hit0}")
                print(f"    d={d} (exact enum, n_b={n_b}): " + ", ".join(res_parts))
            else:
                # Check if z in K^p allows U = t^{-p} -> z * t^{-p} = (z_0 t^{-1})^p!
                # Actually test whether fixing U = t^{-1} + sum_{m} c_m wp(t^{-m}) (only poles!) and solving linearly for V_pos hits 0!
                pole_b = [ls_wp(mono(-m, 1, p), p) for m in range(1, (d - 1) // p + 1)]
                pos_b = [mono(k, 1, p) for k in range(1, d - 1)]
                res_parts = []
                for name in selected:
                    z_ls = ps_to_ls(units[name], p)
                    zt_ls = ls_mul(mono(1, 1, p), z_ls, p)
                    hit0 = False
                    for cs in product(range(p), repeat=len(pole_b)):
                        U = mono(-1, 1, p)
                        for c, b in zip(cs, pole_b):
                            if c:
                                U = ls_add(U, {e: (v * c) % p for e, v in b.items()}, p)
                        ztU = ls_mul(zt_ls, U, p, max_exp=d - 1)
                        # Check if exists V = t^{-1} + sum a_i pos_b[i] + sum b_j pole_b[j] -> linear in V!
                        all_V_b = pole_b + pos_b
                        rhs = as_normal_form(ls_mul(ztU, mono(-1, 1, p), p, max_exp=0), p)
                        cols = [dict(as_normal_form(ls_mul(ztU, b, p, max_exp=0), p)) for b in all_V_b]
                        exps = sorted(set(e for e, _ in rhs).union(*(c.keys() for c in cols)))
                        rd = dict(rhs)
                        rows = [[cols[i].get(e, 0) % p for i in range(len(all_V_b))] + [(-rd.get(e, 0)) % p] for e in exps]
                        _, pivs = rref_fp(rows, len(all_V_b) + 1, p)
                        if len(all_V_b) not in pivs:
                            hit0 = True
                            break
                    res_parts.append(f"{name.split(':')[0]}:{hit0}")
                print(f"    d={d} (pole-U x linear-V): " + ", ".join(res_parts))


if __name__ == "__main__":
    exp1_higher_power_as_kernels()
    exp2_twisted_heisenberg_and_w2_kernels()
    exp3_bilinear_z_unbounded_pole()
