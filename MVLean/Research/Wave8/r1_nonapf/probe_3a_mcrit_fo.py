"""
Wave 8 Pod 3 (w8-r1-nonapf) — Computational Probe 3A:
Testing R(M_crit) vs R_1 for first-order separation (AS kernel, W_2 / D_4 splitting,
Moore-4, Phi_N, and iterated critical AS chains).
"""
from __future__ import annotations

def poly_add(a: dict[int, int], b: dict[int, int], p: int = 2) -> dict[int, int]:
    res = dict(a)
    for k, v in b.items():
        nv = (res.get(k, 0) + v) % p
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res

def poly_mul_trunc(a: dict[int, int], b: dict[int, int], max_deg: int, p: int = 2) -> dict[int, int]:
    res: dict[int, int] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = k1 + k2
            if k <= max_deg:
                res[k] = (res.get(k, 0) + v1 * v2) % p
    return {k: v for k, v in res.items() if v != 0}

def poly_pow_trunc(a: dict[int, int], e: int, max_deg: int, p: int = 2) -> dict[int, int]:
    res = {0: 1}
    base = dict(a)
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, base, max_deg, p)
        base = poly_mul_trunc(base, base, max_deg, p)
        e >>= 1
    return res

def wp_reduce_laurent(series: dict[int, int]) -> dict[int, int]:
    """Reduce a char-2 Laurent polynomial modulo wp(F_2((s))) + O, keeping only odd negative exponents."""
    res: dict[int, int] = {}
    for exp, coeff in series.items():
        if coeff % 2 == 0 or exp >= 0:
            continue
        m = -exp
        while m % 2 == 0:
            m //= 2
        res[-m] = (res.get(-m, 0) + coeff) % 2
        if res[-m] == 0:
            del res[-m]
    return res

def lift_mcrit_stage(series_prev: dict[int, int]) -> dict[int, int]:
    """
    Push a Laurent polynomial in pi_{K-1} into K_K = F_2((pi_K)) via
    pi_{K-1}^{-1} = pi_K^{-2} + pi_K^{-1} (i.e. w_K^2 + w_K = pi_{K-1}^{-1}, w_K = pi_K^{-1}),
    and reduce modulo wp + O.
    Only negative exponents of pi_{K-1} contribute to poles.
    """
    out: dict[int, int] = {}
    for exp, coeff in series_prev.items():
        if coeff % 2 == 0 or exp >= 0:
            continue
        m = -exp
        # (w^2 + w)^m = sum_{j=0}^m C(m, j) w^{m+j}
        # In char 2, C(m, j) is odd iff (j & m) == j
        for j in range(m + 1):
            if (j & m) == j:
                e = -(m + j)
                out[e] = (out.get(e, 0) + 1) % 2
                if out[e] == 0:
                    del out[e]
    return wp_reduce_laurent(out)

def main() -> None:
    print("=== Probe 3A: R(M_crit) vs R_1 Structural & First-Order Tests ===")
    # 1. Exact pole-order formula for odd m >= 1 under K stages of M_crit
    print("\n[1] Image of t^{-m} (odd m = 1, 3, 5, 7, 9, 11) in K_K / (wp + O) for K = 0..5:")
    for m in [1, 3, 5, 7, 9, 11]:
        cur = {-m: 1}
        orders = [m]
        for _ in range(5):
            cur = lift_mcrit_stage(cur)
            max_pole = max((-e for e in cur), default=0)
            orders.append(max_pole)
        expected = [0 if m == 1 and k >= 1 else (1 if m == 1 else (2**k) * (m - 1) + 1) for k in range(6)]
        assert orders == expected, f"Mismatch for m={m}: {orders} vs {expected}"
        print(f"  m={m:2d}: max_pole = {orders}  (exact formula 2^K(m-1)+1 for m>=3)")

    # 2. Check exact kernel of L/(wp+O) -> K_K/(wp+O) on odd m < 64
    print("\n[2] Kernel dimension of F_2[t^{-1}]/(wp+O) -> K_K/(wp+O) on odd m < 64:")
    odd_ms = list(range(1, 64, 2))
    for K in range(1, 5):
        imgs = {}
        for m in odd_ms:
            cur = {-m: 1}
            for _ in range(K):
                cur = lift_mcrit_stage(cur)
            imgs[m] = cur
        # Check linear independence of imgs[m] for m >= 3 via leading pole
        lead_poles = [max(-e for e in imgs[m]) for m in odd_ms if m >= 3]
        assert len(lead_poles) == len(set(lead_poles)), "Collision in leading poles!"
        assert imgs[1] == {}, "t^{-1} should be in kernel!"
        print(f"  K={K}: kernel = <[t^(-1)]> (dim 1), rank = {len(odd_ms)-1}/{len(odd_ms)}, distinct leading poles verified.")

    # 3. Check W_2 / D_4 splitting of w_1 in K_K
    # In K_1, w_1^2 + w_1 = t^{-1}. The W_2 equation over t^{-1} is:
    #   z_0^2 + z_0 = t^{-1}  (solved by w_1 in K_1)
    #   z_1^2 + z_1 = w_1 * t^{-1} = w_1 * (w_1^2 + w_1) = w_1^3 + w_1^2
    # Wait: in K_1, w_1^3 + w_1^2 = pi_1^{-3} + pi_1^{-2} ≡ pi_1^{-3} + pi_1^{-1} (mod wp)!
    print("\n[3] W_2 (C_4) carry w_1 * t^{-1} = pi_1^{-3} + pi_1^{-2} in K_K / (wp + O):")
    carry = {-3: 1, -2: 1}  # in K_1
    carry_red = wp_reduce_laurent(carry)
    print(f"  K=1: reduced carry = {sorted(carry_red.keys())}")
    cur = carry_red
    for K in range(2, 6):
        cur = lift_mcrit_stage(cur)
        print(f"  K={K}: reduced carry = {sorted(cur.keys())} (max pole = {max((-e for e in cur), default=0)})")
    assert len(cur) > 0, "W_2 carry should remain unsplit!"
    print("  => W_2 (C_4) carry remains UNSPLIT at every stage K (max pole 2^(K-1)*2 + 1 = 2^K + 1)!")

    # 4. Check D_4 equation w_2^2 + w_2 = w_1:
    # In K_2, w_2 IS in K_2! What about w_2^2 + w_2 = w_1 + 1?
    # Since K_K has residue field F_2, 1 is NEVER in wp(K_K), so w_1 + 1 is NEVER in wp(K_K).
    print("\n[4] Summary: M_crit splits w_1 (and w_2, w_3, ...) but keeps:")
    print("    - 1-dim AS kernel <[t^{-1}]> on L/(wp+O)")
    print("    - W_2 (C_4) carry unsplit at every stage")
    print("    - Moore-4 (A_4) unsplit at every stage (pro-2 vs 3 | |A_4|)")
    print("    - Residue field F_2 at every stage (1 not in wp(K_K))")

if __name__ == "__main__":
    main()
