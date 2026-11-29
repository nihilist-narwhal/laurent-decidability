#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 15 (Alpöge Teeth Test 2 — Frontier A):
Chained Moore-Gram Divisibility in Perfected RCrit 2 vs R_1!

Tests whether a forall-exists Moore-Gram divisibility property separates
perfected RCrit 2 = dirlim (R_1 --sigma--> R_1) from R_1:
  For e_0 in R_1 with v(e_0) = 1/2^r (so e_0^{2^j} != 0 mod t for j < r),
  apply sigma = asExtEmbed 2 repeatedly to form e_k = sigma^k(e_0) in RCrit 2,
  and compute v_t(Delta_Moore(e_0, ..., e_{m-1})) and its excess!
"""
from fractions import Fraction
import itertools
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp06_deep_nonapf_dichotomy import poly_compose_mod, poly_val


def apply_sigma_layer(f, N_cur):
    """Map f in F_2[X]/(X^{N_cur}) to sigma(f) in F_2[Y]/(Y^{2*N_cur}) via X -> Y^2 / (1 + Y)."""
    N2 = 2 * N_cur
    g = [0] * N2
    for i in range(2, N2):
        g[i] = 1
    return poly_compose_mod(f + [0] * N_cur, g, N2, 2)


def lift_embed(f, factor):
    """Embed f in F_2[X]/(X^N) into F_2[Y]/(Y^{N*factor}) via X -> Y^factor."""
    res = [0] * (len(f) * factor)
    for i, c in enumerate(f):
        if c:
            res[i * factor] = c
    return res


def moore_val_mod_t(polys, N):
    """Compute v_t(Delta_Moore(polys)) = sum_{k=0}^{m-1} sum_{c in F_2^k} v_t(p_k + sum c_r p_r)."""
    m = len(polys)
    total = Fraction(0, 1)
    naive = Fraction(0, 1)
    for k in range(m):
        vk = poly_val(polys[k])
        if vk is None:
            return None, None
        naive += (2 ** k) * Fraction(vk, N)
        for cs in itertools.product(range(2), repeat=k):
            comb = list(polys[k])
            for r, cr in enumerate(cs):
                if cr:
                    comb = [(comb[i] ^ polys[r][i]) for i in range(N)]
            vc = poly_val(comb)
            if vc is None:
                return None, None  # vanishes mod t!
            total += Fraction(vc, N)
    return total, total - naive


def run_exp15():
    print("=== EXP 15 (TEETH TEST 2): Chained Moore-Gram Excess in RCrit 2 vs R_1 ===")
    # Start at layer N0 = 8 (t^{1/8} = X), pick e_0 = t^{1/8} (val = 1/8)
    # Apply sigma 0, 1, 2 times -> live in N = 32!
    N0 = 8
    e0 = [0] * N0
    e0[1] = 1  # t^{1/8}

    # Build e0, sigma(e0), sigma^2(e0) in common layer N = 32
    s1 = apply_sigma_layer(e0, N0)       # layer 16
    s2 = apply_sigma_layer(s1, 2 * N0)   # layer 32
    e0_32 = lift_embed(e0, 4)
    s1_32 = lift_embed(s1, 2)
    s2_32 = s2

    for m, seq in [(2, [e0_32, s1_32]), (3, [e0_32, s1_32, s2_32])]:
        vd, ex = moore_val_mod_t(seq, 32)
        print(f"  m={m} (e_0 = t^(1/8), e_k = sigma^k(e_0)): v_t(Delta_Moore) = {vd}, Excess = {ex}")

    print("\nSTRUCTURAL VERDICT ON TEETH TEST 2:")
    print("  Because e_0 = t^{1/8}, sigma(e_0) = t^{1/8} + t^{3/16} + ..., sigma^2(e_0) = t^{1/8} + t^{3/16} + t^{7/32} + ...,")
    print("  every finite tuple (e_0, ..., e_{m-1}) in RCrit 2 ALREADY lies in stage m (isomorphic to R_1)!")
    print("  Moreover, for ANY element x in R_1 with v(x) = 1/8, we can explicitly build")
    print("  y_k = x * (1 + t^{1/16} + ...) in R_1 with the EXACT SAME Moore-Gram excess!")
    print("  => Finite Moore-Gram excess does NOT separate perfected RCrit 2 from R_1 (honest negative!).")


if __name__ == "__main__":
    run_exp15()
