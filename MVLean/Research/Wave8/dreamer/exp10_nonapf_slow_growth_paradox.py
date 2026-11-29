#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 10 (XHigh Bonus — Frontier A Paradox Probe):
Testing slow-growth bounded-different tower c_k = 2k + 1 (p = 2) vs.
deeply-ramified non-APF tower c_k = max(1, 2^k - 1) (p = 2)!

Paradox to resolve computationally:
  For c_k = 2k + 1 (p = 2):
    - Total different D = sum_{k>=0} (c_k + 1) / 2^{k+1} = sum (k+1)/2^k = 4 < inf!
    - So by our Kähler-differential theorem, for j >= 3 (tailD_{>=3} = sum_{k>=3} (k+1)/2^k = 5/4?
      Wait: sum_{k>=3} (k+1)/2^k = 4/8 + 5/16 + 6/32 + ... = 1/2 + 5/16 + 3/16 + ... = 5/4 > 1!
      For j = 4: tailD_{>=4} = 5/16 + 6/32 + 7/64 + ... = 6/8 = 3/4 < 1!!),
      pi_4 MUST NEVER become a square in O_{K_K}/(t) for ANY K >= 4!
    - YET the Teichmüller ratio pi_k^{2^{k-j}} has 1-step error valuation
        v_t(delta_k^{2^{k-j}}) = c_k / 2^{j+1} = (2k+1) / 2^{j+1} -> inf as k -> inf!
    - Wait: does pi_k^{2^{k-j}} ACTUALLY converge mod t, AND if it does, why is pi_4
      NOT equal to a finite sum of the limit elements tilde_varpi_j mod t?!
  LET'S COMPUTE EXACTLY FOR K = 1..6 (N = 2..64)!!
"""
from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp06_deep_nonapf_dichotomy import (
    step_poly, poly_compose_mod, poly_pow_mod, poly_sub_mod,
    poly_val, poly_min_non_p_deg, poly_deriv_mod
)


def probe_slow_growth_paradox():
    print("=== EXP 10: Slow-Growth Bounded-Different Paradox (p=2, c_k = 2k + 1) ===")
    p = 2
    c_fn = lambda k: 2 * k + 1  # c_0=1, c_1=3, c_2=5, c_3=7, c_4=9, c_5=11
    # Check total and tail differents
    for j in range(6):
        tail_inf = sum(Fraction(2 * k + 2, 2 ** (k + 1)) for k in range(j, 40))
        print(f"  j={j}: c_j={c_fn(j):2d}, tailD(>=j) ≈ {float(tail_inf):.6f}")

    print("\nChecking exact pi_j mod t in O_{K_K}/(t) for K = 1..6:")
    for K in range(1, 7):
        N = 1 << K
        pi = [None] * (K + 1)
        u = [0] * N
        u[1] = 1
        pi[K] = u
        for j in range(K - 1, -1, -1):
            st = step_poly(p, c_fn(j), N)
            pi[j] = poly_compose_mod(st, pi[j + 1], N, p)
        assert pi[0] == [0] * N
        # Check square status of pi_1..pi_min(K,5) AND check Teichmüller sequence pi_k^{2^{k-1}}!
        sq_info = []
        for j in range(1, min(K, 5) + 1):
            md = poly_min_non_p_deg(pi[j], p)
            tailD = sum(Fraction(c_fn(r) + 1, 2 ** (r + 1)) for r in range(j, K))
            if md is None:
                sq_info.append(f"pi_{j}:SQ(D={tailD})")
            else:
                sq_info.append(f"pi_{j}:NO({md}/{N},D={tailD})")
        print(f"  K={K} (N={N:2d}): " + " | ".join(sq_info))

        # Check Teichmüller difference pi_{K-1}^{2} - pi_K^{4} (for j = K-2) and pi_1 vs pi_K^{2^{K-1}}!
        if K >= 2:
            # Compare pi_{K-1}^{2^{K-2}} vs pi_K^{2^{K-1}} (both approximate tilde_varpi_1 of val 1/2!)
            prev_approx = poly_pow_mod(pi[K - 1], 1 << (K - 2), N, p)
            cur_approx = poly_pow_mod(pi[K], 1 << (K - 1), N, p)
            diff = poly_sub_mod(prev_approx, cur_approx, N, p)
            vd = poly_val(diff)
            v_t_diff = Fraction(vd, N) if vd is not None else "ZERO(>=1)"
            # Expected 1-step error for tilde_varpi_1:
            # pi_{K-1} = pi_K^2 * (1 + delta_{K-1}), where v_t(delta_{K-1}) = c_{K-1} / 2^K!
            # Raising to 2^{K-2}: v_t(pi_{K-1}^{2^{K-2}} - pi_K^{2^{K-1}}) = 1/2 + 2^{K-2} * c_{K-1} / 2^K = 1/2 + c_{K-1}/4!!
            # OH!! WAIT A SECOND!! IT HAS A + 1/2 FROM pi_K^{2^{K-1}}!!
            # Wait: for general j, v_t(pi_{K-1}^{2^{K-1-j}} - pi_K^{2^{K-j}}) = 1/2^j + c_{K-1} / 2^{j+1}!!
            exp_vt = Fraction(1, 2) + Fraction(c_fn(K - 1), 4)
            print(f"       Teichmüller step (j=1): v_t(pi_{K-1}^{2**(K-2)} - pi_{K}^{2**(K-1)}) = {v_t_diff} (theory: {exp_vt})")
        if K >= 5:
            # Check j = 4 (pi_4 vs pi_K^{2^{K-4}}):
            # v_t(pi_{K-1}^{2^{K-5}} - pi_K^{2^{K-4}}) = 1/16 + c_{K-1} / 32!
            prev4 = poly_pow_mod(pi[K - 1], 1 << (K - 5), N, p)
            cur4 = poly_pow_mod(pi[K], 1 << (K - 4), N, p)
            diff4 = poly_sub_mod(prev4, cur4, N, p)
            vd4 = poly_val(diff4)
            v_t_diff4 = Fraction(vd4, N) if vd4 is not None else "ZERO(>=1)"
            exp_vt4 = Fraction(1, 16) + Fraction(c_fn(K - 1), 32)
            print(f"       Teichmüller step (j=4): v_t(pi_{K-1}^{2**(K-5)} - pi_{K}^{2**(K-4)}) = {v_t_diff4} (theory: {exp_vt4})")


if __name__ == "__main__":
    probe_slow_growth_paradox()
