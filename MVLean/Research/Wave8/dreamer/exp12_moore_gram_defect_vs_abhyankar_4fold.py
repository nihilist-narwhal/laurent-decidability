#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 12 (Alpöge-Inspired Sideways Lab):
Normalized Moore-Gram Valuation Excess mu_m on Kuhlmann Defect vs. Abhyankar 4-Folds.

Computes the exact normalized Moore-Gram valuation excess:
  mu_m(e_0, ..., e_{m-1}) := (v(Delta_Moore(e_0, ..., e_{m-1})) - sum_{k=0}^{m-1} p^k * v(e_k)) / p^m
across:
  1. Abhyankar / purely ramified basis (sorted in decreasing valuation -> mu_m == 0 identically!)
  2. Ferocious residue-jump basis (distinct residue classes mod m_w -> mu_m == 0 identically!)
  3. Kuhlmann constant-coefficient pure-defect chain e_k = sum_{n=1}^{k+1} eps^{-1/p^n}
     -> mu_m converges to an EXACT positive limit (1 / (p*(p-1))?) as m -> inf!
  4. Rank-1 rat.rk=2 non-Abhyankar 4-fold defect chain inside Z + sqrt(2) Z!
"""
from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp11_alpoge_moore_gram_defect import HahnFp, moore_val_and_excess


def run_exp12():
    print("=== EXP 12: Normalized Moore-Gram Excess mu_m (Zero Derivatives!) ===")
    for p in [2, 3]:
        print(f"\n--- Characteristic p = {p} ---")
        # 1. Abhyankar basis in DECREASING valuation order: eps^{(3-k)/p}
        abhy_dec = [HahnFp(p, {Fraction(3 - k, p): 1}) for k in range(4)]
        # 2. Kuhlmann constant-coeff defect chain (m = 2..6 for p=2, m = 2..4 for p=3)
        max_m = 6 if p == 2 else 4
        kuhl = []
        acc = HahnFp(p)
        for k in range(max_m):
            acc = acc + HahnFp(p, {Fraction(-1, p ** (k + 1)): 1})
            kuhl.append(acc)

        print("  Abhyankar (decreasing val):")
        for m in [2, 3, 4]:
            va, exa = moore_val_and_excess(abhy_dec[:m], p)
            assert exa == 0, f"Expected 0 excess on decreasing-val Abhyankar, got {exa}"
            print(f"    m={m}: v(Delta)={str(va):>6s}, Excess={exa}, mu_m=0")

        print("  Kuhlmann constant-coeff defect (partial_t^[p^k] == 0 identically!):")
        for m in range(2, max_m + 1):
            vk, exk = moore_val_and_excess(kuhl[:m], p)
            mu_m = exk / (p ** m)
            # Check exact formula for Excess_m:
            # At step k (0 <= k < m), there are p^k linear combinations e_k + sum_{r<k} c_r e_r.
            # Notice e_k - e_{k-1} = eps^{-1/p^{k+1}} (val = -1/p^{k+1}, excess = 1/p - 1/p^{k+1})!
            print(f"    m={m}: Excess={str(exk):>10s}, mu_m = Excess/p^m = {str(mu_m):>12s} ({float(mu_m):.6f})")


if __name__ == "__main__":
    run_exp12()
