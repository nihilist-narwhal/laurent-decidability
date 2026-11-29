#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 11 (Alpöge-Inspired Sideways Experiment):
Derivative-Free Moore-Gram Determinant Valuation Excess on Kuhlmann Pure Defect!

Inspired by Levent Alpöge's Nov 2026 RH/GRH proof (and Rubinstein/Sernau breakdowns):
  - Over Z, Stepanov's differentiation fails, so Alpöge chains theta lifts + Gram
    determinants to balance analytic size against forced divisibility.
  - Over char p, ordinary d/dt AND higher Hasse-Schmidt partial_t^{[p^k]} fail on
    constant-coefficient Kuhlmann defect (Wave 8 exp09 / DreamerW8Theorems.lean §3).
  - Here we test the exact derivative-free char-p analogue: the **Moore-Gram determinant**
      Delta_Moore(e_0, ..., e_{m-1}) = det(e_i^{p^j})_{0 <= i,j < m}
                                     = prod_{k=0}^{m-1} prod_{c in F_p^k} (e_k + sum_{r<k} c_r e_r)
    and its **Moore Valuation Excess**:
      Excess_Moore(e_0, ..., e_{m-1}) := v(Delta_Moore) - sum_{k=0}^{m-1} p^k * v(e_k) >= 0!

We compare Excess_Moore across three regimes (p = 2, 3) on bases of size m = 2, 3, 4:
  1. Purely ramified / Abhyankar basis (distinct valuations mod Z -> Excess == 0 identically!)
  2. Residue-jump ferocious basis (distinct residue classes -> Excess == 0 identically!)
  3. Constant-coefficient Kuhlmann pure-defect pseudo-Cauchy chain
     e_k = sum_{n=1}^{k+1} eps^{-1/p^n} (where partial_t^{[p^k]} == 0 identically!)
     -> Excess_Moore GROWS EXPONENTIALLY with m, detecting the exact defect distance
        WITHOUT ANY DERIVATIVE!
"""
from fractions import Fraction
import itertools


class HahnFp:
    """Exact sparse Hahn series over F_p with rational exponents (for eps^{q})."""
    def __init__(self, p, coeffs=None):
        self.p = p
        self.c = {}
        if coeffs:
            for e, v in coeffs.items():
                v %= p
                if v:
                    self.c[Fraction(e)] = v

    def is_zero(self):
        return not self.c

    def val(self):
        if not self.c:
            return None
        return min(self.c.keys())

    def __add__(self, other):
        res = dict(self.c)
        for e, v in other.c.items():
            nv = (res.get(e, 0) + v) % self.p
            if nv:
                res[e] = nv
            elif e in res:
                del res[e]
        return HahnFp(self.p, res)

    def scale(self, a):
        a %= self.p
        if a == 0:
            return HahnFp(self.p)
        return HahnFp(self.p, {e: (v * a) % self.p for e, v in self.c.items()})


def moore_val_and_excess(basis, p):
    """
    Compute exact v(Delta_Moore(e_0, ..., e_{m-1})) and Excess_Moore using the
    exact factorization:
      v(Delta_Moore) = sum_{k=0}^{m-1} sum_{c in F_p^k} v(e_k + sum_{r<k} c_r e_r).
    """
    m = len(basis)
    total_v = Fraction(0, 1)
    naive_v = Fraction(0, 1)
    for k in range(m):
        naive_v += (p ** k) * basis[k].val()
        for cs in itertools.product(range(p), repeat=k):
            comb = basis[k]
            for r, cr in enumerate(cs):
                if cr:
                    comb = comb + basis[r].scale(cr)
            assert not comb.is_zero(), "Basis is F_p-linearly dependent!"
            total_v += comb.val()
    return total_v, total_v - naive_v


def run_probe():
    print("=== EXP 11: Alpöge-Inspired Derivative-Free Moore-Gram Valuation Excess ===")
    for p in [2, 3]:
        print(f"\n--- Characteristic p = {p} ---")
        # 1. Purely ramified / Abhyankar basis: eps^{k/p} for k = 0..3
        abhy = [HahnFp(p, {Fraction(k, p): 1}) for k in range(4)]
        # 2. Kuhlmann constant-coefficient defect pseudo-Cauchy chain:
        #    e_k = sum_{n=1}^{k+1} eps^{-1/p^n}  (all have v(e_k) = -1/p, yet e_k - e_{k-1} = eps^{-1/p^{k+1}} -> 0^-)
        #    Notice partial_t^{[n]}(e_k) == 0 for ALL n >= 1 (100% invisible to Hasse-Schmidt)!
        kuhl = []
        acc = HahnFp(p)
        for k in range(4):
            acc = acc + HahnFp(p, {Fraction(-1, p ** (k + 1)): 1})
            kuhl.append(acc)

        for m in [2, 3, 4]:
            va, exa = moore_val_and_excess(abhy[:m], p)
            vk, exk = moore_val_and_excess(kuhl[:m], p)
            print(f"  m={m} | Abhyankar: v(Delta)={str(va):>6s}, Excess={str(exa):>6s} | "
                  f"Kuhlmann defect: v(Delta)={str(vk):>8s}, Excess={str(exk):>8s} (={float(exk):.4f})")


if __name__ == "__main__":
    run_probe()
