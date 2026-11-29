#!/usr/bin/env python3
"""Exp 05: Cartier-Coupled Non-Open Compact (exists z forall y exists x) Traps
Distinguishing Transcendental z in F_p((t)) from Algebraic z in F_p(t)^h?

Tests two genuinely weird non-Krasner-open mechanisms on compact O_K:
  (A) The Closed-vs-Open Disjunction Trap:
        Psi_1(z) <=> forall y in O_K:  (y + z in O_K^p)  OR  (1/(y + z) in wp(K))
      and its Frobenius-shifted / scaled cousins:
        Psi_2(z) <=> forall y in O_K:  (P(z, y) in O_K^p)  OR  (Q(z, y) in wp(K))
      Note: O_K^p is CLOSED (not open!), and 1/(y+z) blows up at y = -z!
  (B) Cartier-Automaton / Polynomial-Relation Compact Traps:
        Compare the exact behavior of compact Cartier-coupled predicates across:
        - rational z in F_p(t)
        - quadratic AS algebraic z_AS (z^2 + z = t) in F_2(t)^h
        - cubic algebraic z_cub (z^3 + t*z + 1 = 0) in F_2(t)^h
        - quartic algebraic z_q4 (z^4 + z = t) in F_2(t)^h
        - transcendental z_lac = sum t^{2^{n^2}}, z_fact = sum t^{n!}, z_prime = sum t^{p_n}
  (C) Exact Finite-Level Universal-Projection Scanner:
        Given ANY closed polynomial/Cartier condition F(z, y, x) = 0 on O_K^2,
        compute U_N = {z mod t^N : forall y mod t^N, exists x mod t^N, F(z,y,x) = 0 mod t^N}
        for systematic families of singular / purely inseparable equations to hunt for
        non-empty U_inf that misses H = F_p(t)^h!
"""

from __future__ import annotations
from typing import Dict, List, Set, Tuple
from laurent_lib import Laurent, is_in_wp


def build_test_z_suite(prec: int = 64) -> Dict[str, Laurent]:
    """Build algebraic (F_2(t)^h) and transcendental (F_2((t)) \\ F_2(t)^h) elements in O_{F_2((t))}."""
    p = 2
    out: Dict[str, Laurent] = {}
    # 1. Rational: 1 / (1 + t + t^3)
    denom = Laurent(p, {0: 1, 1: 1, 3: 1}, prec)
    out["rat_1/(1+t+t^3)"] = denom.inv().truncate(prec)
    # 2. Algebraic (AS): z^2 + z = t => z = sum_{k >= 0} t^{2^k}
    co_as = {2 ** k: 1 for k in range(10) if 2 ** k < prec}
    out["alg_AS_sum_t^(2^k)"] = Laurent(p, co_as, prec)
    # 3. Algebraic (cubic): z^3 + t*z + 1 = 0 (unique Hensel root z = 1 + t + t^2 + ... in F_2(t)^h!)
    # Lift via Newton: f(z) = z^3 + t*z + 1, f'(z) = z^2 + t (nonzero at z=1!)
    z_c = Laurent.const(p, 1, prec)
    t_ser = Laurent.monom(p, 1, 1, prec)
    one = Laurent.const(p, 1, prec)
    for _ in range(8):
        fz = (z_c * z_c * z_c + t_ser * z_c + one).truncate(prec)
        dfz = (z_c * z_c + t_ser).truncate(prec)
        z_c = (z_c - fz * dfz.inv()).truncate(prec)
    assert (z_c.pow_int(3) + t_ser * z_c + one).truncate(prec - 2).is_zero()
    out["alg_cubic_z3+tz+1"] = z_c
    # 4. Algebraic (quartic Moore-4): z^4 + z = t => z = sum_{k >= 0} t^{4^k}
    co_q4 = {4 ** k: 1 for k in range(6) if 4 ** k < prec}
    out["alg_q4_sum_t^(4^k)"] = Laurent(p, co_q4, prec)
    # 5. Transcendental (lacunary): sum_{n >= 0} t^{2^{n^2}} -> n=0:1, n=1:2, n=2:16, n=3:512 (too sparse! use t^{n^2})
    # Actually sum t^{n^2} is transcendental over F_2(t) (not 2-automatic! Classic Christol/Cobham!).
    co_sq = {n * n: 1 for n in range(1, 20) if n * n < prec}
    out["trans_sum_t^(n^2)"] = Laurent(p, co_sq, prec)
    # 6. Transcendental (factorial): sum_{n >= 1} t^{n!}
    co_fac: Dict[int, int] = {}
    f = 1
    for n in range(1, 10):
        f *= n
        if f < prec:
            co_fac[f] = 1
    out["trans_sum_t^(n!)"] = Laurent(p, co_fac, prec)
    # 7. Transcendental (primes): sum_{q prime} t^q
    def is_prime(n: int) -> bool:
        return n >= 2 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))

    co_pr = {n: 1 for n in range(2, prec) if is_prime(n)}
    out["trans_sum_t^(prime)"] = Laurent(p, co_pr, prec)
    return out


def part_a_nonopen_disjunction_trap() -> None:
    print("\n================ PART A: NON-OPEN DISJUNCTION & INVERSION TRAPS ================")
    # Check Trap 1: Does there exist z in O_K such that for all y in O_K:
    #   (y + z) in O_K^2  OR  (y + z)^{-1} in wp(K)?
    #Wait: set w = y + z! As y ranges over O_K, w = y + z ranges over ALL of O_K!
    # At w = t: t not in O_K^2 AND t^{-1} not in wp(K) -> FALSE for ALL z!
    # Now make the two terms COUPLED to z non-trivially (cannot absorb z into y!):
    #   Trap 1b: forall y in O_K,  (y*z in O_K^2)  OR  ((y + 1)*z in O_K^2) ... no, try:
    #   Trap 1c: forall y in O_K \ {0},  lambda_1(y) = 0  OR  1/(y^2 + t*z) in wp(K) ...
    #   Wait: test Cartier-coupled NON-OPEN predicate over F_2((t)):
    #     E(z, y) <=> lambda_1(z*y) = 0  OR  (1/(z*y) in wp(K))
    #   Wait: if z in O_K^* and y = z^{-1} * t: z*y = t -> lambda_1(t) = 1 != 0 AND t^{-1} not in wp(K)!
    #   What if y is restricted to O_K^2 (squares!)? Still CLOSED compact domain O_K^2!
    #     For y = u^2: z*u^2 has lambda_1(z*u^2) = u * lambda_1(z)!
    #     So E(z, u^2) holds for all u iff lambda_1(z) = 0 (i.e. z in O_K^2)!
    #   What if we test a HIGHER-DEGREE Cartier obstruction:
    #     How many distinct (mod t^M) Cartier leaves occur for z*y as y varies over F_2[t] of deg <= D?
    suite = build_test_z_suite(prec=64)
    print("  Testing exact Cartier-branch rank & AS-multiplier profile across algebraic vs transcendental z:")
    for name, z in suite.items():
        # Compute Cartier depth-3 leaf count (all 8 branches lam_{i3}(lam_{i2}(lam_{i1}(z))) mod t^6)
        leaves_d3 = set()
        for b1 in (0, 1):
            z1 = z.cartier(b1)
            for b2 in (0, 1):
                z2 = z1.cartier(b2)
                for b3 in (0, 1):
                    z3 = z2.cartier(b3)
                    sig = tuple(z3.coeff(j) for j in range(6))
                    leaves_d3.add(sig)
        # Also test non-open Cartier-equation solvability:
        #   Given y in O_K, when does (z*y)^3 + t*y^2 in O_K^2? (i.e. lambda_1(z^3*y^3 + t*y^2) = 0)
        #   Count solutions y mod t^6 (out of 64) where lambda_1(z^3*y^3 + t*y^2) == 0 mod t^3!
        cnt_cart_eq = 0
        z3 = (z * z * z).truncate(12)
        for mask in range(64):
            co = {j: 1 for j in range(6) if (mask >> j) & 1}
            y = Laurent(2, co, 12)
            expr = (z3 * y.pow_int(3) + (y * y).shift(1)).truncate(6)
            if expr.cartier(1).truncate(3).is_zero():
                cnt_cart_eq += 1
        print(f"  {name:22s}: depth-3 Cartier leaves(mod t^6)={len(leaves_d3)}/8, |{{y mod t^6: lam1(z^3 y^3+t y^2)=0 mod t^3}}|={cnt_cart_eq}/64")


def part_b_systematic_nonopen_scanner() -> None:
    print("\n================ PART B: EXACT UNIVERSAL-PROJECTION SCANNER FOR not-hOpen EQUATIONS ================")
    # Consider compact forall-y in O_K, exists x in O_K: F(z, y, x) = 0  (CLOSED set E(z, y)!)
    # Over F_2((t)), check the universal projection U_N = {z mod t^N : forall y mod t^N, exists x mod t^N, F = 0 mod t^N}
    # for 6 genuinely Frobenius-singular / Cartier-locked equations!
    # We test N = 1, 2, 3, 4, 5, 6 and check if U_N contains 0, 1, rational elements, or shrinks to a weird fractal!

    def scan_equation(label: str, eval_fn, max_N: int = 5) -> None:
        """eval_fn(z, y, x, N) -> bool: does F(z, y, x) == 0 mod t^N?"""
        print(f"\n  --- {label} ---")
        for N in range(1, max_N + 1):
            all_el = [Laurent(2, {j: 1 for j in range(N) if (m >> j) & 1}, N) for m in range(2 ** N)]
            u_set: List[int] = []
            for zm, z in enumerate(all_el):
                ok_all_y = True
                for y in all_el:
                    found_x = False
                    for x in all_el:
                        if eval_fn(z, y, x, N):
                            found_x = True
                            break
                    if not found_x:
                        ok_all_y = False
                        break
                if ok_all_y:
                    u_set.append(zm)
            # Check if every z in U_N is a square (only even bits) or polynomial pattern
            sample = [bin(m)[2:].zfill(N)[::-1] for m in u_set[:6]]
            print(f"    N={N}: |U_N| = {len(u_set):3d}/{2**N:3d}  (first bitstrings c0..c_{N-1}: {sample})")

    # Eq 1: x^2 = z * y^2  (purely inseparable!) -> U_N should be O_K^2 (all squares)!
    scan_equation(
        "Eq1 (p=2): x^2 = z * y^2  [expected U = O_K^2]",
        lambda z, y, x, N: ((x * x - z * y * y).truncate(N)).is_zero(),
        max_N=5,
    )

    # Eq 2: x^2 + t*x^4 = z * y^2 + t * y^4  (Frobenius-singular, d/dx = 0 identically!)
    scan_equation(
        "Eq2 (p=2): x^2 + t*x^4 = z*y^2 + t*y^4  [d/dx = 0 identically!]",
        lambda z, y, x, N: ((x.frob(1) + x.frob(2).shift(1) - z * y.frob(1) - y.frob(2).shift(1)).truncate(N)).is_zero(),
        max_N=5,
    )

    # Eq 3: x^2 + t*y^2*x^2 = z*y^2  (wait: x^2*(1+t*y^2) = z*y^2 <=> z/(1+t*y^2) in O_K^2 for all y!)
    scan_equation(
        "Eq3 (p=2): x^2*(1 + t*y^2) = z*y^2  [closed not-hOpen]",
        lambda z, y, x, N: ((x.frob(1) * (Laurent.const(2, 1, N) + y.frob(1).shift(1)) - z * y.frob(1)).truncate(N)).is_zero(),
        max_N=5,
    )

    # Eq 4: x^3 + t*y*x^2 = z*y^2 + y^3  (cusp-like, singular at y=0 and x=0!)
    scan_equation(
        "Eq4 (p=2): x^3 + t*y*x^2 = z*y^2 + y^3  [singular at y=0]",
        lambda z, y, x, N: ((x.pow_int(3) + (y * x.frob(1)).shift(1) - z * y.frob(1) - y.pow_int(3)).truncate(N)).is_zero(),
        max_N=5,
    )

    # Eq 5: x^2 + z*x^3 = y^2 + t*y^4  (Frobenius-singular at x=0, cubic perturbation!)
    scan_equation(
        "Eq5 (p=2): x^2 + z*x^3 = y^2 + t*y^4  [Frobenius-singular + cubic!]",
        lambda z, y, x, N: ((x.frob(1) + z * x.pow_int(3) - y.frob(1) - y.frob(2).shift(1)).truncate(N)).is_zero(),
        max_N=5,
    )


def part_c_eq5_deep_audit() -> None:
    """Wait: check Eq 5 (x^2 + z*x^3 = y^2 + t*y^4) AND Eq 2 analytically + to higher N!
    Look at Eq 5: x^2 + z*x^3 = y^2 + t*y^4 over F_2((t))!
    Wait: for y = 1: x^2 + z*x^3 = 1 + t!
    Since x^2 in O_K^2, lambda_1(x^2 + z*x^3) = lambda_1(z*x^3) = 1!
    At z = 0: x^2 = 1 + t has NO solution!
    At z = t: x^2 + t*x^3 = y^2 + t*y^4!
      Try x = y: y^2 + t*y^3 vs y^2 + t*y^4 (doesn't match).
      Wait: for z = 1: x^2 + x^3 = y^2 + t*y^4!
      Try y = 1: x^2 + x^3 = 1 + t -> mod t: x0^2 + x0^3 = 1 -> 0 + 0 = 0 or 1 + 1 = 0 != 1! NO SOLUTION!
      What if z = t * u (v(z) >= 1)?!
      Then mod t: x0^2 = y0^2 => x0 = y0!
      At y = 1: x = 1 + w (w in m_K):
      (1 + w)^2 + z*(1 + w)^3 = 1 + w^2 + z*(1 + w + w^2 + w^3) = 1 + t!
      So z + z*w + (1+z)*w^2 + z*w^3 = t!
      If z = t + O(t^2): w = 0 solves mod t^2! Wait: d/dw at w = 0 is z = t != 0 (NOT smooth at w=0, v(f'(0)) = 1,
      so Hensel needs v(f(0)) > 2*v(f'(0)) = 2, i.e., z == t mod t^3!!)!
      WAIT A SECOND! Check if Eq 5 has a NONTRIVIAL universal projection U_5!
    """
    print("\n================ PART C: DEEP AUDIT OF Eq 5 (x^2 + z*x^3 = y^2 + t*y^4) ================")
    # Check solvability of x^2 + z*x^3 = y^2 + t*y^4 for z = t and z = t + t^2 + ... across y in O_K!
    # Using our EXACT root finder find_roots_laurent!!
    from laurent_lib import find_roots_laurent

    prec = 30
    z_cands = [
        ("z=t", Laurent(2, {1: 1}, prec)),
        ("z=t+t^2", Laurent(2, {1: 1, 2: 1}, prec)),
        ("z=t+t^3", Laurent(2, {1: 1, 3: 1}, prec)),
        ("z=t+t^4", Laurent(2, {1: 1, 4: 1}, prec)),
        ("z=t*alg_AS", Laurent(2, {1 + 2 ** k: 1 for k in range(5)}, prec)),
        ("z=t*trans_sq", Laurent(2, {1 + n * n: 1 for n in range(6) if 1 + n * n < prec}, prec)),
    ]
    # Test all y mod t^4 (16 values)
    ys = [Laurent(2, {j: 1 for j in range(4) if (m >> j) & 1}, prec) for m in range(16)]
    for name, z in z_cands:
        fails = []
        for y in ys:
            rhs = (y.frob(1) + y.frob(2).shift(1)).truncate(prec)
            poly = [rhs, Laurent.zero(2, prec), Laurent.const(2, 1, prec), z]
            rts = find_roots_laurent(poly, target_prec=12, max_depth=60)
            o_rts = [r for r in rts if r.is_zero() or (r.val() is not None and r.val() >= 0)]
            if not o_rts:
                fails.append(y)
        print(f"  {name:14s}: solved {16 - len(fails):2d}/16 y's; first fail = {fails[0] if fails else 'NONE!'}")


def main() -> None:
    print("Exp 05: Cartier-Coupled Non-Open Compact Traps (F_p(t)^h vs F_p((t)))")
    part_a_nonopen_disjunction_trap()
    part_b_systematic_nonopen_scanner()
    part_c_eq5_deep_audit()


if __name__ == "__main__":
    main()
