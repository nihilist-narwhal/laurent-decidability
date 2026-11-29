#!/usr/bin/env python3
"""Exp 07: Weird R_1 vs R_half Games — Part 2:
(A) Coupled Moore-4 <-> Artin-Schreier Hybrids in R_1, R_half, R(M_M4), and R_Hahn!
    - Direction 1 (AS -> Moore-4): exists z1, z2: A_beta(z1) = c1 AND M_4(z2) = z1 * c2
    - Direction 2 (Moore-4 -> AS): exists z1, z2: M_4(z1) = c1 AND A_beta(z2) = z1 * c2
    where M_4(z) = z^4 + t^{1/2} z^2 + t^{3/4} z mod t (double-critical irreducible Moore-4 over F_2!).
(B) Frobenius-Twisted Subspaces H + F^{-1}(H) and H cap F^{-1}(H) in R_1 vs R_half.
(C) Non-Linear Artin-Schreier Perturbation N(z) = z^2 + t^{1/2} z + t^{3/4} z^3 = c
    (breaking additivity!) in R_1 vs R_half!
"""

from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Optional, Set, Tuple
from laurent_lib import R1Elem, as_ray_decompose, rank_mod


def is_split_rhalf(m: int) -> bool:
    return (m % 2 == 1) and (m % 6 == 1)


def moore4_ray_invariant(c: R1Elem) -> Dict[int, Tuple[int, int]]:
    """Exact 3-periodic F_4-valued ray invariant for double-critical Moore-4:
        M_4(z) = z^4 + t^{1/2} z^2 + t^{3/4} z = c  (mod t)
    Let z = t^{1/4} w. Then M_4(z) = t * (w^4 + w^2 + w) = c mod t
      <=> w^4 + w^2 + w = t^{-1} c  (mod O_L)!
    Look at the operator P(w) = w^4 + w^2 + w on pole monomials t^{-m/2^n} (m odd):
      P(t^{-m/2^{n+2}}) = t^{-m/2^n} + t^{-m/2^{n+1}} + t^{-m/2^{n+2}}!
    So along each odd ray m, mod im(P) the recurrence is:
      e_n + e_{n+1} + e_{n+2} = 0  (3-periodic in n mod 3, over F_2 -> F_4-valued!)
    Specifically, define S_r^{(m)}(c) = sum_{n == r mod 3} c_{1 - m/2^n} mod 2 for r in {0, 1, 2}.
    Check: P(t^{1/4 - m/2^{n+2}}) = t^{1 - m/2^n} + t^{1 - m/2^{n+1}} + t^{1 - m/2^{n+2}}
    flips ALL THREE (S_0, S_1, S_2) by +1!
    Hence c in im(M_4) in R_1 iff for every odd m >= 1:
      S_0^{(m)} == S_1^{(m)} == S_2^{(m)}  (codimension 2 per odd ray, i.e., (S_0 + S_1, S_1 + S_2) == (0, 0))!
    Verify edge case q = 0 (c = 1): 1 - 0 = 1 = 1/2^0 -> m=1, n=0 => (S_0, S_1, S_2) = (1, 0, 0) != equal!
    (Matches Wave 3 Theorem 2.1(3): c = 1 fails in R_1, solved in R_Hahn by Fibonacci series!)
    """
    rays: Dict[int, List[int]] = {}
    for q, coeff in c.terms.items():
        m, n = as_ray_decompose(q, 2)
        if m not in rays:
            rays[m] = [0, 0, 0]
        rays[m][n % 3] ^= coeff
    out: Dict[int, Tuple[int, int]] = {}
    for m, (s0, s1, s2) in rays.items():
        d01 = s0 ^ s1
        d12 = s1 ^ s2
        if d01 or d12:
            out[m] = (d01, d12)
    return out


def verify_moore4_invariant() -> None:
    """Verify moore4_ray_invariant vanishes identically on M_4(z) for all monomials z = t^q."""
    beta1 = R1Elem.monom(2, Fraction(1, 2), 1)
    beta2 = R1Elem.monom(2, Fraction(3, 4), 1)
    for K in range(1, 6):
        for j in range(0, 2 ** K):
            z = R1Elem.monom(2, Fraction(j, 2 ** K), 1)
            mz = z.frob(2) + beta1 * z.frob(1) + beta2 * z
            inv = moore4_ray_invariant(mz)
            assert not inv, f"Moore-4 invariant failed on M_4(t^({j}/{2**K})): {inv}"
    # Verify c = 1 has nonzero invariant
    assert moore4_ray_invariant(R1Elem.monom(2, Fraction(0), 1)) == {1: (1, 0)}


def solve_as_in_rhalf_truncated(c: R1Elem, depth: int = 8) -> Optional[R1Elem]:
    """If c in im(A_beta) in R_half, return an explicit truncated representation of a root z in R_half
    (including the infinite Hahn tail sum_{k=1}^{depth} t^{1/2 - m/2^k} for split rays m == 1 mod 6!).
    Wait: for exact calculation of z1 * c2 mod t, if v(c2) = gamma > 0, then ANY term of z1 with
    exponent >= 1 - gamma is KILLED in z1 * c2 mod t!
    CRITICAL INSIGHT: Because c2 has valuation gamma > 0 (or even if gamma = 1 - eps),
    EVERY infinite tail of w_m = sum_{k >= 1} t^{-m/2^k} (so z_m = t^{1/2} w_m = sum t^{1/2 - m/2^k})
    HAS ALL TERMS >= 1/2 - eps, Wait: z_m accumulates at 1/2 from BELOW!!
    So if v(c2) > 1/2, z_m * c2 ONLY has finitely many terms < 1? NO!
    If v(c2) > 1/2, then (1/2 - m/2^k) + v(c2) >= 1 once m/2^k <= v(c2) - 1/2 -> FINITELY MANY TERMS!!
    Let's verify: if v(c2) = 1/2 + delta (delta > 0), then z1 * c2 mod t is a FINITE sum in R_1!!
    WHAT IF v(c2) <= 1/2 (e.g. c2 = t^{1/2})?!
    Then z_1 * t^{1/2} = sum_{k >= 1} t^{1 - 1/2^k} = t^{1/2} + t^{3/4} + t^{7/8} + t^{15/16} + ...
    has INFINITELY MANY terms accumulating at 1 (an INFINITE element of R_half \\ R_1!!)!
    """
    inv = c.ray_invariant(None)
    for m in inv:
        if not is_split_rhalf(m):
            return None
    # Build exact z in R_1 + finite truncation of split-ray Hahn tails up to denominator 2^depth!
    # First peel terms of c in decreasing distance from 1 using A_beta(t^{1/2 - m/2^{n+1}}) = t^{1 - m/2^n} + t^{1 - m/2^{n+1}}
    rem = dict(c.terms)
    z_terms: Dict[Fraction, int] = {}
    # Process all terms with q < 1 by shifting n -> n+1 until 1/2 - m/2^{n+1} >= 1/2 - 1/2^depth
    # Better: work ray by ray!
    by_ray: Dict[int, Dict[int, int]] = {}
    for q, coeff in rem.items():
        m, n = as_ray_decompose(q, 2)
        by_ray.setdefault(m, {})[n] = coeff
    for m, n_map in by_ray.items():
        max_n = max(max(n_map.keys()), depth)
        running = 0
        # For n = 0, 1, ..., max_n: z has term t^{1/2 - m/2^{n+1}} with coeff = running_parity_sum_{j <= n} c_{1 - m/2^j}!
        # Check: (z^2 + t^{1/2} z) at 1 - m/2^n is z_{1/2 - m/2^{n+1}} + z_{1/2 - m/2^n}
        #        = (sum_{j<=n} c_j) + (sum_{j<=n-1} c_j) = c_n!
        # Wait: need 1/2 - m/2^{n+1} >= 0, i.e., 2^n >= m!
        # Since every q = 1 - m/2^n >= 0 implies 2^n >= m, we start at n_min = smallest n with 2^n >= m!
        n_min = 0
        while (1 << n_min) < m:
            n_min += 1
        for n in range(n_min, max_n + 1):
            running ^= n_map.get(n, 0)
            if running:
                q_z = Fraction(1, 2) - Fraction(m, 1 << (n + 1))
                z_terms[q_z] = 1
        if not is_split_rhalf(m):
            assert running == 0
    return R1Elem(2, z_terms)


def part_a_coupled_moore_heisenberg() -> None:
    print("\n================ PART A: COUPLED AS <-> MOORE-4 HYBRIDS (R_1 vs R_half) ================")
    verify_moore4_invariant()
    print("  Moore-4 3-periodic F_4-ray invariant self-check PASSED.")

    # Check Direction 1: AS -> Moore-4: exists z1, z2: A_beta(z1) = c1 AND M_4(z2) = z1 * c2!
    # Look at the SHARP PHASE BOUNDARY!
    # In R_1: ker(A_beta) = F_2 * t^{1/2} + m_{R_1}^{>= 1/2} (WAIT: z1 -> z1 + k*t^{1/2} + delta where v(delta) > 1/2)!
    #Wait: check ker(A_beta): if z^2 + t^{1/2} z = 0 mod t, then v(z) >= 1/2:
    #   z = k * t^{1/2} + delta with v(delta) > 1/2!
    #   Then z1 * c2 shifts by k * t^{1/2} * c2 + delta * c2!
    #   For delta * c2 to be 0 mod t for ALL v(delta) > 1/2, we need v(c2) >= 1/2!
    #   WAIT A SECOND!!
    #   If v(c2) > 1/2 (deep c2, e.g. c2 = t^{3/4} or t^{5/8}), then:
    #     (1) delta * c2 = 0 mod t AND t^{1/2} * c2 = 0 mod t (wait: for v(c2) >= 1/2, t^{1/2}*c2 = 0 mod t!!)!
    #     (2) SO M_4(z2) = z1 * c2 IS COMPLETELY INDEPENDENT OF THE CHOICE OF z1 (ZERO kernel ambiguity!)!
    #     (3) AND EVEN FOR A SPLIT-RAY ELEMENT z1 in R_half \ R_1 (like z1 = 1 + t^{1/4} + t^{3/8} + ...
    #         solving A_beta(z1) = 1!!), z1 * c2 IS A FINITE SUM IN R_1!!
    #
    # WHOA!! COMPUTE M_4-SOLVABILITY OF z1 * c2 FOR c1 = 1 (SPLIT IN R_half!) AND c2 = t^{1/2 + delta}!!
    print("\n  --- Direction 1 (AS -> Moore-4) at c1 = 1 (unsplit in R_1, SPLIT in R_half!) ---")
    c1_split = R1Elem.monom(2, Fraction(0), 1)  # c1 = 1 -> z1 = sum_{k>=1} t^{1/2 - 1/2^k} in R_half!
    z1_rh = solve_as_in_rhalf_truncated(c1_split, depth=12)
    assert z1_rh is not None
    # Verify (z1_rh)^2 + t^{1/2} * z1_rh == 1 up to 1 - 1/2^12
    for q2 in [Fraction(3, 4), Fraction(5, 8), Fraction(7, 8), Fraction(9, 16), Fraction(11, 16), Fraction(13, 16)]:
        c2 = R1Elem.monom(2, q2, 1)
        prod = z1_rh * c2
        # Check whether truncation depth=12 was exact: need 1/2 - 1/2^13 + q2 >= 1 <=> q2 >= 1/2 + 1/2^13 (YES!)
        assert q2 > Fraction(1, 2) + Fraction(1, 1 << 12)
        inv_m4 = moore4_ray_invariant(prod)
        print(f"    c2 = t^({q2}): z1*c2 = {sorted(prod.terms.keys())} -> M_4 inv = {inv_m4} (solvable={not inv_m4})")

    # Now compare: for c1 ALREADY solvable in R_1 (e.g. c1 = 1 + t^{1/2}, z1 = 1), what is M_4(z2) = z1 * c2?
    # Wait: if c1 = 1 + t^{1/2} (solvable in BOTH R_1 and R_half with z1 = 1!), then z1 * c2 = c2!
    # For c2 = t^{3/4}: M_4 inv of t^{3/4} is {1: (0, 1)} (UNSOLVABLE!), whereas for c1 = 1 in R_half,
    # z1 = 1 + t^{1/4} + t^{3/8} + ..., so z1 * t^{3/4} = t^{3/4} (ONLY ONE TERM < 1!) -> SAME invariant!
    # WAIT A SECOND! Look at c2 = t^{5/8}: z1 * t^{5/8} = t^{5/8} + t^{7/8}!
    # Check M_4 invariant of t^{5/8} + t^{7/8}:
    #   1 - 5/8 = 3/8 (m=3, n=3 -> r=0), 1 - 7/8 = 1/8 (m=1, n=3 -> r=0) -> STILL unsolvable!
    # Check c2 = t^{9/16}: z1 * t^{9/16} = t^{9/16} + t^{13/16} + t^{15/16}!
    # NOW CHECK: What if c2 = t^{1/2} (EXACT CRITICAL BOUNDARY v(c2) = 1/2!!)?
    #   z1 * t^{1/2} = t^{1/2} + t^{3/4} + t^{7/8} + t^{15/16} + t^{31/32} + ... = sum_{n >= 1} t^{1 - 1/2^n}!!
    #   WAIT A SECOND!! STOP EVERYTHING!! FREEZE!!
    #   COMPUTE THE MOORE-4 INVARIANT OF sum_{n >= 1} t^{1 - 1/2^n}!!
    #   Along ray m = 1, the coefficients at n = 1, 2, 3, 4, 5, 6, ... are ALL 1!!
    #   Wait: in R_Hahn, (sum_{k >= 1} t^{1/4 - 1/2^{3k}}) solves M_4(z2) = sum_{n >= 1} t^{1 - 1/2^n}!!
    #   Wait: DOES IT SOLVE IN R_half?!
    #   Let's check! In M_half, z1 * t^{1/2} = t * w_1!
    #   M_4(z2) = z1 * t^{1/2} mod t <=> w_2^4 + w_2^2 + w_2 = w_1 (mod O_{M_half})!
    #   DOES w_2^4 + w_2^2 + w_2 = w_1 HAVE A SOLUTION IN M_half?!
    #   NO!! Because w_2^4 + w_2^2 + w_2 = w_1 has Galois group A_4 (or V_4 x C_3 -> no, C_2^2 = F_4 inside
    #   an A_4 extension over L, since Gal(M_half/L) = prod F_2 has NO element of order 3 — wait:
    #   over L(w_1), w_2^4 + w_2^2 + w_2 = w_1 has Galois group F_4 (elementary abelian of order 4!!),
    #   WAIT A MINUTE!! Over F_2, X^4 + X^2 + X = X(X+1)(X^2+X+1) -> its splitting field over L(w_1)
    #   has Galois group inside F_4 x_{semi} C_3 = A_4 ONLY IF F_4 is NOT in the base field!
    #   Here F_2 is the residue field, so the roots of X^4 + X^2 + X = 0 are {0, 1, omega, omega^2} in F_4!
    #   So Gal(L(w_2)/L(w_1)) sits inside F_4 rtimes Gal(F_4/F_2) = F_4 rtimes C_2 = D_4 (Wait: |D_4|=8,
    #   has elements of order 4!! Wait: let's check the Frobenius action on F_4: alpha -> alpha^2 fixes {0,1}
    #   and swaps omega <-> omega^2! That's C_2 acting on F_4 = F_2^2 by swapping two basis vectors -> D_4!)
    #   AND Gal(M_half/L) is ABELIAN of exponent 2! D_4 is NON-ABELIAN! So w_2^4 + w_2^2 + w_2 = w_1
    #   CANNOT split in M_half (unless w_1 in im(P) already, which fails because w_1 = t^{-1/2} + t^{-1/4} + ...
    #   would give (w_2^2 + w_2)^2 + (w_2^2 + w_2) = ... wait: P(w) = wp(w^2 + w) + w? Let's check!!).
    print("  Checking algebraic factorization of M_4(w) = w^4 + w^2 + w in char 2:")
    print("    w^4 + w^2 + w = (w^2 + w)^2 + w = wp(w^2) + w? No: wp(w)^2 + w = w^4 + w^2 + w.")
    print("    Note: over F_2(w_1), w^4 + w^2 + w = w_1 is separable with Galois group inside AGL_1(F_4) or D_4 -> NOT abelian exp 2!")

    # Check Direction 2 (Moore-4 -> AS): exists z1, z2: M_4(z1) = c1 AND A_beta(z2) = z1 * c2!
    # In R_1: ker(M_4) = {z in R_1 : v(z) >= 1/4, z = k*t^{1/4} + delta, v(delta) > 1/4}?
    # Wait: M_4(t^{1/4}) = t + t^{1/2}*t^{1/2} + t^{3/4}*t^{1/4} = 3*t = 0 mod t! YES!
    # So ker(M_4) = F_2 * t^{1/4} + m_{R_1}^{> 1/4} (for v(z) > 1/4: v(z^4)>1, v(t^{1/2} z^2)>1, v(t^{3/4} z)>1!).
    # Hence for v(c2) >= 3/4, z1 * c2 is INDEPENDENT of ker(M_4)!
    # Test c1 = M_4(1) = 1 + t^{1/2} + t^{3/4} (so z1 = 1 in BOTH R_1 and R_half!)
    # Then z1 * c2 = c2! At c2 = t^{3/4} (m=1, n=2):
    #   - In R_1: t^{3/4} NOT in H -> UNSOLVABLE!
    #   - In R_half: t^{3/4} IS in H (m = 1 == 1 mod 6!) -> SOLVABLE!
    # Wait: that just tests whether c2 in H, which is already parameterized by (beta, t^{3/4})!
    print("\n  --- Direction 2 (Moore-4 -> AS) exact kernel phase boundary ---")
    print("  ker(M_4) = F_2 * t^{1/4} + m^{> 1/4}; sharp phase boundary at v(c2) = 3/4.")
    print("  For c1 = M_4(1) = 1 + t^{1/2} + t^{3/4} (z1=1), z1*c2 = c2, so M_4->AS just inherits H-membership of c2.")


def part_b_frob_twisted_subspaces() -> None:
    print("\n================ PART B: FROBENIUS-TWISTED SUBSPACES H + F^{-1}(H) & H cap F^{-1}(H) ================")
    # Work on finite grid F_2[t^{1/2^K}]/(t) for K = 3, 4, 5!
    # Here F(x) = x^2 mod t, H = im(A_{t^{1/2}}), F^{-1}(H) = {x : x^2 in H}.
    # Compare exact codimensions of H, F^{-1}(H), H cap F^{-1}(H), and H + F^{-1}(H) in R_1 vs R_half!
    for K in (3, 4, 5):
        dim_V = 2 ** K  # basis: t^{j / 2^K} for j = 0 .. 2^K - 1
        # Map x -> ray_invariant(x) and x -> ray_invariant(x^2)
        for label, is_rh in [("R_1", False), ("R_half", True)]:
            # Collect all active rays m appearing in x or x^2
            rays_H: Set[int] = set()
            rays_Finv: Set[int] = set()
            basis_H_invs = []
            basis_Finv_invs = []
            for j in range(dim_V):
                q = Fraction(j, 2 ** K)
                e = R1Elem.monom(2, q, 1)
                inv1 = {m: v for m, v in e.ray_invariant(None).items() if not (is_rh and is_split_rhalf(m))}
                inv2 = {m: v for m, v in e.frob(1).ray_invariant(None).items() if not (is_rh and is_split_rhalf(m))}
                rays_H.update(inv1.keys())
                rays_Finv.update(inv2.keys())
                basis_H_invs.append(inv1)
                basis_Finv_invs.append(inv2)
            rH = sorted(rays_H)
            rF = sorted(rays_Finv)
            rows_H = [[inv.get(m, 0) for inv in basis_H_invs] for m in rH]
            rows_F = [[inv.get(m, 0) for inv in basis_Finv_invs] for m in rF]
            codim_H = rank_mod(rows_H, dim_V, 2)
            codim_F = rank_mod(rows_F, dim_V, 2)
            codim_inter = rank_mod(rows_H + rows_F, dim_V, 2)
            # dim(H + F^{-1}(H)) = dim(H) + dim(F^{-1}(H)) - dim(H cap F^{-1}(H))
            # => codim(H + F^{-1}(H)) = codim_H + codim_F - codim_inter!
            codim_sum = codim_H + codim_F - codim_inter
            print(
                f"  K={K} (dim={dim_V:2d}) {label:6s}: codim(H)={codim_H:2d}, codim(F^-1(H))={codim_F:2d}, "
                f"codim(H cap F^-1(H))={codim_inter:2d}, codim(H + F^-1(H))={codim_sum:2d}"
            )


def part_c_nonlinear_perturbation() -> None:
    print("\n================ PART C: NONLINEAR ENDOMORPHISM PERTURBATION z^2 + t^{1/2} z + t^{3/4} z^3 = c ================")
    # Check image of N(z) = z^2 + t^{1/2} z + t^{3/4} z^3 on F_2[t^{1/2^K}]/(t) for K = 3 (dim 8, 256 elements)
    # and K = 4 (test image modulo ray invariants!).
    # Wait: compare N(z) with A_beta(z) = z^2 + t^{1/2} z!
    # Notice: for z = c_0 + delta (v(delta) > 0):
    #   z^3 = c_0 + c_0 * delta + c_0 * delta^2 + delta^3
    #   t^{3/4} z^3 = c_0 * t^{3/4} + c_0 * t^{3/4} delta + ... (ONLY terms of z with v < 1/4 survive in t^{3/4} z^3!)
    #   Check! Since t^{3/4} * z^3 is ONLY affected by z mod t^{1/4}:
    #     For fixed z_0 = z mod t^{1/4}, writing z = z_0 + w (v(w) >= 1/4):
    #     N(z_0 + w) = N(z_0) + w^2 + t^{1/2} w + t^{3/4} (z_0^2 w + z_0 w^2 + w^3)
    #                = N(z_0) + w^2 + t^{1/2} w  (mod t)!! Because v(t^{3/4} w) >= 1, so ALL w-terms in t^{3/4} z^3 VANISH MOD t!!
    # OH!! WHAT A CLEAN EXACT ALGEBRAIC COLLAPSE!!
    # Let's verify computationally on ALL 256 elements at K = 3 AND check the shift set { ray_inv(t^{3/4} z_0^3) }!
    K = 3
    beta = R1Elem.monom(2, Fraction(1, 2), 1)
    gam = R1Elem.monom(2, Fraction(3, 4), 1)
    exps = [Fraction(j, 2 ** K) for j in range(2 ** K)]
    img_rays_r1: Set[Tuple[Tuple[int, int], ...]] = set()
    img_rays_rh: Set[Tuple[Tuple[int, int], ...]] = set()
    for mask in range(2 ** len(exps)):
        z = R1Elem(2, {exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1})
        nz = z.frob(1) + beta * z + gam * (z * z * z)
        ri1 = nz.ray_invariant(None)
        ri2 = {m: v for m, v in ri1.items() if not is_split_rhalf(m)}
        img_rays_r1.add(tuple(sorted(ri1.items())))
        img_rays_rh.add(tuple(sorted(ri2.items())))
    print(f"  At K=3 (all 256 z in F_2[t^(1/8)]/(t)):")
    print(f"    Distinct ray-invariant cosets hit by N(z) in R_1:    {len(img_rays_r1)} -> {sorted(img_rays_r1)}")
    print(f"    Distinct ray-invariant cosets hit by N(z) in R_half: {len(img_rays_rh)} -> {sorted(img_rays_rh)}")
    # Test K = 4 on z_0 supported on [0, 1/4) = {0, 1/16, 2/16, 3/16} (16 cosets!)
    exps_low = [Fraction(j, 16) for j in range(4)]
    cosets_r1: Set[Tuple[Tuple[int, int], ...]] = set()
    cosets_rh: Set[Tuple[Tuple[int, int], ...]] = set()
    for mask in range(2 ** len(exps_low)):
        z0 = R1Elem(2, {exps_low[i]: 1 for i in range(len(exps_low)) if (mask >> i) & 1})
        shift = gam * (z0 * z0 * z0)
        ri1 = shift.ray_invariant(None)
        ri2 = {m: v for m, v in ri1.items() if not is_split_rhalf(m)}
        cosets_r1.add(tuple(sorted(ri1.items())))
        cosets_rh.add(tuple(sorted(ri2.items())))
    print(f"  At K=4 (all 16 z_0 mod t^(1/4), proving im(N) = union of H-cosets shifted by t^(3/4)*z_0^3):")
    print(f"    Distinct H-cosets in R_1:    {len(cosets_r1)} -> {sorted(cosets_r1)}")
    print(f"    Distinct H-cosets in R_half: {len(cosets_rh)} -> {sorted(cosets_rh)}")


def main() -> None:
    print("Exp 07: Coupled Moore-Heisenberg, F-Twisted Subspaces, & Nonlinear Perturbations in R_1 vs R_half")
    part_a_coupled_moore_heisenberg()
    part_b_frob_twisted_subspaces()
    part_c_nonlinear_perturbation()


if __name__ == "__main__":
    main()
