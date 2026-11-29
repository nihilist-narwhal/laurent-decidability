#!/usr/bin/env python3
"""Exp 06: Weird R_1 vs R_half Games — Part 1:
(A) Splitting-Spectrum Realizability in R_1 vs R_half:
    For y in R with y^{2^N} = 0, y^{2^N - 1} != 0 and beta = y^{2^{N-1}},
    define Spec_N(y) = { odd m in [1..2^N - 1] : y^{2^N - m} in im(A_beta) }.
    Which subsets of {1, 3, ..., 2^N - 1} can be realized in R_1 vs R_half?!
(B) 2-Parameter Ray-Matrix Rank Jumps:
    Given tuples (x_1..x_r) and (y_1..y_s) in R_1 vs R_half, compute the exact
    F_2-rank of the bilinear ray matrix M_{i,j} = [x_i * y_j in H] and the
    joint rank of the multi-ray evaluation matrix Psi_m(x_i * y_j), hunting for
    any rank jump or forbidden pattern between R_1 and R_half!
"""

from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Set, Tuple
from laurent_lib import R1Elem, as_ray_decompose, rank_mod


def is_split_in_rhalf(m: int) -> bool:
    """In R_half (p=2), odd ray m splits iff m == 1 mod 6."""
    return (m % 2 == 1) and (m % 6 == 1)


def pow_r1(x: R1Elem, n: int) -> R1Elem:
    res = R1Elem.monom(x.p, Fraction(0), 1)
    base = x
    e = n
    while e > 0:
        if e & 1:
            res = res * base
        e >>= 1
        if e:
            base = base * base
    return res


def inv_unit_r1(u: R1Elem) -> R1Elem:
    """Invert a unit u = 1 + m (v(m) > 0) in R_1 = F_2[t^{1/2^oo}]/(t)."""
    assert u.p == 2 and u.terms.get(Fraction(0), 0) == 1
    m = R1Elem(2, {q: c for q, c in u.terms.items() if q > 0})
    if not m.terms:
        return u
    # (1 + m)^{-1} = 1 + m + m^2 + m^3 + ... (terminates since v(m) > 0 and mod t!)
    res = R1Elem.monom(2, Fraction(0), 1)
    cur = m
    while cur.terms:
        res = res + cur
        cur = cur * m
    return res


def critical_in_im_Abeta(c: R1Elem, beta: R1Elem, split_rhalf: bool = False) -> bool:
    """For critical beta = u * t^{1/2} (u in R_1^*), test whether c in im(A_beta)
    in R_1 (split_rhalf=False) or in R_half (split_rhalf=True).
    Exact identity: z^2 + (u t^{1/2}) z = c mod t
      <=> (z/u)^2 + t^{1/2} (z/u) = u^{-2} c mod t
      <=> u^{-2} c in H = im(A_{t^{1/2}})!
    """
    # Extract unit u = beta / t^{1/2} (defined mod t^{1/2}, so u^2 is well-defined mod t!)
    assert beta.val() == Fraction(1, 2)
    u_terms = {q - Fraction(1, 2): coeff for q, coeff in beta.terms.items()}
    u = R1Elem(2, u_terms)
    u_inv = inv_unit_r1(u)
    u_inv_sq = u_inv * u_inv
    scaled = u_inv_sq * c
    if not split_rhalf:
        return scaled.in_H(None)
    # In R_half: drop all odd m == 1 mod 6
    inv = scaled.ray_invariant(None)
    rem = {m: v for m, v in inv.items() if not is_split_in_rhalf(m)}
    return len(rem) == 0


def part_a_splitting_spectra() -> None:
    print("\n================ PART A: SPLITTING SPECTRA Spec_N(y) IN R_1 vs R_half ================")
    # For N = 2 (odd m in {1, 3}) and N = 3 (odd m in {1, 3, 5, 7}):
    # Take y = t^{1/2^N} * u where u in 1 + m_{R_1} is drawn from a grid F_2[t^{1/2^K}]/(t).
    # Notice: y^{2^N} = 0, y^{2^N - 1} != 0, and beta = y^{2^{N-1}} = t^{1/2} * u^{2^{N-1}}.
    # Wait: u^{2^{N-1}} only depends on u mod t^{1/2^N}, wait NO:
    #   beta = t^{1/2} * u^{2^{N-1}} mod t ONLY depends on u^{2^{N-1}} mod t^{1/2}, i.e., u mod t^{1/2^N}!
    #   AND y^{2^N - m} = t^{1 - m/2^N} * u^{2^N - m} mod t depends on u mod t^{m/2^N}!
    #   WAIT A SECOND!! Look at that:
    #   u^{-2^N} * y^{2^N - m} = t^{1 - m/2^N} * u^{-m} mod t!
    #   SO Spec_N(y) ONLY DEPENDS ON u mod t^{(2^N - 1)/2^N} (i.e. ALL terms of u with q < 1 - 1/2^N)!
    #   Wait: if u = 1 + sum_{j=1}^{M} a_j t^{j/2^K}, let's test K = N+1, N+2!

    for N, K in [(2, 3), (2, 4), (3, 4)]:
        odd_ms = list(range(1, 2 ** N, 2))
        # Basis exponents for u - 1: j / 2^K for 1 <= j < 2^K - 2^{K-N} (actually all j up to 2^K - 1, wait:
        # exponent q >= 1/2^N doesn't affect beta = y^{2^{N-1}}, wait: q < 1 - 1/2^N DOES affect y^{2^N - m}!)
        # Keep grid size <= 10 bits for exhaustive search, or structured basis for larger K.
        exps = [Fraction(j, 2 ** K) for j in range(1, 2 ** K)]
        if len(exps) > 11:
            # Sample first 11 fractional exponents + all dyadic 1/2^a, 3/2^a
            exps = exps[:11]
        n_bits = len(exps)
        specs_r1: Set[Tuple[int, ...]] = set()
        specs_rh: Set[Tuple[int, ...]] = set()
        # Also track full linear-subspace dimension of {P in F_2[y]_{<2^N} : P(y) in im(A_beta)} / trivial
        dims_r1: Set[int] = set()
        dims_rh: Set[int] = set()

        t_step = R1Elem.monom(2, Fraction(1, 2 ** N), 1)
        for mask in range(2 ** n_bits):
            u_terms = {Fraction(0): 1}
            for b_idx, q in enumerate(exps):
                if (mask >> b_idx) & 1:
                    u_terms[q] = 1
            u = R1Elem(2, u_terms)
            y = t_step * u
            beta = pow_r1(y, 2 ** (N - 1))
            # Precompute u_inv_sq for beta = t^{1/2} * u^{2^{N-1}}
            # Note: beta / t^{1/2} = u^{2^{N-1}} mod t^{1/2}, so (beta/t^{1/2})^{-2} = u^{-2^N} mod t!
            u_inv = inv_unit_r1(u)
            u_inv_2N = pow_r1(u_inv, 2 ** N)

            sp1 = []
            sp2 = []
            # Build ray-invariant matrix over all odd m < 2^N to compute subspace dim!
            invs1 = []
            invs2 = []
            for m in odd_ms:
                ym = pow_r1(y, 2 ** N - m)
                scaled = u_inv_2N * ym
                ri1 = scaled.ray_invariant(None)
                ri2 = {mm: vv for mm, vv in ri1.items() if not is_split_in_rhalf(mm)}
                if not ri1:
                    sp1.append(m)
                if not ri2:
                    sp2.append(m)
                invs1.append(ri1)
                invs2.append(ri2)
            specs_r1.add(tuple(sp1))
            specs_rh.add(tuple(sp2))

            # Compute nullity (= dim of linear combos of odd y^{2^N - m} landing in im(A_beta))
            all_rays1 = sorted({mm for ri in invs1 for mm in ri})
            if all_rays1:
                rows1 = [[ri.get(mm, 0) for ri in invs1] for mm in all_rays1]
                rk1 = rank_mod(rows1, len(odd_ms), 2)
            else:
                rk1 = 0
            dims_r1.add(len(odd_ms) - rk1)

            all_rays2 = sorted({mm for ri in invs2 for mm in ri})
            if all_rays2:
                rows2 = [[ri.get(mm, 0) for ri in invs2] for mm in all_rays2]
                rk2 = rank_mod(rows2, len(odd_ms), 2)
            else:
                rk2 = 0
            dims_rh.add(len(odd_ms) - rk2)

        total_subsets = 2 ** len(odd_ms)
        only_r1 = specs_r1 - specs_rh
        only_rh = specs_rh - specs_r1
        print(f"  N={N} (odd m={odd_ms}), K={K} ({n_bits} unit bits, {2**n_bits} units):")
        print(f"    |Spec_N realized in R_1|    = {len(specs_r1)}/{total_subsets}, nullity dims = {sorted(dims_r1)}")
        print(f"    |Spec_N realized in R_half| = {len(specs_rh)}/{total_subsets}, nullity dims = {sorted(dims_rh)}")
        print(f"    Realized ONLY in R_1:    {sorted(only_r1)[:6]}")
        print(f"    Realized ONLY in R_half: {sorted(only_rh)[:6]}")
        if len(specs_r1) < total_subsets:
            missing_r1 = [
                tuple(m for i, m in enumerate(odd_ms) if (s >> i) & 1)
                for s in range(total_subsets)
                if tuple(m for i, m in enumerate(odd_ms) if (s >> i) & 1) not in specs_r1
            ]
            print(f"    MISSING from R_1 (on this grid): {missing_r1[:8]}")


def part_b_ray_matrix_ranks() -> None:
    print("\n================ PART B: 2-PARAMETER RAY-MATRIX RANK JUMPS (R_1 vs R_half) ================")
    # Take x_i = t^{q_i} and y_j = t^{r_j} over a dyadic grid in [0, 1) cap Z[1/2].
    # Build the binary matrix M_{i,j} = 1[x_i * y_j in H] and also shifted M^{(u)}_{i,j} = 1[u * x_i * y_j in H]
    # Note: for pure monomials t^{q_i} * t^{r_j} = t^{q_i + r_j}:
    #   - If q_i + r_j >= 1: 0 in H -> 1!
    #   - If q_i + r_j < 1: in R_1, NEVER in H (every single monomial has nonzero ray invariant!)!
    #     In R_half, IN H iff ray(q_i + r_j) == 1 mod 6!!
    # WAIT A SECOND!! For pure monomials, M_{i,j} is DIFFERENT — of course, because pure monomials
    # aren't definable! What about for a DEFINABLE family (e.g., powers y^i * y^j = y^{i+j}, a HANKEL matrix!!)?
    # STOP AND TEST THE HANKEL MATRIX H_{i,j}(y) = 1[y^{i+j} in im(A_{y^{2^{N-1}}})] FOR ALL y!
    N = 4  # y^16 = 0, y^15 != 0! Hankel matrix of size 8 x 8 on powers y^i * y^j!
    # Even more interesting: Hankel matrix of y^{a_i + b_j} for i,j in 0..2^N - 1!
    # Notice: y^k in im(A_beta) for EVEN k >= 2^N? Wait: for k = 2^N - m (m odd), y^k is an odd ray!
    # For k = 2^N - 2*m0 (even k < 2^N): y^{2^N - 2m0} = (y^{2^{N-1} - m0})^2 = y^{2^{N-1}-m0} * beta + ...
    # Actually y^{2^N - 2m0} has SAME ray invariant as y^{2^N - m0}!!
    # So the Hankel matrix M_{i,j}(y) = 1[y^{i+j} in im(A_beta)] for 0 <= i, j < 2^N is a PURELY RING-DEFINABLE
    # invariant of a single parameter y!
    print(f"  Testing Hankel membership matrix M_{{i,j}}(y) = 1[y^(i+j) in im(A_beta)] at N={N} (16x16):")
    t_step = R1Elem.monom(2, Fraction(1, 2 ** N), 1)
    test_units = [
        ("u = 1 (std)", R1Elem.monom(2, Fraction(0), 1)),
        ("u = 1 + t^(1/16)", R1Elem(2, {Fraction(0): 1, Fraction(1, 16): 1})),
        ("u = 1 + t^(1/32)", R1Elem(2, {Fraction(0): 1, Fraction(1, 32): 1})),
        ("u = 1 + t^(1/64)", R1Elem(2, {Fraction(0): 1, Fraction(1, 64): 1})),
        ("u = (1 + t^(1/4))^(-1/16) ~ 1+t^(1/64)+...", inv_unit_r1(R1Elem(2, {Fraction(0): 1, Fraction(1, 64): 1}))),
        ("u = 1 + t^(3/32)", R1Elem(2, {Fraction(0): 1, Fraction(3, 32): 1})),
    ]
    for label, u in test_units:
        y = t_step * u
        u_inv_2N = pow_r1(inv_unit_r1(u), 2 ** N)
        # Compute membership of y^k for k = 0..30 in R_1 and R_half
        mem_r1 = []
        mem_rh = []
        for k in range(2 * (2 ** N)):
            if k >= 2 ** N:
                mem_r1.append(1)
                mem_rh.append(1)
            else:
                yk = pow_r1(y, k)
                ri1 = (u_inv_2N * yk).ray_invariant(None)
                ri2 = {mm: vv for mm, vv in ri1.items() if not is_split_in_rhalf(mm)}
                mem_r1.append(1 if not ri1 else 0)
                mem_rh.append(1 if not ri2 else 0)
        mat1 = [[mem_r1[i + j] for j in range(2 ** N)] for i in range(2 ** N)]
        mat2 = [[mem_rh[i + j] for j in range(2 ** N)] for i in range(2 ** N)]
        rk1 = rank_mod(mat1, 2 ** N, 2)
        rk2 = rank_mod(mat2, 2 ** N, 2)
        cnt1 = sum(mem_r1[: 2 ** N])
        cnt2 = sum(mem_rh[: 2 ** N])
        print(f"    {label:42s}: R_1(hits={cnt1:2d}/16, Hankel_rk={rk1:2d}) | R_half(hits={cnt2:2d}/16, Hankel_rk={rk2:2d})")


def main() -> None:
    print("Exp 06: R_1 vs R_half Splitting Spectra & 2-Parameter Ray-Matrix Rank Jumps")
    part_a_splitting_spectra()
    part_b_ray_matrix_ranks()


if __name__ == "__main__":
    main()
