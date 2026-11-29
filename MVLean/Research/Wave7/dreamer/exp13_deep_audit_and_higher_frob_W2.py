#!/usr/bin/env python3
r"""Exp 13 (Bonus Self-Audit & Deep Dive):
(A) Higher-Frobenius Multi-Power AS Intersections W_r(z, D) for z = w^4 and z = w^8 in F_2((t)):
    Tests whether our Exp 12 Universal 3-Power Collapse Theorem (dim W_2 = 1 for z = w^2 with v(w-1)=1)
    lifts to a universal constant dim depending ONLY on e = v_2(v(z-1)) (algebraic == transcendental!),
    OR if higher Frobenius depth breaks algebraic vs transcendental!
(B) Self-Audit of Exp 06 Spec_2(y) = (3,) in R_half:
    Explicitly verifies that R_half ALSO realizes ALL 4/4 splitting spectra at N=2
    (closing the finite-grid miss in Exp 06 Part A!).
(C) All-Prime Parameter-Free Nodal Cubic IP Verification (p = 3!):
    Verifies our Exp 10 all-prime generalization
      phi_p(a; b) <=> exists y in L: (y^p - a^{p-1}*y = a^{p+1}) /\ (b*y in wp(L))
    shatters ALL 2^3 = 8 subsets in perfect L = F_3((t))^perf!
"""

from __future__ import annotations
from fractions import Fraction
from typing import Dict, List, Set, Tuple
from laurent_lib import Laurent, R1Elem, nullspace_mod
from exp06_r1_vs_rhalf_ray_matrix import inv_unit_r1, is_split_in_rhalf, pow_r1
from exp09_perfect_L_punctured_laurent_curves import PerfL
from exp12_power_as_intersections_alg_vs_trans import build_unit_suite_p2, compute_dim_Wr


def part_a_higher_frob_W2() -> None:
    print("\n================ PART A: HIGHER-FROBENIUS W_r(z, D) FOR z = w^4 AND z = w^8 (p=2) ================")
    base_sq = build_unit_suite_p2(prec=120)
    Ds = [8, 12, 16, 20, 24, 28, 32, 40]
    for pow_label, extra_sq in [("z = w^4 (v(z-1) = 4)", 1), ("z = w^8 (v(z-1) = 8)", 2)]:
        print(f"\n*** {pow_label} ***")
        suite = {nm: z.frob(extra_sq).truncate(120) for nm, z in base_sq.items()}
        for w_label, powers in [
            ("W_1 [0, 1]", [0, 1]),
            ("W_2 [0, 1, 2]", [0, 1, 2]),
            ("W_3 [0, 1, 2, 3]", [0, 1, 2, 3]),
        ]:
            print(f"\n  --- {w_label} ---")
            hdr = f"    {'z candidate':20s} | " + " ".join(f"D={D:2d}" for D in Ds)
            print(hdr)
            print("    " + "-" * (len(hdr) - 4))
            rows_seen = set()
            for nm, z in suite.items():
                dims = tuple(compute_dim_Wr(2, z, powers, D) for D in Ds)
                rows_seen.add(dims)
                print(f"    {nm:20s} | " + " ".join(f"{dm:4d}" for dm in dims))
            print(f"    -> Distinct growth rows across all 8 alg/trans candidates: {len(rows_seen)}")


def part_b_spec2_rhalf_audit() -> None:
    print("\n================ PART B: SELF-AUDIT OF Spec_2(y) = (3,) IN R_half ================")
    # Find explicit y in R_1 with y^4 = 0, y^3 != 0 realizing ALL 4/4 spectra in R_half:
    # Use Probe 1D's map t -> s = t / (1 + t^{1/4}) = t * (1 + t^{1/4} + t^{1/2} + t^{3/4} + ...)
    # Under t -> s, s^{1/4} = t^{1/4} * (1 + t^{1/16} + t^{2/16} + t^{3/16} + ...) mod t!
    # Search units u = 1 + sum_{j} c_j t^{q_j} with denominator 32 (including 1/16, 1/32, 3/32, 1/4, 1/8, ...)
    N = 2
    odd_ms = [1, 3]
    # Include both coarse (1/4, 1/8) and fine (1/16, 1/32, 3/32, 5/32, 7/32, 9/32, 11/32) exponents!
    exps = [
        Fraction(1, 32), Fraction(1, 16), Fraction(3, 32), Fraction(1, 8),
        Fraction(5, 32), Fraction(3, 16), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2),
    ]
    t_step = R1Elem.monom(2, Fraction(1, 4), 1)
    found: Dict[Tuple[int, ...], R1Elem] = {}
    for mask in range(2 ** len(exps)):
        u = R1Elem(2, {Fraction(0): 1, **{exps[i]: 1 for i in range(len(exps)) if (mask >> i) & 1}})
        y = t_step * u
        u_inv_4 = pow_r1(inv_unit_r1(u), 4)
        sp = []
        for m in odd_ms:
            ym = pow_r1(y, 4 - m)
            ri = (u_inv_4 * ym).ray_invariant(None)
            ri_rh = {mm: vv for mm, vv in ri.items() if not is_split_in_rhalf(mm)}
            if not ri_rh:
                sp.append(m)
        key = tuple(sp)
        if key not in found:
            found[key] = u
        if len(found) == 4:
            break
    print(f"  Realized {len(found)}/4 spectra in R_half at N=2: {sorted(found.keys())}")
    for key in sorted(found):
        print(f"    Spec={str(key):8s}: witness u = {sorted(found[key].terms.keys())}")
    assert len(found) == 4, f"Expected 4/4 spectra in R_half, got {len(found)}"
    print("  SELF-AUDIT PASSED: R_half realizes ALL 4/4 splitting spectra at N=2 (matching R_1 100%)!")


def part_c_odd_prime_p3_nodal_ip() -> None:
    print("\n================ PART C: ALL-PRIME PARAMETER-FREE CURVE W_1 IP (p = 3 VERIFICATION) ================")
    # Formula over L = F_3((t))^perf (ZERO parameters, ZERO nested AS!):
    #   phi_3(a; b) <=> exists y in L: (y^3 - a^2 * y = a^4) /\ (b * y in wp(L))
    # Divide by a^3: (y/a)^3 - (y/a) = a => a = u^3 - u, y_k = a * (u + k) for k in F_3 = {0, 1, 2}!
    # Choose N = 3 values r_0 < r_1 < r_2 in Z[1/3]_{>0} with 3 * r_2 < 4 * r_0 (i.e. r_2 / r_0 < 4/3)!
    # Take r_0 = 7/9, r_1 = 8/9, r_2 = 9/9 = 1 -> 3 * max = 3 < 28/9 = 4 * min!
    #Wait: 3 * 1 = 3 = 27/9 < 28/9 = 4 * (7/9)!
    # For EVERY b with 27/9 < v(b) < 28/9:
    #   v(b * a_i) = v(b) - 3*r_i > 3 - 3 = 0 => b * a_i in m_L subset wp(L) (ALL 3 SHEETS IDENTICAL mod wp!)
    #   v(b * y_i) = v(b) - 4*r_i < 28/9 - 28/9 = 0 (NONTRIVIAL POLES!)
    p = 3
    prec = Fraction(6, 1)
    rs = [Fraction(7, 9), Fraction(8, 9), Fraction(1, 1)]
    a_list: List[PerfL] = []
    sheets_list: List[List[PerfL]] = []
    for r in rs:
        u = PerfL.monom(p, -r, 1, prec)
        a = u * u * u - u
        sheets = [a * (u + PerfL.const(p, k, prec)) for k in range(p)]
        # Verify EVERY sheet satisfies y^3 - a^2 * y - a^4 == 0!
        a2 = a * a
        a4 = a2 * a2
        for y in sheets:
            chk = y * y * y - a2 * y - a4
            assert chk.val() is None or chk.val() >= prec - Fraction(4), f"Curve check failed: {chk.val()}"
        a_list.append(a)
        sheets_list.append(sheets)

    # Basis for b in (3, 4) = (p*r_2, (p+1)*r_2)!
    # Crucial insight from self-audit: EVERY term q > 3 kills sheet ambiguity (b*a_i in m_L for all i!),
    # while terms in (28/9, 4) vanish on y_0 and provide 3-adic cancellation partners for y_1 (up to 32/9)
    # and y_2 (up to 4), ensuring every ker(M_i) is rich!
    # Include base poles in (3, 28/9) plus their 3-adic cancellation partners for y_0, y_1, y_2:
    b_set: Set[Fraction] = set()
    # Fine grid inside (3, 28/9) = (81/27, 84/27): use denom 81 -> 244/81 .. 251/81, plus denom 243 -> 730..755
    for j in range(244, 252):
        q = Fraction(j, 81)
        b_set.add(q)
        for r in rs:
            si = 4 * r
            d0 = si - q
            if d0 > 0:
                b_set.add(si - d0 / 3)
                b_set.add(si - d0 / 9)
    # Also add second-round cancellation partners (when canceling y_1 creates a pole in y_2, cancel that in y_2!):
    for q in list(b_set):
        for r in rs:
            si = 4 * r
            d0 = si - q
            if d0 > 0:
                b_set.add(si - d0 / 3)
    b_set.add(Fraction(5, 1))
    b_exps = sorted(q for q in b_set if Fraction(3) < q <= Fraction(5))
    b_basis = [PerfL.monom(p, q, 1, prec) for q in b_exps]

    mats_i: List[List[List[int]]] = []
    for i in range(3):
        invs = [(bk * sheets_list[i][0]).wp_class() for bk in b_basis]
        rays = sorted({m for inv in invs for m, _ in inv})
        mat = [[dict(inv).get(m, 0) for inv in invs] for m in rays]
        mats_i.append(mat)

    shattered = 0
    for mask in range(8):
        S = [i for i in range(3) if (mask >> i) & 1]
        S_bar = [i for i in range(3) if not ((mask >> i) & 1)]
        eq_rows = [row for i in S for row in mats_i[i]]
        ns = nullspace_mod(eq_rows, len(b_basis), p) if eq_rows else [
            [1 if j == k else 0 for j in range(len(b_basis))] for k in range(len(b_basis))
        ]

        def in_ker(vec: List[int], idx: int) -> bool:
            for row in mats_i[idx]:
                if sum(a * b for a, b in zip(row, vec)) % p != 0:
                    return False
            return True

        useful = [v for v in ns if any(not in_ker(v, j) for j in S_bar)] if S_bar else ns
        cands = list(useful)
        for i1 in range(min(len(useful), 10)):
            for i2 in range(i1 + 1, min(len(useful), 10)):
                for c2 in (1, 2):
                    cands.append([(useful[i1][c] + c2 * useful[i2][c]) % p for c in range(len(b_basis))])
        found = None
        for vec in cands:
            b_cand = PerfL(p, {b_exps[k]: c for k, c in enumerate(vec) if c}, prec)
            if b_cand.is_zero():
                continue
            ok = True
            for i in range(3):
                # Check ALL 3 sheets!
                holds_i = any((b_cand * y).wp_class() == () for y in sheets_list[i])
                if holds_i != (i in S):
                    ok = False
                    break
            if ok:
                found = b_cand
                break
        if found is not None:
            shattered += 1
    print(f"  p=3 Parameter-Free Curve y^3 - a^2*y = a^4 + 1-step W_1 (b*y in wp(L)):")
    print(f"  RESULT: Shattered {shattered}/8 subsets of {{a_0, a_1, a_2}} in L = F_3((t))^perf!")
    assert shattered == 8, f"Expected 8/8, got {shattered}"
    print("  *** VERIFIED! Odd-prime p=3 parameter-free nodal curve + 1 W_1 atom shatters 8/8 subsets! ***")


def main() -> None:
    print("Exp 13: Bonus Self-Audit — Higher-Frobenius W_r, R_half Spec_2, & p=3 Curve W_1 IP")
    part_a_higher_frob_W2()
    part_b_spec2_rhalf_audit()
    part_c_odd_prime_p3_nodal_ip()


if __name__ == "__main__":
    main()
