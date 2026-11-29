#!/usr/bin/env python3
"""Exp 02: Non-abelian finite-group Galois covers (A_4, S_4, PSL_2(F_p)) and
twisted Frobenius equations (z^p - z = x^d + t x^e) in F_p((t)) tested against H vs S1-S4.

Part A: Wild non-abelian polynomial families parameterized by y in {H, S1..S4}:
  - p=2: S_3 cubic z^3 + y z + u y = 0; wild A_4/S_4 quartics z^4 + y z^2 + u y z + 1 = 0
         and Moore-4 A_4 cover z^4 + y z^2 + y^2 z = c;
  - p=3: wild A_4/S_4 quartic z^4 + y z + u = 0 and nonlinear AS z^3 - u y z^2 - z = y;
  - p=5: Abhyankar non-solvable PSL_2(F_5) ~ A_5 cover z^6 + y z + u = 0 and z^6 + y z^5 + u y = 0.

Part B: Twisted Frobenius image { [x^d + t x^e]_wp : x in O_K or pole-bounded } and
        multiplier kernels { u in m : exists x, u*y == x^d + t*x^e mod wp }.
"""

from __future__ import annotations
from typing import Dict, List, Set, Tuple
from laurent_lib import Laurent, as_pole_class, benchmarks, find_roots_laurent, is_in_wp


def test_galois_family(
    title: str,
    p: int,
    k: int,
    poly_builder,
    u_candidates: List[Tuple[str, Laurent]],
) -> None:
    d = p ** k
    prec = max(4 * d + 30, 90)
    bms = benchmarks(p, k, prec)
    print(f"\n=== {title} (p={p}, k={k}, d={d}) ===")
    results: Dict[str, List[int]] = {}
    for name, y in bms.items():
        cnts = []
        for _, u in u_candidates:
            poly = poly_builder(y, u, prec)
            rts = find_roots_laurent(poly, target_prec=2 * d + 12, max_depth=80)
            cnts.append(len(rts))
        results[name] = cnts
    h_res = results["H"]
    for name, cnts in results.items():
        nonzero = sum(1 for c in cnts if c > 0)
        diffs = [
            (u_candidates[i][0], cnts[i], h_res[i])
            for i in range(len(cnts))
            if cnts[i] != h_res[i]
        ]
        diff_msg = "IDENTICAL to H" if not diffs else f"{len(diffs)} diffs vs H, e.g. {diffs[:4]}"
        print(f"  {name:10s}: solvable={nonzero:2d}/{len(cnts):2d}, root_sum={sum(cnts):3d} | {diff_msg}")


def part_a_nonabelian_covers() -> None:
    print("\n================ PART A: NON-ABELIAN GALOIS COVERS ================")

    # 1. p=2, k=2 and k=3: Wild S_3 cubic z^3 + y*z + u*y = 0 and A_4/S_4 quartic z^4 + y*z^2 + u*y*z + 1 = 0
    for k in (2, 3):
        p = 2
        d = 2 ** k
        prec = max(4 * d + 30, 90)
        # Scan u across monomials t^e and binomials t^e + t^{e+1}, t^e + t^{e+2}
        u_cands: List[Tuple[str, Laurent]] = []
        for e in range(1, 2 * d + 2):
            u_cands.append((f"t^{e}", Laurent.monom(p, e, 1, prec)))
        for e in range(max(1, d - 2), d + 3):
            u_cands.append((f"t^{e}+t^{e+1}", Laurent(p, {e: 1, e + 1: 1}, prec)))
            u_cands.append((f"t^{e}+t^{e+2}", Laurent(p, {e: 1, e + 2: 1}, prec)))

        # S_3 cubic: z^3 + y z + u y = 0
        def s3_cubic(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
            return [u * y, y, Laurent.zero(2, pr), Laurent.const(2, 1, pr)]

        test_galois_family("Wild S_3 cubic: z^3 + y*z + u*y = 0", 2, k, s3_cubic, u_cands)

        # Wild A_4 / S_4 quartic: z^4 + y*z^2 + u*y*z + 1 = 0 (at u=t^e, discriminant / resolvent cubic is non-trivial)
        def s4_quartic(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
            return [Laurent.const(2, 1, pr), u * y, y, Laurent.zero(2, pr), Laurent.const(2, 1, pr)]

        test_galois_family("Wild A_4/S_4 quartic: z^4 + y*z^2 + u*y*z + 1 = 0", 2, k, s4_quartic, u_cands)

        # Wild A_4 Moore-4: z^4 + (u*y)*z^2 + y*z + 1 = 0
        def a4_moore(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
            return [Laurent.const(2, 1, pr), y, u * y, Laurent.zero(2, pr), Laurent.const(2, 1, pr)]

        test_galois_family("Wild Moore-4 A_4: z^4 + (u*y)*z^2 + y*z + 1 = 0", 2, k, a4_moore, u_cands)

    # 2. p=3, k=1 and k=2: Wild A_4/S_4 quartic z^4 + y*z + u*y = 0 AND nonlinear AS z^3 - u*y*z^2 - z - y = 0
    for k in (1, 2):
        p = 3
        d = 3 ** k
        prec = max(4 * d + 30, 90)
        u_cands = []
        for e in range(1, d + 5):
            for c in (1, 2):
                u_cands.append((f"{c}t^{e}", Laurent.monom(p, e, c, prec)))
        for e in range(max(1, d - 1), d + 2):
            u_cands.append((f"t^{e}+t^{e+1}", Laurent(p, {e: 1, e + 1: 1}, prec)))

        # Abhyankar A_4/S_4 quartic: z^4 + y*z + u*y = 0
        def abh_q4(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
            return [u * y, y, Laurent.zero(3, pr), Laurent.zero(3, pr), Laurent.const(3, 1, pr)]

        test_galois_family("Abhyankar A_4/S_4 quartic: z^4 + y*z + u*y = 0", 3, k, abh_q4, u_cands)

        # Non-additive wild S_3 twisted AS: z^3 - (u*y)*z^2 - z - y = 0
        def nonlin_as(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
            return [-y, Laurent.const(3, 2, pr), -(u * y), Laurent.const(3, 1, pr)]

        test_galois_family("Nonlinear wild S_3 AS: z^3 - u*y*z^2 - z - y = 0", 3, k, nonlin_as, u_cands)

        # t-broken Abhyankar A_4: z^4 + y*z^3 + t*u*y*z + 1 = 0
        def abh_t_q4(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
            return [Laurent.const(3, 1, pr), (u * y).shift(1), Laurent.zero(3, pr), y, Laurent.const(3, 1, pr)]

        test_galois_family("t-broken A_4/S_4 quartic: z^4 + y*z^3 + t*u*y*z + 1 = 0", 3, k, abh_t_q4, u_cands)

    # 3. p=5, k=1 (d=5): Non-solvable PSL_2(F_5) ~ A_5 cover z^6 + y*z + u*y = 0 and z^6 + y*z^5 + u*y = 0
    p = 5
    k = 1
    d = 5
    prec = 90
    u_cands_5: List[Tuple[str, Laurent]] = []
    for e in range(1, 10):
        for c in (1, 2):
            u_cands_5.append((f"{c}t^{e}", Laurent.monom(p, e, c, prec)))

    def psl2_f5_a(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
        return [u * y, y, Laurent.zero(5, pr), Laurent.zero(5, pr), Laurent.zero(5, pr), Laurent.zero(5, pr), Laurent.const(5, 1, pr)]

    def psl2_f5_b(y: Laurent, u: Laurent, pr: int) -> List[Laurent]:
        return [u * y, Laurent.zero(5, pr), Laurent.zero(5, pr), Laurent.zero(5, pr), Laurent.zero(5, pr), y, Laurent.const(5, 1, pr)]

    test_galois_family("Non-solvable PSL_2(F_5) ~ A_5: z^6 + y*z + u*y = 0", 5, 1, psl2_f5_a, u_cands_5)
    test_galois_family("Non-solvable PSL_2(F_5) ~ A_5: z^6 + y*z^5 + u*y = 0", 5, 1, psl2_f5_b, u_cands_5)


def part_b_twisted_frobenius() -> None:
    print("\n================ PART B: TWISTED FROBENIUS z^p - z = x^d + t x^e ================")
    # Check exact image of F(x) = x^d + t x^e mod (wp(K) + O_K) for x in t^{-M} O_K
    # Is the image an F_p-affine subspace? Or non-affine? Does it miss specific pole classes?
    for p, pairs, M in [
        (2, [(2, 1), (3, 1), (3, 2), (5, 1)], 3),
        (3, [(2, 1), (4, 1), (2, 3)], 2),
    ]:
        for d_exp, e_exp in pairs:
            # Enumerate all x = sum_{j=-M}^{1} c_j t^j
            exps = list(range(-M, 1))
            n_vars = len(exps)
            total = p ** n_vars
            img: Set[Tuple[Tuple[int, int], ...]] = set()
            prec = 3
            for mask in range(total):
                tmp = mask
                coeffs: Dict[int, int] = {}
                for ex in exps:
                    c = tmp % p
                    tmp //= p
                    if c:
                        coeffs[ex] = c
                x = Laurent(p, coeffs, prec + max(d_exp, e_exp) * M + 2)
                val = x.pow_int(d_exp) + x.pow_int(e_exp).shift(1)
                cls = tuple(sorted(as_pole_class(val).items()))
                img.add(cls)
            # Check whether |img| is a power of p AND closed under affine combinations (a + b - c)
            is_pow_p = (len(img) > 0)
            sz = len(img)
            tmp_sz = sz
            while tmp_sz > 1 and tmp_sz % p == 0:
                tmp_sz //= p
            is_pow_p = (tmp_sz == 1)
            # Quick affine test on first 30 elements
            img_list = sorted(img)[:30]
            affine_ok = True
            for i in range(len(img_list)):
                for j in range(i + 1, len(img_list)):
                    # Check 0 + a + b (since 0 is in img for x=0!) -> additive closure!
                    di = dict(img_list[i])
                    dj = dict(img_list[j])
                    keys = set(di) | set(dj)
                    sm = tuple(sorted((k, (di.get(k, 0) + dj.get(k, 0)) % p) for k in keys if (di.get(k, 0) + dj.get(k, 0)) % p != 0))
                    if sm not in img:
                        affine_ok = False
                        break
                if not affine_ok:
                    break
            print(
                f"  p={p}, x^{d_exp} + t*x^{e_exp} on t^({-M})O (|dom|={total}): "
                f"|im mod wp| = {sz} (pow_of_p={is_pow_p}, add_closed_sample={affine_ok})"
            )

    # Also test moving-scale twisted Frobenius kernel:
    # For y in {H, S1..S4}, check if exists x in m_K with x^d + t*x^e + u*y in wp(K)
    # Wait: even sharper — fix x in K with v(x) >= -1 and test if y*x^2 + t*x in wp(K) has nontrivial solutions!
    print("\n--- Twisted Frobenius Quadratic Kernel {x in m : y*x^2 + t*x in wp(K)} ---")
    for p, k in [(2, 2), (2, 3), (3, 1), (3, 2)]:
        d = p ** k
        prec = max(4 * d + 20, 60)
        bms = benchmarks(p, k, prec)
        # x = sum_{j=1}^{L} c_j t^j; note y*x^2 has poles only if 2*v(x) < d => v(x) < d/2.
        # At p=2, y*x^2 + t*x is F_2-LINEAR in x! Wait: for p=2, x^2 is linear!
        # Let's test x^3 + t*x vs y*x^3 + t*x (genuinely nonlinear for p=2)!
        L = min(d, 7) if p == 2 else min(d, 4)
        total = p ** L
        print(f"  p={p}, k={k} (d={d}): scanning x in m/m^{L+1} (|{total}|) for y*x^3 + t*x in wp(K) [p=2] / y*x^2 + t*x [p=3]:")
        exp_x = 3 if p == 2 else 2
        for name, y in bms.items():
            sol_vals: Dict[int, int] = {}
            for mask in range(1, total):
                tmp = mask
                coeffs = {}
                for j in range(1, L + 1):
                    c = tmp % p
                    tmp //= p
                    if c:
                        coeffs[j] = c
                x = Laurent(p, coeffs, prec)
                expr = y * x.pow_int(exp_x) + x.shift(1)
                if is_in_wp(expr):
                    vx = x.val()
                    assert vx is not None
                    sol_vals[vx] = sol_vals.get(vx, 0) + 1
            print(f"    {name:10s}: sol_count_by_v(x) = {dict(sorted(sol_vals.items()))}")


def main() -> None:
    print("Exp 02: Non-Abelian Galois Covers & Twisted Frobenius Equations")
    part_a_nonabelian_covers()
    part_b_twisted_frobenius()


if __name__ == "__main__":
    main()
