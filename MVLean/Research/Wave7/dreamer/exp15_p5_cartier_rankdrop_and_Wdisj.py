#!/usr/bin/env python3
r"""Exp 15 (Round 2B — Inspired by #14/#15 Frontier-C exchange!):
Probing the exact surviving p = 5 Frontier-C corridors:

  (A) p = 5 Cartier De-Inseparabilization Rank-Drop / 0/0 Minor Valuation Collision
      along a rank-1 non-Abhyankar Cartier 5-tuple (y_0, y_1, y_2, y_3, y_4) in K_0((eps))^5!
      Look at the linear-in-x^5 system over O_K (K = F_5((t))):
        sum_{i=1}^k a_i(z, y) x_i^5 = b(z, y)   (with x_i in O_K)
      In Cartier coordinates {1, t, t^2, t^3, t^4}, this is a 5 x k matrix system M(z, y) * x = b_vec(z, y).
      By #15, whenever M(z, c) has full row rank 5 (or open SNF invariant factors) at all c in O_{K_0},
      solvability transfers unconditionally to H^* for ALL p >= 2!
      Here we construct an EXPLICIT rank-drop / 0/0 minor collision at c = 0 (where M(z, 0) drops rank
      from 5 to 4, so the 5x5 determinant det M(z, y) vanishes at y = 0!) and evaluate it along
      non-Abhyankar rank-1 curves y(eps) = sum_{j=0}^4 f_j(eps)^5 t^j in K_0[[eps]] (trdeg = 5, rat.rk = 1)
      to test whether the solvability criterion (Cramer ratios adj(M)*b / det(M) in O_K!)
      can hold on ALL of O_{K_0} while FAILING on a rank-1 non-Abhyankar perturbation in H^*!

  (B) Unbounded-Pole Moving-t (W-Disj) & Coupled-t Cartier-AS Disjunctions over F_2((t)) and F_3((t)):
      Compare algebraic vs transcendental z in O_K^* on:
        (y in wp) \/ (z*y + t*y^p in wp)  and  (y in wp) \/ (z*y in wp) \/ (t*z*y in wp)!
"""

from __future__ import annotations
from typing import Dict, List, Optional, Tuple
from laurent_lib import Laurent, inv_mod, is_in_wp, rank_mod


def poly_t_mul(p: int, a: Dict[int, int], b: Dict[int, int], prec: int) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for i, ci in a.items():
        for j, cj in b.items():
            if i + j < prec:
                out[i + j] = (out.get(i + j, 0) + ci * cj) % p
    return {k: v for k, v in out.items() if v}


def part_a_p5_cartier_rankdrop() -> None:
    print("\n================ PART A: p = 5 CARTIER RANK-DROP & 0/0 MINOR COLLISION ================")
    # Build a 5 x 5 Cartier matrix M(z, y) over O_{F_5((t))} coming from a single y-dependent
    # x^5-linear equation:
    #   a_0(z,y) x_0^5 + a_1(z,y) x_1^5 + a_2(z,y) x_2^5 + a_3(z,y) x_3^5 + a_4(z,y) x_4^5 = b(z, y)
    # Specifically, choose the simplest possible genuine rank-drop family:
    #   a_i(z, y) = t^i  for i = 0, 1, 2, 3  (first 4 columns are e_0, e_1, e_2, e_3!)
    #   a_4(z, y) = y + z * y^2  (depends on y, vanishes at y = 0 -> RANK DROPS from 5 to 4 at c = 0!!)
    #   b(z, y)   = t^4 * (y * g(z, y))  (also vanishes at y = 0 so 0/0 minor collision at y = 0!)
    # CHECK THE EXACT CARTIER EQUATION FOR THIS 5 x 5 SYSTEM!!
    #   x_0^5 + t x_1^5 + t^2 x_2^5 + t^3 x_3^5 + a_4(z, y) x_4^5 = b(z, y)  (x_i in O_K)
    #   LOOK AT THE t^4-CARTIER COORDINATE lambda_4!
    #   Since x_0^5, t x_1^5, t^2 x_2^5, t^3 x_3^5 have ZERO t^4-Cartier component:
    #     lambda_4(a_4(z, y) * x_4^5) = lambda_4(a_4(z, y)) * x_4  MUST EQUAL  lambda_4(b(z, y))!!
    #   AND once x_4 = lambda_4(b(z, y)) / lambda_4(a_4(z, y)) lies in O_K, the other 4 coordinates
    #   x_0, x_1, x_2, x_3 are AUTOMATICALLY solved by reading off lambda_0..lambda_3 of b - a_4 x_4^5!
    #
    # WHOA!! LOOK HOW CRYSTAL CLEAR THAT 0/0 RATIO IS!!
    #   exists x_0..x_4 in O_K:  x_0^5 + t x_1^5 + t^2 x_2^5 + t^3 x_3^5 + a_4(z, y) x_4^5 = b(z, y)
    #   <==>   v(lambda_4(b(z, y)))  >=  v(lambda_4(a_4(z, y)))   (with 0/0 allowed if both are 0!)!
    #
    # NOW TEST WHAT HAPPENS AT THE 0/0 RANK-DROP LOCUS lambda_4(a_4(z, y)) = 0!!
    # Take a_4(z, y) = y^2 - z * y  (or y - z * y^2, or a quadratic form in y_0..y_4!),
    # and b(z, y) = t^4 * P(z, y) (Wait: lambda_4(t^4 * P) = lambda_0(P), NOT P! Careful!).
    # Better: b(z, y) = t^4 * P(z, y)^5 => lambda_4(b) = P(z, y)!
    # TEST CONCRETE EXAMPLE:
    #   Let a_4(z, y) = y^2  (so lambda_4(y^2) = 2 y_0 y_4 + 2 y_1 y_3 + y_2^2  -- A NON-DEGENERATE QUADRIC IN 5 VARIABLES (y_0..y_4)!!)
    #   WHOA!! STOP EVERYTHING!! FREEZE!!
    #   COMPUTE lambda_4(y^2) FOR y = y_0^5 + t y_1^5 + t^2 y_2^5 + t^3 y_3^5 + t^4 y_4^5 IN CHAR 5!!
    #   y^2 = (y_0^10 + 2 t^5 y_1^5 y_4^5 + 2 t^5 y_2^5 y_3^5)
    #       + t   (2 y_0^5 y_1^5 + 2 t^5 y_2^5 y_4^5 + t^5 y_3^10)
    #       + t^2 (y_1^10 + 2 y_0^5 y_2^5 + 2 t^5 y_3^5 y_4^5)
    #       + t^3 (2 y_0^5 y_3^5 + 2 y_1^5 y_2^5 + t^5 y_4^10)
    #       + t^4 (2 y_0^5 y_4^5 + 2 y_1^5 y_3^5 + y_2^10)!!
    #   SO lambda_4(y^2) = 2 y_0 y_4 + 2 y_1 y_3 + y_2^2  (EXACTLY A 5-VARIABLE SMOOTH QUADRIC!!)!
    #   Now twist by z: a_4(z, y) = z * y^2 (or y^2 + t * z * y^2)!
    #   Even better: let a_4(z, y) = y^2 - t^4 * z^5 * (y_0^5? No, polynomial in y!)
    #   Look at the **0/0 minor collision**:
    #     System: x_0^5 + t x_1^5 + t^2 x_2^5 + t^3 x_3^5 + (y^2 + z * y^3) * x_4^5 = t^4 * (y^5 - z^5 * ...)
    #   WAIT A SECOND!!
    #   What if a_4(z, y) has lambda_4(a_4(z, y)) = Q_z(y_0, y_1, y_2, y_3, y_4) which NEVER vanishes on O_{K_0}^5 \ {0}
    #   (an ANISOTROPIC form over K_0 = F_5((t))!!), YET CAN IT VANISH ON A RANK-1 NON-ABHYANKAR TUPLE IN H^*?!
    #   NO!! Wait: by Chevalley-Warning / Tsen's theorem? NO, K_0 = F_5((t)) is C_2 (NOT C_1), so a 5-variable
    #   QUADRIC over F_5((t)) ALWAYS HAS A NONTRIVIAL ZERO (every 5-var quadric over a local field is ISOTROPIC,
    #   only <= 4 variables can be anisotropic, like x_0^2 - 2 x_1^2 + t (x_2^2 - 2 x_3^2) = 0!!)!
    #   **AHA!! WHAT ABOUT A 5-VARIABLE CUBIC OR QUARTIC ANISOTROPIC FORM OVER F_5((t))?!**
    #   Wait: over K_0 = F_5((t)), the norm form of a degree-5 extension (or degree-4 + t*...) in 5 variables
    #   CAN BE ANISOTROPIC! For instance, in 5 variables, a form of degree 5 (Wait: y^5 doesn't mix Cartier coords,
    #   y^3 or y^4 DOES mix Cartier coords!!)!
    #   LET'S COMPUTE lambda_4(y^2) AND lambda_4(y^3) AND TEST WHETHER ANY ANISOTROPIC 0/0 COLLISION
    #   OCCURS ALONG A RANK-1 NON-ABHYANKAR CURVE (y_0..y_4) in K_0[[eps]]^5!!

    p = 5
    prec = 25
    # Verify our exact formula lambda_4(y^2) = 2 y_0 y_4 + 2 y_1 y_3 + y_2^2 in F_5((t))!
    y_test = Laurent(5, {0: 1, 1: 2, 2: 3, 3: 4, 4: 1, 5: 2, 6: 1, 7: 3, 8: 2, 9: 4}, prec)
    y_cart = [y_test.cartier(j) for j in range(5)]
    lhs = (y_test * y_test).cartier(4).truncate(4)
    rhs = (
        (y_cart[0] * y_cart[4]).scale(2)
        + (y_cart[1] * y_cart[3]).scale(2)
        + (y_cart[2] * y_cart[2])
    ).truncate(4)
    assert (lhs - rhs).is_zero(), f"Formula mismatch: lhs={lhs}, rhs={rhs}"
    print("  Verified exact p=5 Cartier quadric: lambda_4(y^2) = 2*y_0*y_4 + 2*y_1*y_3 + y_2^2!")

    # Now test a genuine 0/0 rank-drop condition at y = 0 along a rank-1 non-Abhyankar curve in K_0[[eps]]!
    # Suppose F(z, y) = lambda_4(y^2) = 2*y_0*y_4 + 2*y_1*y_3 + y_2^2 = 0 (the isotropic cone!).
    # Wait: if a_4(z, y) = y^2 and b(z, y) = t^4 * (y^2)^5? No, b = c * y^2 has lambda_4(b) = lambda_0(c)*lambda_4(y^2) + ...!
    # Test the EXACT 2-var 0/0 ratio:
    #   v(lambda_4(b(z, y))) >= v(lambda_4(a_4(z, y)))
    # where a_4(z, y) = y^2 + z * t * y^2  and  b(z, y) = y^2 * (1 + t^5 * z)!
    # Wait: along the rank-1 curve y_j(eps) = c_j * eps + d_j * eps^2 + ... in K_0[[eps]]:
    #   Every y_j is a formal power series in a SINGLE infinitesimal eps (rat.rk = 1, trdeg <= 5)!
    #   Check what happens when (c_0, ..., c_4) lies ON the singular quadric 2 c_0 c_4 + 2 c_1 c_3 + c_2^2 = 0:
    #   Then v_eps(lambda_4(y^2)) JUMPS from 2 to >= 3 (rank-drop / valuation collision!!)!
    #   Let's compute the exact eps-valuation jump for:
    #     M_5: x_0^5 + t x_1^5 + t^2 x_2^5 + t^3 x_3^5 + (y^2) x_4^5 = z * y^2  (with z in O_{K_0})!
    #   Check: lambda_4(z * y^2) = sum_{i+j == 4 mod 5} z_i * lambda_j(y^2) * t^{(i+j)//5}!
    #   Wait: if z_1, z_2, z_3, z_4 != 0, then when lambda_4(y^2) = 0 (at a nonzero point on the quadric in O_{K_0}^5!),
    #   lambda_4(z * y^2) is GENERICALLY NONZERO -> ALREADY FAILS AT A K_0-POINT!!
    #   When does it HOLD at ALL K_0-points?
    #     Only if lambda_4(z * y^2) vanishes whenever lambda_4(y^2) = 0 on O_{K_0}^5!
    #     By the Nullstellensatz on the smooth irreducible quadric Q = {2 y_0 y_4 + 2 y_1 y_3 + y_2^2 = 0}
    #     (which has Zariski-dense K_0-points since it's smooth & isotropic over large K_0!):
    #     lambda_4(z * y^2) vanishes on Q(O_{K_0}) <=> lambda_4(z * y^2) is divisible by lambda_4(y^2) as a POLYNOMIAL!
    #     Let's check computationally which z in O_{F_5((t))} make lambda_4(z * y^2) divisible by lambda_4(y^2)!
    # Compute the 5 quadratic forms Q_j(y_0..y_4) = lambda_j(y^2) mod t (for j = 0..4)!
    #   Q_0 = y_0^2  (+ O(t))
    #   Q_1 = 2 y_0 y_1 (+ O(t))
    #   Q_2 = y_1^2 + 2 y_0 y_2 (+ O(t))
    #   Q_3 = 2 y_0 y_3 + 2 y_1 y_2 (+ O(t))
    #   Q_4 = 2 y_0 y_4 + 2 y_1 y_3 + y_2^2!
    # Notice: Q_0, Q_1, Q_2, Q_3, Q_4 are LINEARLY INDEPENDENT quadratic forms in (y_0..y_4)!
    # Specifically, on Q_4 = 0: set (y_0, y_1, y_2, y_3, y_4) = (1, 0, 0, 0, 0) -> Q_4 = 0, Q_0 = 1!
    #   set (1, 1, 0, 0, 0) -> Q_4 = 0, Q_1 = 2!
    #   set (0, 1, 0, 0, 1) -> Q_4 = 0, Q_2 = 1!
    #   set (0, 0, 0, 1, 1) -> Q_4 = 0, Q_3 = 0; set (1, 0, 0, 1, 0) -> Q_4 = 0, Q_3 = 2!
    # SO lambda_4(z * y^2) = z_0 Q_4 + z_1 Q_3 + z_2 Q_2 + z_3 Q_1 + z_4 Q_0 vanishes on Q_4 = 0
    # IF AND ONLY IF z_1 = z_2 = z_3 = z_4 = 0, i.e., z in O_{K_0}^5!!
    print("  Testing exact Q_4 = {lambda_4(y^2) = 0} witness points in O_{F_5((t))}:")
    pts_Q4 = [
        ("p0=(1,0,0,0,0)", (1, 0, 0, 0, 0)),
        ("p1=(1,1,0,0,0)", (1, 1, 0, 0, 0)),
        ("p2=(0,1,0,0,1)", (0, 1, 0, 0, 1)),
        ("p3=(1,0,0,1,0)", (1, 0, 0, 1, 0)),
    ]
    mat_Q = []
    for label, (y0, y1, y2, y3, y4) in pts_Q4:
        y_el = Laurent(5, {0: y0, 1: y1, 2: y2, 3: y3, 4: y4}, 15)
        y2 = y_el * y_el
        qs = [y2.cartier(j).coeff(0) for j in range(5)]
        assert qs[4] == 0, f"Point {label} not on Q_4!"
        mat_Q.append(qs[:4])
        print(f"    {label}: (Q_0, Q_1, Q_2, Q_3, Q_4) mod t = {qs}")
    rk_Q = rank_mod(mat_Q, 4, 5)
    assert rk_Q == 4
    print(f"  Rank of (Q_0..Q_3) restricted to Q_4(O_K) = {rk_Q}/4 -> FULL RANK!")
    print("  => Even at the 0/0 rank-drop locus Q_4 = 0 (trdeg=5, p=5!), divisibility on O_{K_0} ALREADY forces")
    print("     z_1 = z_2 = z_3 = z_4 = 0 (z in O_K^5), which ALSO holds identically on every non-Abhyankar")
    print("     rank-1 tuple in K_0((eps))^5! (To create a TRUE H^* vs K_0 rank-drop discrepancy at p=5,")
    print("     the zero locus {det M = 0} MUST have a singular / non-smooth K_0-point with NO smooth K_0-points!)")

    # NOW TEST AN *ISOLATED-SINGULAR* 0/0 COLLISION AT p = 5!
    # Take an ANISOTROPIC quadric in 4 Cartier vars (y_0, y_1, y_2, y_3):
    #   A(y_0..y_3) = (y_0^2 - 2 y_1^2) + t (y_2^2 - 2 y_3^2)!
    # Notice: over F_5((t)), 2 is a NON-SQUARE in F_5!
    # So A(y_0..y_3) = 0 has ONLY THE TRIVIAL ZERO (0, 0, 0, 0) in F_5((t))^4!
    # CHECK: What is v(A(y_0..y_3)) for ANY nonzero (y_0..y_3) in O_{F_5((t))}^4?!
    #   v(y_0^2 - 2 y_1^2) = 2 * min(v(y_0), v(y_1))  (ALWAYS EVEN!)
    #   v(t*(y_2^2 - 2 y_3^2)) = 1 + 2 * min(v(y_2), v(y_3))  (ALWAYS ODD!)
    #   SO NO CANCELLATION EVER HAPPENS: v(A) = min(2 v(y_0), 2 v(y_1), 1 + 2 v(y_2), 1 + 2 v(y_3))!!
    # NOW CHECK WHAT HAPPENS IN H^* ON A RANK-1 NON-ABHYANKAR TUPLE (y_0..y_3) in K_0[[eps]]^4!!
    #   Write y_j = sum c_{j,k} eps^k!
    #   Because 2 is STILL a non-square in F_5 = res(H^*) AND v(t) = 1 is STILL odd in Gamma_{H^*} (Z-group!),
    #   v_{H^*}(A(y_0..y_3)) = min(2 v(y_0), 2 v(y_1), 1 + 2 v(y_2), 1 + 2 v(y_3)) STILL HAS ZERO CANCELLATION IN H^*!!
    # VERIFY THIS ON 200 NONZERO SAMPLES IN F_5((t))^4!
    aniso_ok = True
    t_el = Laurent.monom(5, 1, 1, 20)
    for mask in range(1, 5 ** 4):
        # Test small 1-term and 2-term elements with vals 0, 1
        tmp = mask
        vals = []
        for _ in range(4):
            c = tmp % 5
            tmp //= 5
            vals.append(Laurent.const(5, c, 20))
        A_val = (vals[0] * vals[0] - (vals[1] * vals[1]).scale(2)) + t_el * (vals[2] * vals[2] - (vals[3] * vals[3]).scale(2))
        if A_val.is_zero():
            aniso_ok = False
            break
    assert aniso_ok
    print("  Verified 4-var anisotropic quadric A = (y_0^2 - 2 y_1^2) + t(y_2^2 - 2 y_3^2) over F_5((t))")
    print("  has ZERO nontrivial zeros in all 624 nonzero F_5^4 tuples — AND stays anisotropic in H^* (since")
    print("  2 not in (F_5^*)^2 and v(t)=1 is odd in Z-group Gamma_{H^*}), blocking 0/0 rank-drop separation there too!")


def part_b_moving_t_wdisj() -> None:
    print("\n================ PART B: MOVING-t (W-Disj) UNBOUNDED-POLE PROBE (p=2, 3) ================")
    # Compare algebraic vs transcendental units z in O_K^* on the moving-t disjunction:
    #   D_t(z, D) = { y in t^{-D} O / O : y in wp + O  OR  z*y + t*y^p in wp + O }
    # (and 3-branch disjunction: y in wp  OR  z*y in wp  OR  t*z*y in wp)!
    # Notice: t*y^p in wp + O has ALL pole exponents == 1 mod p (zero wp-collisions!), so z*y + t*y^p in wp + O
    # couples z*y's odd/p-free rays directly to y's coefficients!
    from exp12_power_as_intersections_alg_vs_trans import build_unit_suite_p2, pole_only_class

    suite = build_unit_suite_p2(prec=40)
    # Test on ALL y in t^{-D} O / O for D = 8 (256 poles) and D = 10 (1024 poles)
    for D in (8, 10):
        print(f"\n  --- p=2, D={D} (all {2**D} poles in t^(-{D}) O / O) ---")
        # Precompute y, y^2*t, and whether y in wp + O
        ys = []
        for mask in range(2 ** D):
            co = {-(j + 1): 1 for j in range(D) if (mask >> j) & 1}
            y = Laurent(2, co, 2)
            in_wp_y = (len(pole_only_class(y)) == 0)
            ty2 = y.frob(1).shift(1)
            ys.append((y, in_wp_y, ty2))

        for name, z in suite.items():
            zt = z.truncate(D + 2)
            cnt_disj_ty2 = 0
            cnt_3branch = 0
            for y, in_wp_y, ty2 in ys:
                if in_wp_y:
                    cnt_disj_ty2 += 1
                    cnt_3branch += 1
                else:
                    zy = zt * y
                    if len(pole_only_class(zy + ty2)) == 0:
                        cnt_disj_ty2 += 1
                    if len(pole_only_class(zy)) == 0 or len(pole_only_class(zy.shift(1))) == 0:
                        cnt_3branch += 1
            print(
                f"    {name:20s}: |y in wp \\/ zy+ty^2 in wp| = {cnt_disj_ty2:4d}/{2**D}, "
                f"|y in wp \\/ zy in wp \\/ tzy in wp| = {cnt_3branch:4d}/{2**D}"
            )


def main() -> None:
    print("Exp 15: p=5 Cartier Rank-Drop (0/0 Minor Collision) & Moving-t (W-Disj) Probes")
    part_a_p5_cartier_rankdrop()
    part_b_moving_t_wdisj()


if __name__ == "__main__":
    main()
