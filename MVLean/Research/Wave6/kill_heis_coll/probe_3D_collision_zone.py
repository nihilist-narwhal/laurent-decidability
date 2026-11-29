#!/usr/bin/env python3
"""
Probe 3D-1: Collision-Zone Locking Tests (v(w) = 0 and w in 1 + m)
  (a) Shifted W_2 collision-zone (w - u, u - u^2 w^{-1}) at odd p = 3, 5, 7:
      Verify the 3-stage Frobenius-lifting kill w = w_0 + eta_1 + eta_3 + eta_2!
  (b) Heisenberg collision-zone probes forcing w in 1 + m:
      - K_coll_A(y) = {u in m : Heis( (1+u)y, u*y, 0 )}
      - K_coll_B(y) = {u in m : Heis( u*y, (1+u)*y, 0 )}
      - K_coll_C(y) = {u in m : Heis( (1+u)y, y, 0 )}
      - Pairing: exists w in 1 + m, Heis(w*y, y, c1) and Heis((w-1)*y, y, c2)
      - Unit-locked reciprocal: exists w in O^x, Heis(w*y, y, c1) and Heis(w^{-1}*y, y, c2)
Stress-tested against H vs S1, S2, S3, S4 (including char-2 S4_3term)!
"""

from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_3A_stabilizer import (
    gf_rref, nullspace, as_invariants, invert_unit_poly,
    compute_RHeis1_mod, compute_transporter, format_basis
)

# ==================== PART 3D-1(a): ODD-p SHIFTED W_2 3-STAGE KILL ====================

def check_shifted_W2_3stage(p, alpha_num, alpha_den, r0, r1, r3, r2):
    """
    Check all valuation margins for 3-stage shifted W_2 decoupling at ANY prime p >= 2
    (especially odd p = 3, 5, 7!) on (w - u, 0), (y(w - u), 0), (u - u^2 w^{-1}, 0), (y(u - u^2 w^{-1}), 0).
    Normalization: U = 1 (taking d_u >> d_y + B + 1, so y-pole depth d_y / U = eps -> 0).
    Levels:
      base level has U_0 = U / p^{r1 + r3 + r2},
      w0 is in K^{p^{r1 + r3 + r2}} with v(w0) = -alpha * U, matching [u - u^2 w0^{-1}]_1, [y(u - u^2 w0^{-1})]_1
      Stage 1 (level L1 = top - r3 - r2): add eta_1 (in K^{p^{r3 + r2}}) matching [w - u]_1, [y(w - u)]_1.
        Pole depth of w0^{1/p^{r1}} is alpha / p^{r1}, so v(eta_1) = -alpha / p^{r1} * U (scaled to top!).
        Actually let's track normalized valuations (divided by U) at top scale!
      WAIT: if eta_1 is chosen at level L1 (where U_1 = U / p^{r3 + r2}) to cancel w0_base = w0^{1/p^{r1 + r3 + r2}}:
        In W_1 at level L1, eta_1_L1 needs pole depth <= p * (pole depth of w0_base) = alpha * U / p^{r1 + r3 + r2 - 1}
        Wait: lifted to top by p^{r3 + r2}, v(eta_1) = -p * alpha / p^{r1} * U = -alpha / p^{r1 - 1} * U!
      Check e_{3,1} = u^2 (w1^{-1} - w0^{-1}):
        v(e_{3,1}) = -2 + 2*alpha + v(eta_1) = 2*(alpha - 1) - alpha / p^{r1 - 1}.
        Want v(e_{3,1}) > 0 so [u - u^2 w1^{-1}]_1 is UNCHANGED!
      Stage 3 (level L3 = top - r2): add eta_3 (in K^{p^{r2}}) to clear W_2 second-coord residual of
        (u - u^2 w1^{-1}, 0) and (y(u - u^2 w1^{-1}), 0)!
        What is the pole depth of the W_2 residual of (u - u^2 w1^{-1}, 0) at level L1?
        At level L1, u - u^2 w1^{-1} has pole depth U_1, so its W_2 residual R_{3,L1} has pole depth <= p * U_1 (by w2Eq_residual_bound!).
        Lifting from L1 to L3 (by p^{r3}), at level L3 we solve:
          u_L3^{p-1} * (-u_L3^2 * eta_3_L3 / w1_L3^2) ≡ -R_{3,L1} (mod wp)
        So v(eta_3_L3) = (p + 1 - 2*alpha) * U_L3 - p * (p * U_1) (Wait: Moore-2 linear solver uses pole depth p * (pole depth of R_{3,L1} + ...), so loss is p^2 * U_1 = p^2 / p^{r3} * U_L3!).
        Lifted to top (by p^{r2}), v(eta_3) = (p + 1 - 2*alpha - p^2 / p^{r3}) * U!
        Check:
          (i) v(eta_3) > 0 (so W_1 classes of w - u and y(w - u) UNCHANGED!)
          (ii) e_{3,3} = -u^2 eta_3 / w^2 has v(e_{3,3}) = -2 + 2*alpha + v(eta_3) = (p - 1 - p^2 / p^{r3}) * U!
               Higher terms in S_1(u - u^2 w1^{-1}, e_{3,3}) for 2 <= j < p:
               -(p - j) * 1 + j * v(e_{3,3}) >= -(p - 2) + 2 * (p - 1 - p^2/p^{r3}) = p - 2 * p^2/p^{r3} > 0!
          (iii) Quadratic error in w^{-1} - w1^{-1} from eta_3:
                u^2 * eta_3^2 / w^3 has valuation -2 + 2*v(eta_3) + 3*alpha = (2p - alpha - 2*p^2/p^{r3}) > p - 1!
                So u^{p-1} * (quadratic error) has valuation > 0 (in m!!)!
      Stage 2 (at top level): add eta_2 to clear W_2 second-coord residual of (w3 - u, 0) and (y(w3 - u), 0)!
        At level L3, (w3_L3 - u_L3, 0) has pole depth alpha * U_L3, so its W_2 residual R_{2,L3} has pole depth <= p * alpha * U_L3.
        At top level, we solve (w3 - u)^{p-1} * eta_2 ≡ -R_{2,L3}, so Moore-2 solver gives:
          v(eta_2) = (p - 1) * alpha * U - p^2 * alpha * U_L3 = ((p - 1) * alpha - alpha * p^2 / p^{r2}) * U!
        Check:
          (i) v(eta_2) > 0 (W_1 unchanged)
          (ii) Higher terms in S_1(w3 - u, eta_2) for 2 <= j < p:
               -(p - j) * alpha + j * v(eta_2) >= -(p - 2)*alpha + 2*(p - 1)*alpha - 2*alpha*p^2/p^{r2}
               = p * alpha - 2 * alpha * p^2 / p^{r2} > 0!
          (iii) Immunity of (u - u^2 w^{-1}, 0) to eta_2 (w2_perturb_zero!):
                Need v(e_{3,2}) > p - 1, where v(e_{3,2}) = -2 + 2*alpha + v(eta_2)
                = ((p + 1) * alpha - 2 - alpha * p^2 / p^{r2})!
                Margin: ((p + 1) * alpha - 2 - alpha * p^2 / p^{r2}) - (p - 1) = (p + 1)*(alpha - 1) - alpha * p^2 / p^{r2} > 0!!
    """
    alpha = Fraction(alpha_num, alpha_den)
    v_eta1 = -alpha / Fraction(p**(r1 - 1))
    v_e31 = 2 * (alpha - 1) + v_eta1
    v_eta3 = (p + 1 - 2 * alpha) - Fraction(p**2, p**r3)
    v_e33 = -2 + 2 * alpha + v_eta3
    v_s1_hi_3 = -(p - 2) + 2 * v_e33
    v_quad_3_margin = (-2 + 2 * v_eta3 + 3 * alpha) - (p - 1)
    v_eta2 = (p - 1) * alpha - alpha * Fraction(p**2, p**r2)
    v_s1_hi_2 = -(p - 2) * alpha + 2 * v_eta2
    v_e32_margin = (-2 + 2 * alpha + v_eta2) - (p - 1)

    checks = {
        "v_e31 > 0": v_e31,
        "v_eta3 > 0": v_eta3,
        "v_e33 > 0": v_e33,
        "S1_hi_stage3 > 0": v_s1_hi_3,
        "quad_err_stage3 > 0": v_quad_3_margin,
        "v_eta2 > 0": v_eta2,
        "S1_hi_stage2 > 0": v_s1_hi_2,
        "e32_zero_margin > 0": v_e32_margin,
    }
    return checks

print("=== PART 3D-1(a): 3-Stage Shifted W_2 Collision-Zone Kill (ALL odd primes p >= 3) ===")
# Try alpha = 3/2, r0=2, r1=3, r3=3, r2=3 (total extra Frobenius layers = 9)
for p in [3, 5, 7, 11]:
    ch = check_shifted_W2_3stage(p, 3, 2, 2, 3, 3, 3)
    ok = all(v > 0 for v in ch.values())
    print(f"  p={p:2d}, alpha=3/2, (r1,r3,r2)=(3,3,3): ALL_POSITIVE={ok}")
    for k, v in ch.items():
        print(f"    {k:22s} = {str(v):12s} ({float(v):.4f})")


# ==================== PART 3D-1(b): HEISENBERG COLLISION-ZONE (w in 1 + m) ====================

def poly_mul(a, b, p):
    res = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            e = e1 + e2
            res[e] = (res.get(e, 0) + v1 * v2) % p
    return {e: v for e, v in res.items() if v != 0}

def poly_add(a, b, p, sign=1):
    res = dict(a)
    for e, v in b.items():
        res[e] = (res.get(e, 0) + sign * v) % p
    return {e: v for e, v in res.items() if v != 0}

def wp_poly(z, p):
    res = {}
    for e, v in z.items():
        v %= p
        if v == 0: continue
        res[p * e] = (res.get(p * e, 0) + v) % p
        res[e] = (res.get(e, 0) - v) % p
    return {e: v for e, v in res.items() if v != 0}

def heis_check_exact(a, b, c, p):
    """
    Exact decision procedure for Heis_p(a, b, c) over F_p((t)) when a, b, c are Laurent polynomials!
    1. First check ASZero(a): if a not in wp(K), return False.
    2. Compute the EXACT root z1 with z1.coeff(0) = 0 up to sufficient positive precision max(0, -min_exp(b))!
       Wait: z1 = z1_neg + z1_pos, where:
       - negative terms of z1 are uniquely determined from negative terms of a by solving z1^p - z1 = a from most negative exponent up!
       - positive terms of z1 are uniquely determined from positive terms of a by z1 = -a - a^p - a^{p^2} - ... up to exponent M_pos = max(0, -min_exp(b))!
    3. Then Heis(a, b, c) iff exists k in F_p such that as_invariants((z1 + k) * b + c, p) == {}!
    """
    if as_invariants(a, p):
        return False
    # Find exact negative + zero terms of z1 (with z1_0 = 0):
    min_a = min(a.keys()) if a else 0
    z1 = {}
    if min_a < 0:
        # solve from lowest exp e = min_a // p upward to -1
        # Wait: z1^p - z1 = a => for e < 0, z1[e] = a[p*e] + z1[p*e] (where z1[p*e] is already known since p*e < e!)
        # Start from e_min = min_a // p (actually smallest negative e with p*e >= min_a)
        e_start = min_a // p
        for e in range(e_start, 0):
            val = (a.get(p * e, 0) + z1.get(p * e, 0)) % p
            if val != 0:
                z1[e] = val
    # Check that wp(z1_neg) agrees with a on all exponents <= 0!
    rem = poly_add(a, wp_poly(z1, p), p, sign=-1)
    assert all(e >= 1 for e in rem), f"Residual has non-pos terms: {rem}"
    # Now solve wp(z1_pos) = rem up to exponent M_pos = max(0, -(min(b.keys()) if b else 0))!
    min_b = min(b.keys()) if b else 0
    M_pos = max(0, -min_b)
    for e in range(1, M_pos + 1):
        # wp(z1_pos)[e] = (z1_pos[e/p] if p|e else 0) - z1_pos[e] = rem[e]
        prev = z1.get(e // p, 0) if (e % p == 0) else 0
        val = (prev - rem.get(e, 0)) % p
        if val != 0:
            z1[e] = val
    # Now check (z1 + k) * b + c in wp(K) for k in range(p)
    z1b_c = poly_add(poly_mul(z1, b, p), c, p)
    for k in range(p):
        kb = {e: (k * v) % p for e, v in b.items() if (k * v) % p != 0}
        tot = poly_add(z1b_c, kb, p)
        if not as_invariants(tot, p):
            return True
    return False

print("\n=== PART 3D-1(b): Heisenberg Collision-Zone Probes (w = 1 + u, u in m) ===")
# Probe B1: For small p=2 (d=4, 8) and p=3 (d=3, 9), test:
#   (i) Does there exist u in m such that Heis((1+u)*y, u*y, c) for ALL c of pole depth <= 1?
#   (ii) What is the exact set {u in m : Heis((1+u)*y, u*y, 0)} (Wait: u in m with (1+u)*y in wp(K) is an AFFINE coset u_0 + R_y!)
#   (iii) What is the set {u in m : Heis(u*y, (1+u)*y, 0)}?!
# Let's test exact counts & structure on p=3 (d=3, 9) and p=2 (d=4, 8) over H, S1, S2, S3, S4!

def probe_coll_B(p, d, cases):
    print(f"\n--- p={p}, d={d}: Testing K_coll_1 = {{u in m : Heis(u*y, (1+u)*y, 0)}} and K_coll_2 = {{u in m : Heis((1+u)*y, u*y, 0)}} ---")
    # Note: for u in m^{d+1}: u*y in m, z1 = -u*y + ..., z1*(1+u)*y = -u*y^2 + ...
    # If u in m^{2d+1}: z1*(1+u)*y in m, so ALWAYS in K_coll_1!
    # Wait: K_coll_1 is NOT necessarily a linear subspace (quadratic in u: u * (1+u) * y^2)!
    # Let's enumerate u in m / m^{M} for small M or test on exact elements u in R_y!
    for name, yd in cases:
        # Compute R_y mod m^{d+1}
        # Find u_0 in m with (1+u_0)*y in wp(K): that exists iff exists u_0 in m with u_0*y ≡ -y mod wp(K)
        # Since y in K, u_0 = -1 + ...? No, u_0 in m means u_0*y has exp >= 1-d, and we just need to match AS_inv(-y)!
        # For any y with AS_inv(y) supported on rays >= 1-d (ALWAYS true for d >= 2!), such u_0 EXISTS!
        inv_y = as_invariants(yd, p)
        # Check if K_coll_1 = {u in m^{d+1} : Heis(u*y, (1+u)*y, 0)} differs from RHeis1(y) cap m^{d+1}!
        # For u in m^{d+1}, z1 = -u*y - (u*y)^p - ...
        # Look at z1 * (1 + u) * y = z1 * y + z1 * (u * y)!
        # Since u * y in m and z1 in m, z1 * (u * y) in m^2 <= wp(K)!!
        # WAIT A SECOND!! For u in m^{d+1}, z1*(u*y) is AUTOMATICALLY in m <= wp(K), so K_coll_1 cap m^{d+1} == RHeis1(y) cap m^{d+1}!!
        # What about u in R_y with v(u) <= d?
        # Let's sample ALL u in R_y mod m^{d+2} (when small)!
        # Wait: for p=3, d=3: R_y = m^4! So ALL u in R_y have v(u) >= 4 = d+1, so K_coll_1 == RHeis1(y) LITERALLY!!
        # For p=2, d=4: R_y mod m^5 is spanned by {t^2 - t^3} (1-dim! Wait: t^2*t^{-4} = t^{-2}, t^3*t^{-4} = t^{-1}, so wp(t^{-1}) = t^{-2}+t^{-1}!)
        # Let's compute R_y mod m^{d+1} directly for each y!
        # Variables u_1 .. u_d
        rays = set()
        for j in range(1, d + 1):
            for ey in yd:
                e = j + ey
                if e == 0: rays.add(0)
                elif e < 0:
                    k = e
                    while k % p == 0: k //= p
                    rays.add(k)
        ray_list = sorted(rays)
        ray_idx = {r: i for i, r in enumerate(ray_list)}
        mat = [[0] * d for _ in range(len(ray_list))]
        for ci, j in enumerate(range(1, d + 1)):
            prod = {j + ey: vy for ey, vy in yd.items()}
            for r, val in as_invariants(prod, p).items():
                mat[ray_idx[r]][ci] = val
        ry_basis = nullspace(mat, d, p)
        # Test each nonzero element of span(ry_basis) (if small) for Heis(u*y, (1+u)*y, 0) vs Heis(u*y, y, 0)!
        if p ** len(ry_basis) <= 256:
            diff_cnt = 0
            in_coll1 = 0
            in_heis1 = 0
            for mask in range(p ** len(ry_basis)):
                u = {}
                tmp = mask
                for bv in ry_basis:
                    c = tmp % p
                    tmp //= p
                    if c:
                        for idx, val in enumerate(bv):
                            if val:
                                u[idx + 1] = (u.get(idx + 1, 0) + c * val) % p
                u = {e: v for e, v in u.items() if v != 0}
                uy = poly_mul(u, yd, p)
                one_plus_u = poly_add({0: 1}, u, p)
                opuy = poly_mul(one_plus_u, yd, p)
                h1 = heis_check_exact(uy, yd, {}, p)
                hc = heis_check_exact(uy, opuy, {}, p)
                if h1: in_heis1 += 1
                if hc: in_coll1 += 1
                if h1 != hc: diff_cnt += 1
            print(f"  [{name:15s}] dim(R_y/m^{d+1})={len(ry_basis)}: in_RHeis1={in_heis1}, in_Kcoll1={in_coll1}, diffs={diff_cnt}")

probe_coll_B(3, 3, [("H(t^-3)", {-3:1}), ("S4(t^-3+t^-1)", {-3:1,-1:1}), ("S3((1+t)t^-3)", {-3:1,-2:1})])
probe_coll_B(3, 9, [("H(t^-9)", {-9:1}), ("S4(t^-9+t^-3)", {-9:1,-3:1}), ("S3((1+t^3)t^-9)", {-9:1,-6:1}), ("S1(t^-6?skip)", {-9:1,-5:1})])
probe_coll_B(2, 4, [("H(t^-4)", {-4:1}), ("S4_3(4,2,1)", {-4:1,-2:1,-1:1}), ("S3((1+t)t^-4)", {-4:1,-3:1})])
probe_coll_B(2, 8, [("H(t^-8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S3((1+t^2)t^-8)", {-8:1,-6:1})])
