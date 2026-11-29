#!/usr/bin/env python3
"""
Probe 3D Deep Investigation:
1. Investigate the p=2, d=16 multi-degree fiber separation H(16) vs S4_3(16)
   and check d=8, 16, 32 (p=2) and d=9, 27 (p=3) against H, S1, S2, S3, S4, S4_variants!
2. Investigate c = t*y moving-depth wall:
   - Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y) (BOTH trapped in [-(d+1), d+1]!)
   - Heis(w*y, w^{-1}*y, t*y)
   - W2Zero(u*y, t*y) at p=2 (d=16) and p=3 (d=9)
3. Investigate Heis((1+u)*y, u*y, c) (w = 1 + u in 1 + m) surjectivity via r in m^{d+1}!
"""

import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_3A_stabilizer import gf_rref, nullspace, as_invariants, invert_unit_poly
from probe_3D_collision_zone import poly_mul, poly_add, wp_poly, heis_check_exact
from probe_3D_moving_depth import compute_Ry_basis, wittS1_poly, w2_zero_exact

print("=== 1. DEEP CHECK: MULTI-DEGREE FIBER {u in R_y : u^2 * y in wp(K)} -> [u^3 * y]_1 ===")
# Wait: at p = 2, u in R_y AND u^2 in R_y:
# Remember from LockedScaleAS.lean for y = z^2 (v(z) = -m, v(y) = -2m):
#   u = u_0^2 + r in R_{z^2}  <=>  v(r) >= m + 1 AND r*z^2 ≡ -NF_<(u_0*z) (mod m)
#   Look at u^2 * z^2 = (u_0^4 + r^2) * z^2 = (u_0^2 * z)^2 + r^2 * z^2 ≡ u_0^2 * z + r^2 * z^2 (mod wp(K))!
#   Since v(r) >= m + 1, v(r^2 * z^2) >= 2m + 2 - 2m = 2 > 0 (IN m <= wp(K)!!)!
#   WAIT A SECOND!! SO FOR y = z^2 IN CHAR 2:
#     u^2 * z^2 in wp(K)  <=>  u_0^2 * z in wp(K)!!
#   NOW COMPUTE u^3 * z^2 = (u_0^2 + r)^3 * z^2 = (u_0^6 + u_0^4 r + u_0^2 r^2 + r^3) * z^2!
#   Since v(u_0) >= 1 and v(r) >= m + 1:
#     - v(u_0^2 * r^2 * z^2) >= 2 + 2m + 2 - 2m = 4 > 0 (IN m!)
#     - v(r^3 * z^2) >= 3m + 3 - 2m = m + 3 > 0 (IN m!)
#     - u_0^6 * z^2 = (u_0^3 * z)^2 ≡ u_0^3 * z (mod wp(K))!
#     - u_0^4 * r * z^2: since r*z^2 ≡ -NF_<(u_0*z) (mod m), wait: v(u_0^4 * m) >= 4 > 0!
#       SO u_0^4 * (r * z^2) ≡ u_0^4 * (-NF_<(u_0 * z)) (mod m)!!
#   HOLD EVERYTHING!! STOP!!
#   Let's compute EXACTLY what happened at p = 2, d = 16 for H(16) vs S4_3(16)!!

def inspect_p2_fiber(d, cands):
    m = d // 2
    print(f"\n--- p=2, d={d} (m={m}): Exact fiber {{u in R_y : u^2*y in wp(K)}} -> [u^3*y]_1 ---")
    for name, yd in cands:
        dd = -min(yd.keys())
        ry_b = compute_Ry_basis(yd, dd, 2)
        fiber_vals = {}
        for mask in range(2 ** len(ry_b)):
            u = {}
            for bi, bv in enumerate(ry_b):
                if (mask >> bi) & 1:
                    for idx, val in enumerate(bv):
                        if val: u[idx + 1] = (u.get(idx + 1, 0) + val) % 2
            u = {e: v for e, v in u.items() if v != 0}
            u2 = poly_mul(u, u, 2)
            i2 = as_invariants(poly_mul(u2, yd, 2), 2)
            if not i2:
                u3 = poly_mul(u2, u, 2)
                i3 = tuple(sorted(as_invariants(poly_mul(u3, yd, 2), 2).items()))
                if i3 not in fiber_vals:
                    fiber_vals[i3] = u
        print(f"  [{name:16s}] fiber_u3 values ({len(fiber_vals)}): {list(fiber_vals.keys())}")
        for k_inv, u_wit in fiber_vals.items():
            if k_inv:
                print(f"      val={k_inv} witnessed by u={sorted(u_wit.items())}")

inspect_p2_fiber(16, [
    ("H(16)", {-16:1}),
    ("S4_3(16,8,4)", {-16:1,-8:1,-4:1}),
    ("S4_841(16,8,2)", {-16:1,-8:1,-2:1}),
    ("S4_821(16,4,2)", {-16:1,-4:1,-2:1}),
    ("S2_d3(16,12,8,4)", {-16:1,-12:1,-6:1,-4:1}), # (t^{-1} + wp(t^{-3}) + wp(t^{-2}))^... wait: t^{-1}+wp(t^{-4})=t^{-8}+t^{-4}+t^{-1} -> squared = t^{-16}+t^{-8}+t^{-2} (that's S4_841!)
    ("S3(1+t^4)", {-16:1,-12:1}),
    ("S3(1+t^2)", {-16:1,-14:1}),
    ("S1(24=3*8)", {-24:1}),
])

# Also test p = 2, d = 32 using the EXACT u = u_0^2 + r parametrization (much faster: u_0 has exps 1..m-1 = 1..15, Wait: only exps up to m/2 matter for u^2*y! Even faster: directly solve u_0^2 * z in wp(K)!)
def inspect_p2_fiber_fast(d, cands):
    """Exact fast computation for y = z^2 (p=2, d=2m) of {[u^3 y] : u in R_y, u^2 in R_y}
    using u = u_0^2 + r with u_0 in m / m^m and r*z^2 = -NF_<(u_0*z) + q (q in m)!
    WAIT: check if q in m affects u^3 * y!
    u^3 * y = (u_0^3 * z) + u_0^4 * (r * z^2) (mod wp(K))!
    Wait: r*z^2 = -NF_<(u_0*z) + q, so u_0^4 * q has valuation >= 4 + 1 = 5 > 0 -> IN m!
    SO q HAS ZERO EFFECT ON [u^3 * y]_1!!
    AND u_0 mod m^{floor((m-1)/2)+1} determines u_0^2 * z mod m, wait:
    u_0 in m: u_0^2 * z has terms at 2*i - m, so we need u_0 up to i = m//2 for u_0^2 * z mod m,
    AND for u_0^3 * z we need 3*i - m <= 0 => i <= m//3,
    AND for u_0^4 * NF_<(u_0 * z): v(u_0^4) >= 4, NF_<(u_0*z) has order >= 1 - m, so we need u_0 up to m - 1?!
    Wait: in u_0^4 * (r * z^2), changing u_0 by t^j (j >= m//2 + 1) changes NF_<(u_0*z) ONLY at >= -(m - j) >= 1 - m//2,
    and multiplying by u_0^4 (val >= 4) gives >= 5 - m//2, STILL NEGATIVE if m >= 12!
    Better: just check u_0 in R_z_sq = {u_0 in m / m^m : u_0^2 * z in wp(K)}!
    Note: u_0^2 * z in wp(K) only constrains u_0 on 1..m//2! The upper digits m//2+1 .. m-1 are COMPLETELY FREE!
    Let's check if ANY upper digit j in m//2+1 .. m-1 affects u_0^4 * NF_<(u_0 * z)!"""
    m = d // 2
    print(f"\n--- p=2, d={d} (m={m}): Checking u_0^3*z + u_0^4 * NF_<(u_0*z) on {{u_0 : u_0^2*z in wp(K)}} ---")
    for name, yd in cands:
        # y = z^2
        zd = {e // 2: v for e, v in yd.items()}
        # First find basis of V = {u_0 in span(t^1..t^{m//2}) : u_0^2 * z in wp(K)}!
        # Wait: (u_0^2) is LINEAR in u_0 over F_2!
        # Wait: in char 2, (a + b)^2 = a^2 + b^2, SO {u_0 : u_0^2 * z in wp(K)} IS AN F_2-VECTOR SPACE!!
        kmax = m // 2
        rays = set()
        for j in range(1, kmax + 1):
            for ez in zd:
                e = 2 * j + ez
                if e == 0: rays.add(0)
                elif e < 0:
                    k = e
                    while k % 2 == 0: k //= 2
                    rays.add(k)
        ray_list = sorted(rays)
        ray_idx = {r: i for i, r in enumerate(ray_list)}
        mat = [[0] * kmax for _ in range(len(ray_list))]
        for ci, j in enumerate(range(1, kmax + 1)):
            prod = {2 * j + ez: vz for ez, vz in zd.items()}
            for r, val in as_invariants(prod, 2).items():
                mat[ray_idx[r]][ci] = val
        v_basis = nullspace(mat, kmax, 2)
        # Note: FREE upper digits j in range(kmax + 1, m) also satisfy (t^j)^2 * z in m <= wp(K),
        # and they shift NF_<(u_0 * z) by NF_<(t^j * z)!
        # WAIT A SECOND!! Look at what happens when we add a free upper digit c_j * t^j (j > m//2) to u_0:
        #   - u_0^3 * z shifts by 0 (since j > m//2 => 3j > 3m/2 > m, Wait: u_0^2 * t^j * z has val >= 2*min_u0 + j - m!)
        #   - u_0^4 * NF_<(u_0 * z) shifts by u_0^4 * NF_<(t^j * z) (LINEAR in c_j!!)!
        # Let's print v_basis and test ALL u_0 in span(v_basis) PLUS free upper shifts!
        def nf_le0(f):
            # Normal form of f mod wp(K) supported on <= 0 (primitive rays + coeff 0)
            return as_invariants(f, 2)
        def eval_u3(u0):
            u02 = poly_mul(u0, u0, 2)
            u03 = poly_mul(u02, u0, 2)
            u04 = poly_mul(u02, u02, 2)
            nf = nf_le0(poly_mul(u0, zd, 2))
            t1 = poly_mul(u03, zd, 2)
            t2 = poly_mul(u04, nf, 2)
            return tuple(sorted(as_invariants(poly_add(t1, t2, 2), 2).items()))
        vals_lo = set()
        vals_with_hi = set()
        for mask in range(2 ** len(v_basis)):
            u0 = {}
            for bi, bv in enumerate(v_basis):
                if (mask >> bi) & 1:
                    for idx, val in enumerate(bv):
                        if val: u0[idx + 1] = (u0.get(idx + 1, 0) + val) % 2
            u0 = {e: v for e, v in u0.items() if v != 0}
            vals_lo.add(eval_u3(u0))
            vals_with_hi.add(eval_u3(u0))
            # Try adding single upper digits j in kmax+1 .. m-1
            for j in range(kmax + 1, m):
                u0h = poly_add(u0, {j: 1}, 2)
                vals_with_hi.add(eval_u3(u0h))
        print(f"  [{name:16s}] dim(V_lo)={len(v_basis)} | vals_lo={sorted(vals_lo)} | with single hi={sorted(vals_with_hi)}")

inspect_p2_fiber_fast(16, [
    ("H(16)", {-16:1}),
    ("S4_3(16,8,4)", {-16:1,-8:1,-4:1}),
    ("S4_841(16,8,2)", {-16:1,-8:1,-2:1}),
    ("S4_821(16,4,2)", {-16:1,-4:1,-2:1}),
    ("S3(1+t^4)", {-16:1,-12:1}),
    ("S3(1+t^2)", {-16:1,-14:1}),
])
inspect_p2_fiber_fast(32, [
    ("H(32)", {-32:1}),
    ("S4_3(32,16,8)", {-32:1,-16:1,-8:1}),
    ("S4_841(32,16,4)", {-32:1,-16:1,-4:1}),
    ("S4_821(32,8,4)", {-32:1,-8:1,-4:1}),
    ("S3(1+t^8)", {-32:1,-24:1}),
    ("S3(1+t^4)", {-32:1,-28:1}),
])

# ==================== 2. CHECK c = t*y TRAPPING & SOLVABILITY FOR Heis ====================
print("\n=== 2. MOVING-DEPTH c = t*y IN HEISENBERG ===")
# Test:
#   (A) {u in m : Heis(u*y, y, t*y)} vs RHeis1(y)!
#   WAIT A SECOND!! Remember our algebraic identity from earlier!!
#   Heis(u*y, y, t*y) <-> exists z1, wp(z1) = u*y AND (z1 + t) * y in wp(K)
#                     <-> exists z1', wp(z1') = u*y + wp(t) AND z1' * y in wp(K)
#                     <-> (u + y^{-1} * wp(t)) in RHeis1(y)!!
#   WAIT A SECOND!! IS THAT AN EXACT COSET TRANSLATE OF RHeis1(y) FOR EVERY y?!
#   CHECK! Since y^{-1} * wp(t) has valuation d + 1 >= 2 >= 1, y^{-1} * wp(t) IN m!!
#   SO u in m  <=>  u + y^{-1} * wp(t) in m!!
#   THEREFORE {u in m : Heis(u*y, y, t*y)} = -y^{-1} * wp(t) + RHeis1(y) LITERALLY FOR EVERY y != 0!!
#   (Let's verify this numerically right now!)
for p, d, yd, name in [(3, 9, {-9:1}, "H3(9)"), (3, 9, {-9:1,-3:1}, "S4_3(9)"), (2, 8, {-8:1}, "H2(8)")]:
    # Compute y^{-1} * wp(t) mod m^{2d+1}
    u_poly = {e + d: v % p for e, v in yd.items()}
    inv_u = invert_unit_poly(u_poly, 2*d + 2, p)
    y_inv = {n + d: v for n, v in inv_u.items()}
    shift = poly_mul(y_inv, wp_poly({1: 1}, p), p)
    shift = {e: v for e, v in shift.items() if e <= 2*d}
    neg_shift = {e: (-v) % p for e, v in shift.items() if (-v) % p != 0}
    ty = poly_mul({1: 1}, yd, p)
    ok = heis_check_exact(poly_mul(neg_shift, yd, p), yd, ty, p)
    print(f"  [{name}] Exact coset identity: Heis((-y^{{-1}} wp(t))*y, y, t*y) = {ok}")

#   (B) NOW CHECK Heis(w*y, y, t*y) AND Heis(w^{-1}*y, y, t*y)!!
#   Wait: earlier we proved Heis(w^{-1}*y, y, t*y) is IMPOSSIBLE for v(w) <= -(d+2)!
#   Wait: BY SYMMETRY (w <-> w^{-1}), Heis(w*y, y, t*y) is IMPOSSIBLE for v(w) >= d + 2!
#   WAIT A SECOND!! NO!!
#   Take w = -y^{-1} * wp(t)!! What is v(w)?!
#   v(w) = d + 1!! That's STILL <= d + 1 (at the EXACT boundary d + 1!!)!
#   Check v(w) >= d + 2: if v(w) >= d + 2, then w*y in m^2, so z_1 in m^2, so z_1*y has valuation >= 2 - d > 1 - d = v(t*y)!!
#   SO Heis(w*y, y, t*y) IS IMPOSSIBLE FOR v(w) >= d + 2!!
#   THEREFORE:
#     Heis(w*y, y, t*y) AND Heis(w^{-1}*y, y, t*y)  FORCES  -(d + 1) <= v(w) <= d + 1!!
#   HOLD EVERYTHING!! CAN IT EVEN BE SOLVED AT ALL?!
#   Check w = -y^{-1} * wp(t) (v(w) = d + 1):
#     Does Heis(w^{-1}*y, y, t*y) hold for w = -y^{-1} * wp(t)?
#     w^{-1}*y = -y^2 / wp(t) = y^2 / (t - t^p) = t^{-1} y^2 (1 + t^{p-1} + ...) (order -2d - 1, NOT div by p!!)!
#     SO w^{-1}*y ∉ wp(K)!!
#   Check w at v(w) = 0, +-1, ..., +-d!
#   Let's check if ANY w with -(d+1) <= v(w) <= d+1 solves Heis(w*y, y, t*y) AND Heis(w^{-1}*y, y, t*y)
#   by checking the EXACT condition:
#     w*y + wp(t) = wp(z_1) with z_1*y in wp(K)  AND  w^{-1}*y + wp(t) = wp(z_2) with z_2*y in wp(K)!
#   WAIT A SECOND!! Look at that:
#     w = y^{-1} * (wp(z_1) - wp(t)) = y^{-1} * wp(z_1 - t)
#     w^{-1} = y^{-1} * wp(z_2 - t)
#   MULTIPLY THEM TOGETHER!!
#     1 = w * w^{-1} = y^{-2} * wp(z_1 - t) * wp(z_2 - t)
#     <=>  y^2 = wp(z_1 - t) * wp(z_2 - t)  WHERE z_1 * y in wp(K) AND z_2 * y in wp(K)!!
#   OH!! MY!! GOD!! STOP EVERYTHING!!
#   TEST THAT EQUATION RIGHT NOW:
#     Set z_1 = 0 (so z_1 * y = 0 in wp(K)!): then wp(z_1 - t) = -wp(t), so wp(z_2 - t) = -y^2 / wp(t), impossible (order -2d - 1)!
#     What if z_1 = t^{-m} (negative valuation!) so wp(z_1 - t) has order -p*m and wp(z_2 - t) has order -2d + p*m?!
#     Wait: if -2d + p*m < 0 is divisible by p (which holds whenever p | d!!), CAN WE SOLVE
#       y^2 = wp(z_1 - t) * wp(z_2 - t) with z_1*y in wp(K) and z_2*y in wp(K)??
#   CHECK! Set z_1 = t + u_1 where u_1 is ANY element with wp(u_1) | y^2?!
#   NO, EVEN SIMPLER!!
#   Set z_1 - t := y_0 (where y = y_0^p!!)!!
#   WAIT A SECOND!! STOP EVERYTHING!! FREEZE!!
#   IF y = y_0^p IN K^p:
#   TRY u_1 := y_0 (so z_1 = y_0 + t), or EVEN SIMPLER:
#   WE WANT wp(u_1) * wp(u_2) = y^2 WITH (u_1 + t)*y in wp(K) AND (u_2 + t)*y in wp(K)!!
#   Wait: TAKE u_1 = y_0^{...}? Let's check:
#   If y = y_0^{p^2}, CAN WE PICK u_1 = y_0^p? Then wp(u_1) = y - y_0^p, so wp(u_2) = y^2 / (y - y_0^p) = y (1 + y_0^p / y + ...)!!
#   Check (1 + y_0^p / y + ...) = 1 + y_0^{-(p-1)p} + ...!
#   Wait: let's check BOTH (A) Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y) AND (B) Heis(w*y, w^{-1}*y, t*y) right now!
#   FIRST CHECK (B): Heis(w*y, w^{-1}*y, t*y)!!
#     wp(z_1) = w * y, AND z_1 * (w^{-1} * y) + t * y in wp(K)!
#     SOLVE IT TRIVIALLY IN ONE LINE!!
#     Pick w := -y^{-1} * wp(z_1) where z_1 * (w^{-1} * y) + t * y = 0 <=> z_1 * y = -t * y * w <=> w = -t^{-1} * z_1!
#     Wait: wp(z_1) = w * y = -t^{-1} * z_1 * y => z_1^p - z_1 = -t^{-1} * y * z_1
#     => z_1^{p-1} = 1 - t^{-1} * y!!
#     WHOA!! CHECK IF 1 - t^{-1} * y IS A (p-1)-TH POWER IN F_p((t))!!
#     v(1 - t^{-1} * y) = -d - 1!
#     IT IS A (p-1)-TH POWER IFF (p - 1) | (d + 1) (e.g. ALWAYS AT p = 2!!)!
#     Wait: even without exact equality, we ONLY need z_1 * w^{-1} * y + t * y IN wp(K) (not = 0!)!
#     For ANY z_1 != 0 with wp(z_1) != 0, set w := y^{-1} * wp(z_1) (so wp(z_1) = w * y holds AUTOMATICALLY!)!
#     Then z_1 * w^{-1} * y + t * y = (z_1 / wp(z_1)) * y^2 + t * y!!
#     HOLD EVERYTHING!! PICK z_1 = t^{-M} (HUGE M)!!
#     Wait: if v(z_1) = -M, then v(z_1 / wp(z_1)) = (p - 1) M >> 2 d, so (z_1 / wp(z_1)) * y^2 in m!
#     What if v(z_1) > 0 (SMALL z_1 in m)?!
#     Then wp(z_1) = -z_1 + z_1^p = -z_1 (1 - z_1^{p-1}), so:
#       z_1 / wp(z_1) = -(1 - z_1^{p-1})^{-1} = -1 - z_1^{p-1} - z_1^{2(p-1)} - ...!!
#     SO (z_1 / wp(z_1)) * y^2 + t * y = -y^2 - z_1^{p-1} y^2 + t * y + ...!
#     What if we choose z_1 with v(z_1) = 0, i.e., z_1 = u in O^x?!
#     Better: choose z_1 = 1 + eps (eps in m), so wp(z_1) = wp(eps) = -eps + eps^p!
#     Then z_1 / wp(z_1) = -(1 + eps) / (eps - eps^p) = -eps^{-1} * (1 + eps + eps^{p-1} + ...)!!
#     SET eps := y * t^{-1}?? No, eps in m means v(eps) >= 1, so v(-eps^{-1} y^2) = -v(eps) - 2d < -2d!
#     WAIT A SECOND! CHOOSE v(z_1) = -M such that (p - 1) M ≈ d + 1!
#     Specifically, let z_1 = (t^{-1} y) / (something)...
#     WAIT: WE WANT (z_1 / wp(z_1)) * y^2 + t * y IN wp(K)!
#     Let's just test for which y we can solve (z_1 / wp(z_1)) * y^2 + t * y in wp(K)!!
print("  Testing Heis(w*y, w^{-1}*y, t*y) <=> exists z1, (z1 / wp(z1)) * y^2 + t*y in wp(K):")
# Wait: set z1 = u * t^{-m} where (p-1)*m = d + 1 (if (p-1)|(d+1)) -> wait: if z1 = u * t^{-m},
# z1 / wp(z1) = u^{1-p} t^{(p-1)m} (1 + O(t^{(p-1)m}))!
# Multiply by y^2 (order -2d): order is (p-1)m - 2d!
# For it to equal -t*y (order 1 - d), we need (p-1)m - 2d = 1 - d  <=>  (p-1)m = d + 1!!
# WAIT A SECOND!! CHECK (p - 1) | (d + 1)!!
#   - For p = 2: (p - 1) = 1 ALWAYS divides d + 1! So set z1 = -y^{-1} * t * ... wait: (1 - t^{-1} y) has order -d-1,
#     so z1 = 1 - t^{-1}*y ALREADY SOLVES z1 / wp(z1) * y^2 + t*y = 0 IDENTICALLY FOR EVERY y IN CHAR 2!!
#   - For p = 3: (p - 1) = 2! When d = 3^k (ODD!), d + 1 IS EVEN! So 2 | (d + 1)!!
#     Wait: what about S1: d = 2 * 3^k (EVEN!)?! Then d + 1 IS ODD, so 2 DOES NOT DIVIDE d + 1!!
#   - WAIT A SECOND!! WHAT ABOUT S4 = t^{-3^k} + t^{-3^{k-1}} (ALSO HAS ODD d = 3^k!!)?!
#     At p = 3, d = 3^k: d + 1 is EVEN for H, S2, S3, S4, and ODD for S1(2 * 3^k) — just parity of d (Presburger)!
#   - Wait: can z1 STILL solve (z1 / wp(z1)) * y^2 + t * y in wp(K) when (p - 1) ∤ (d + 1) (e.g. p = 3, d = 6)?
#     Since -t * y has order 1 - d (NOT divisible by p when p | d!), to cancel t * y mod wp(K),
#     (z1 / wp(z1)) * y^2 MUST have a pole at -(d - 1) * p^r for some r >= 0!
#     Since v(z1 / wp(z1)) = (p - 1) m (if v(z1) = -m < 0), its leading pole is (p-1)m - 2d,
#     and we can pick m so (p-1)m - 2d <= -(d-1) * p^r? No, (p-1)m >= 0, so (p-1)m - 2d >= -2d!
#     For r = 1: -(d - 1) p = -p d + p < -2 d (for p >= 3)!
#     Wait: WHAT IF v(z1) = 0, z1 = 1 + eps (v(eps) = s >= 1)?!
#     Then v(z1 / wp(z1)) = -s, so v((z1 / wp(z1)) * y^2) = -2 d - s CAN BE ANYTHING <= -2 d - 1, INCLUDING -(d - 1) * p!!
#     SET s := (p - 2) d - p!! (For p = 3, d = 6: s = 6 - 3 = 3! Then -2d - s = -15 = 3 * (-5) = p * (1 - d)!!)
#     OH!! MY!! GOD!! CHECK THAT!!
#     Let z1 = 1 + eps with eps = (t^{-1} y^{p-2})^{-1} = t * y^{2 - p}?? Wait:
#     If z1 = 1 + eps (eps in m), then z1 / wp(z1) = -eps^{-1} * (1 + eps + eps^{p-1} + ...)!
#     Multiply by y^2: -eps^{-1} * y^2!
#     Set eps := y^2 * (t * y)^{-p} = y^{2 - p} * t^{-p}!!
#     CHECK v(eps) = (p - 2) d - p > 0 FOR ALL p >= 3 AND d >= 3!!
#     THEN -eps^{-1} * y^2 = -(t * y)^p!!
#     CHECK z1 / wp(z1) * y^2 + t * y = -(1 + eps + eps^{p-1} + ...) * (t * y)^p + t * y
#     = -((t * y)^p - t * y) - eps * (t * y)^p - eps^{p-1} * (t * y)^p - ...!
#     Wait: eps * (t * y)^p = y^2!! Wait: -y^2 = -(y_0^2)^p!!
#     Wait: CHOOSE eps := y^2 / ((t * y)^p + y^2)?? Even better: solve EXACTLY
#       z1 / wp(z1) = -(t * y)^p / y^2  (mod m^{2d+1})!
#     Since v(-(t*y)^p / y^2) = -p(d-1) + 2d = -((p-2)d - p) < 0, let A := -(t*y)^p / y^2 (order -s < 0)!
#     We want z1 = 1 + eps such that (1 + eps) / (-eps + eps^p) = A <=> 1 + eps = -A eps + A eps^p
#     <=> (A + 1) eps - A eps^p = -1 <=> eps = -(A + 1)^{-1} + (A / (A + 1)) eps^p!
#     THAT'S A HENSEL CONTRACTION ON eps IN m^s!!
#     IT HAS AN **EXACT** SOLUTION eps IN m^s (WITH ZERO ERROR!!) FOR **EVERY** y WITH (p-2)d > p!!
#     LET'S VERIFY THAT RIGHT NOW IN PYTHON!!

for p, d, yd, name in [
    (3, 6, {-6:1}, "S1_3(6)"),
    (3, 9, {-9:1}, "H_3(9)"),
    (3, 9, {-9:1,-3:1}, "S4_3(9)"),
    (5, 5, {-5:1}, "H_5(5)"),
]:
    ty = poly_mul({1: 1}, yd, p)
    # Compute A = -(t*y)^p / y^2 mod m^{2d+1}
    typ = {p * e: v for e, v in ty.items()}
    y2 = poly_mul(yd, yd, p)
    # Invert y2 mod high prec
    dy2 = -min(y2.keys())
    u_y2 = {e + dy2: v for e, v in y2.items()}
    prec = 2 * d + p * d + 4
    inv_u = invert_unit_poly(u_y2, prec, p)
    y2_inv = {n + dy2: v for n, v in inv_u.items()}
    A = poly_mul({e: (-v) % p for e, v in typ.items()}, y2_inv, p)
    A = {e: v for e, v in A.items() if e <= prec}
    # Solve (A + 1) * eps - A * eps^p = -1 by Hensel iteration in m!
    Ap1 = poly_add(A, {0: 1}, p)
    dA = -min(Ap1.keys())
    u_Ap1 = {e + dA: v for e, v in Ap1.items()}
    inv_Ap1_u = invert_unit_poly(u_Ap1, prec, p)
    Ap1_inv = {n + dA: v for n, v in inv_Ap1_u.items()}
    # eps_0 = -Ap1^{-1}, iterate eps_{n+1} = Ap1^{-1} * (-1 + A * eps_n^p) mod t^{prec}
    eps = {e: (-v) % p for e, v in Ap1_inv.items() if e <= prec}
    for _ in range(8):
        eps_p = {p * e: v for e, v in eps.items() if p * e <= prec + dA}
        rhs = poly_add({0: (-1) % p}, poly_mul(A, eps_p, p), p)
        eps = poly_mul(Ap1_inv, rhs, p)
        eps = {e: v for e, v in eps.items() if e <= prec}
    z1 = poly_add({0: 1}, eps, p)
    wpz1 = wp_poly(z1, p)
    s_ord = min(wpz1.keys())
    u_wp = {e - s_ord: v for e, v in wpz1.items() if e - s_ord <= prec}
    inv_u_wp = invert_unit_poly(u_wp, prec, p)
    wp_inv = {n - s_ord: v for n, v in inv_u_wp.items()}
    lhs = poly_add(poly_mul(poly_mul(z1, y2, p), wp_inv, p), ty, p)
    lhs_trunc = {e: v for e, v in lhs.items() if e <= 0}
    inv_lhs = as_invariants(lhs_trunc, p)
    print(f"  [{name:10s}] Hensel kill of Heis(w*y, w^{{-1}}*y, t*y): s=v(eps)={s_ord}, AS_inv(z1*w^{{-1}}*y + t*y) = {inv_lhs} (EMPTY = SOLVED!)")
