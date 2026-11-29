#!/usr/bin/env python3
"""
Final Probe 3D computational checks:
1. Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y) inside the trapped band -(d+1) <= v(w) <= d+1
   (testing p=2 d=4, 8 and p=3 d=3, 9 across H, S1, S2, S3, S4!).
2. Heis((1+u)*y, u*y, c) (w in 1 + m) surjectivity using u = u_0 + u_1 (v(u) <= p) at p=2, 3!
3. Multi-degree slices ([u^2 y]_1, [u^3 y]_1) on u in R_y at p = 3, d = 27 (fast u = u_0^3 + r)!
"""

import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_3A_stabilizer import gf_rref, nullspace, as_invariants, invert_unit_poly
from probe_3D_clean import poly_mul, poly_add, wp_poly, heis_check_exact

print("=== 1. TESTING Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y) IN TRAPPED BAND ===")
# Exact reformulation:
#   Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y)
#   <=> exists u1, u2 in K: wp(u1) * wp(u2) = y^2  AND  (u1 + t)*y in wp(K)  AND  (u2 + t)*y in wp(K)!
# Notice: if v(w) = 0, then w in O^x, v(w*y) = -d, v(w^{-1}*y) = -d, so v(u1) = v(u2) = -d/p!
# Wait: what if v(w) = k != 0? By symmetry w <-> w^{-1}, WLOG 0 <= v(w) <= d + 1.
# Since w*y in wp(K) and w^{-1}*y in wp(K):
#   - v(w^{-1}*y) = -v(w) - d < 0 must be divisible by p! When p | d, this forces p | v(w)!
#   - v(w*y) = v(w) - d: if < 0 must be div by p; if = 0 IMPOSSIBLE (wp(K) cap O <= m); if > 0 then v(w) = d + 1 (not div by p!!).
#   WAIT A SECOND!! STOP!! FREEZE!!
#   IF p | d (which holds for H, S2, S3, S4, and p-divisible S1!!):
#   Look at v(w) in [0, d + 1]:
#     - v(w^{-1}*y) = -v(w) - d < 0 is in wp(K) => p | (-v(w) - d) => p | v(w)!!
#     - Therefore v(w) CANNOT be d + 1 (since p | d => p ∤ d + 1)!!
#     - Therefore 0 <= v(w) <= d - p (since v(w) != d, as v(w*y) != 0)!!
#   So v(w) = p * r with 0 <= r <= d/p - 1!
#   Then:
#     v(w*y) = -(d - p*r) => v(u1) = -(d/p - r)
#     v(w^{-1}*y) = -(d + p*r) => v(u2) = -(d/p + r)
#   NOW CHECK (u1 + t) * y in wp(K) AND (u2 + t) * y in wp(K)!!
#     v((u1 + t) * y) = -d - (d/p - r) = -(d + d/p - r) < 0!
#     v((u2 + t) * y) = -d - (d/p + r) = -(d + d/p + r) < 0!
#     BOTH MUST BE DIVISIBLE BY p!!
#     Since p | d, this forces:
#       p | (d/p - r)  AND  p | (d/p + r)!!
#   CHECK WHAT THAT IMPLIES!!
#     (i) Adding them: p | (2 * d/p)!
#         For odd p >= 3: this FORCES p^2 | d!! (So for p=3, d=3: IMPOSSIBLE!)
#         For p = 2: 2 | (d/2 - r) <=> r ≡ d/2 (mod 2)!
#     (ii) For odd p >= 3 and p^2 | d: p | r, so v(w) = p^2 * q!
#   LET'S TEST p = 2, d = 4 (only r = 0, v(w) = 0, u1 = t^{-2} + ...? No, d/2 = 2, r in {0, 1}, need r ≡ 2 mod 2 => r = 0 ONLY!)
#   At p = 2, d = 4, r = 0: v(w) = 0, so w = 1 + w_1 t + w_2 t^2 + ...
#   Let's exhaustively check ALL w = 1 + w_1 t + ... + w_7 t^7 at p = 2, d = 4!
for d, name, yd in [(4, "H2(4)", {-4:1}), (4, "S4_3(4)", {-4:1,-2:1,-1:1}), (4, "S3(4)", {-4:1,-3:1}), (6, "S1(6)", {-6:1})]:
    ty = poly_mul({1: 1}, yd, 2)
    # Test v(w) = 0 (and for d=6, also v(w) = 2: r=1 since d/2=3 odd => r=1 ONLY!)
    r_list = [0] if (d // 2) % 2 == 0 else [1]
    sols = 0
    sample = None
    for r in r_list:
        # w = t^{2r} * (1 + sum_{j=1}^{2d-1} w_j t^j)
        # Wait: need w*y and w^{-1}*y up to m^1, and z1, z2 up to m^{d+1}, so w mod t^{2d}?
        # Actually z1*y needs z1 up to t^d, which needs w*y up to t^d, which needs w up to t^{2d}!
        # Even simpler: check if w = t^{2r} * (1 + ...) can satisfy AS(w*y) = 0 AND AS(w^{-1}*y) = 0 AND both Heis!
        # Exact required unit-digit precision:
        # w * y has min exp 2*r - d, so up to t^d needs w_1..w_{2d - 2r};
        # w^{-1} * y has min exp -2*r - d, so up to t^d needs inv_u digits up to t^{2d + 2r},
        # which is uniquely determined by w_1..w_{2d + 2r}!
        # For d=4, r=0: 2d + 2r = 8 (256 masks); for d=6, r=1: 2d + 2r = 14 (16,384 masks).
        nbits = 2 * d + 2 * r
        for mask in range(1 << nbits):
            unit = {0: 1}
            for b in range(nbits):
                if (mask >> b) & 1:
                    unit[b + 1] = 1
            inv_u = invert_unit_poly(unit, nbits + 2, 2)
            w = {e + 2*r: v for e, v in unit.items()}
            wi = {e - 2*r: v for e, v in inv_u.items()}
            wy = {e: v for e, v in poly_mul(w, yd, 2).items() if e <= d}
            wiy = {e: v for e, v in poly_mul(wi, yd, 2).items() if e <= d}
            if heis_check_exact(wy, yd, ty, 2) and heis_check_exact(wiy, yd, ty, 2):
                sols += 1
                if sample is None:
                    sample = (r, sorted(unit.items()))
    print(f"  p=2, [{name:8s}] (d={d}, r={r_list}, nbits={2*d+2*r_list[0]}): solutions found = {sols} | sample = {sample}")

print("\n=== 2. TESTING Heis((1+u)*y, u*y, c) WITH u = u_0 + u_1 (v(u) <= p) ===")
for p, d, cands in [
    (3, 9, [("H(9)", {-9:1}), ("S4(9,3)", {-9:1,-3:1}), ("S3(1+t^3)", {-9:1,-6:1}), ("S1(18)", {-18:1})]),
    (2, 8, [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S3(1+t^2)", {-8:1,-6:1}), ("S1(12)", {-12:1})]),
    (3, 27, [("H(27)", {-27:1}), ("S4(27,9)", {-27:1,-9:1}), ("S3(1+t^9)", {-27:1,-18:1})]),
]:
    print(f"\n  p={p}, d={d}: Choosing u = u_0 + y^{{-1}}*wp(t^{{-m0}}) (v(u) small):")
    for name, yd in cands:
        dd = -min(yd.keys())
        # Solve u0 in m with (1+u0)*y in wp(K)
        rays = set()
        for j in range(0, dd + 1):
            for ey in yd:
                e = j + ey
                if e == 0: rays.add(0)
                elif e < 0:
                    k = e
                    while k % p == 0: k //= p
                    rays.add(k)
        ray_list = sorted(rays)
        ray_idx = {r: i for i, r in enumerate(ray_list)}
        inv_y = as_invariants(yd, p)
        aug = [[0] * (dd + 1) for _ in range(len(ray_list))]
        for ci, j in enumerate(range(1, dd + 1)):
            prod = {j + ey: vy for ey, vy in yd.items()}
            for r, val in as_invariants(prod, p).items():
                aug[ray_idx[r]][ci] = val
        for r, val in inv_y.items():
            aug[ray_idx[r]][dd] = (-val) % p
        rref_aug, pivs_aug = gf_rref(aug, p)
        u0 = {pc + 1: rref_aug[r_i][dd] for r_i, pc in enumerate(pivs_aug) if rref_aug[r_i][dd] != 0}
        # Add u1 = y^{-1} * wp(t^{-m0}) mod m^{dd+1} where m0 = (dd - 1) // p!
        m0 = (dd - 1) // p
        u_poly = {e + dd: v % p for e, v in yd.items()}
        inv_u = invert_unit_poly(u_poly, dd + 2, p)
        y_inv = {k + dd: v for k, v in inv_u.items()}
        u1 = {e: v for e, v in poly_mul(y_inv, wp_poly({-m0: 1}, p), p).items() if e <= dd}
        u = poly_add(u0, u1, p)
        # Check (1+u)*y in wp(K)
        a = poly_mul(poly_add({0: 1}, u, p), yd, p)
        assert not as_invariants(a, p)
        # Compute z1
        z1 = {}
        min_a = min(a.keys()) if a else 0
        if min_a < 0:
            for e in range(min_a // p, 0):
                val = (a.get(p * e, 0) + z1.get(p * e, 0)) % p
                if val: z1[e] = val
        rem = poly_add(a, wp_poly(z1, p), p, sign=-1)
        for e in range(1, dd + 1):
            prev = z1.get(e // p, 0) if (e % p == 0) else 0
            val = (prev - rem.get(e, 0)) % p
            if val: z1[e] = val
        M = poly_add(poly_mul(z1, yd, p), poly_mul(u, poly_mul(yd, yd, p), p), p, sign=-1)
        vM = min(M.keys()) if M else 0
        # Safe linear regime for r: need (r*y)^p * (u*y) in m => p*(v(r) - dd) + v(u) - dd >= 1
        # => v(r) >= ceil(((p+1)*dd + 1 - v(u)) / p)
        vu = min(u.keys())
        r_min = ((p + 1) * dd + 1 - vu + p - 1) // p
        B_lin = -(vM + r_min)
        if B_lin >= 0:
            target_rays = [0] + sorted([k for k in range(-B_lin, 0) if k % p != 0])
            r_exps = list(range(r_min, -vM + 1))
            t_idx = {r: i for i, r in enumerate(target_rays)}
            mat = [[0] * len(target_rays) for _ in range(len(r_exps))]
            for ri, re in enumerate(r_exps):
                inv_mr = as_invariants({re + em: vm for em, vm in M.items()}, p)
                for rk, rv in inv_mr.items():
                    if rk in t_idx:
                        mat[ri][t_idx[rk]] = rv
            _, piv_m = gf_rref(mat, p)
            full_surj = (len(piv_m) == len(target_rays))
        else:
            full_surj, target_rays, piv_m = False, [], []
        print(f"    [{name:12s}] vu={vu}, v(M)={vM:4d}, r_min={r_min:2d}, B_lin={B_lin:2d}, rank={len(piv_m)}/{len(target_rays)}, LINEAR_SURJ_TO_B_lin={full_surj}")

print("\n=== 3. MULTI-DEGREE FIBER AT p = 3, d = 27: {u in R_y : u^3*y in wp(K)} -> [u^2*y]_1 ===")
# Wait: at p = 3, u^3 = u_0^9 + r^3 descends via Frobenius (just like u^2 at p = 2!),
# while u^2 = u_0^6 + 2 u_0^3 r + r^2 is prime-to-3!
# Let's check for y = z^3 (m = 9, d = 27) the fiber {u in R_y : u^3*y in wp(K)} -> [u^2*y]_1!
# Remember u = u_0^3 + r with v(r) >= 2m + 1 = 19, r*z^3 ≡ -NF_<(u_0*z) (mod m).
#   u^3 * z^3 = (u_0^9 + r^3) * z^3 = (u_0^3 * z)^3 + r^3 * z^3 ≡ u_0^3 * z (mod wp(K)) [since v(r^3 z^3) >= 57 - 27 = 30 > 0!]
#   u^2 * z^3 = (u_0^6 + 2 u_0^3 r + r^2) * z^3 = (u_0^2 * z)^3 + 2 u_0^3 (r * z^3) + r^2 * z^3
#             ≡ u_0^2 * z + 2 u_0^3 * (-NF_<(u_0 * z)) (mod wp(K)) [since v(r^2 z^3) >= 38 - 27 = 11 > 0!]!
m = 9
for name, yd in [
    ("H(27)", {-27:1}),
    ("S4(27,9)", {-27:1,-9:1}),
    ("S3(1+t^9)", {-27:1,-18:1}),
    ("S3(1+t^3)", {-27:1,-24:1}),
]:
    zd = {e // 3: v for e, v in yd.items()}
    # Find {u_0 in span(t^1..t^{m//3}) : u_0^3 * z in wp(K)} (note u_0^3 is LINEAR in F_3!!)
    kmax = m // 3 # = 3
    rays = set()
    for j in range(1, kmax + 1):
        for ez in zd:
            e = 3 * j + ez
            if e == 0: rays.add(0)
            elif e < 0:
                k = e
                while k % 3 == 0: k //= 3
                rays.add(k)
    ray_list = sorted(rays)
    ray_idx = {r: i for i, r in enumerate(ray_list)}
    mat = [[0] * kmax for _ in range(len(ray_list))]
    for ci, j in enumerate(range(1, kmax + 1)):
        prod = {3 * j + ez: vz for ez, vz in zd.items()}
        for r, val in as_invariants(prod, 3).items():
            mat[ray_idx[r]][ci] = val
    v_basis = nullspace(mat, kmax, 3)
    # Free upper shifts: h in span(t^4 .. t^8) ALWAYS satisfy h^3 * z in m!
    # Check image of u_0^2 * z - 2 u_0^3 * NF_<(u_0 * z) over span(v_basis) + free upper shifts!
    def eval_u2(u0):
        u02 = poly_mul(u0, u0, 3)
        u03 = poly_mul(u02, u0, 3)
        nf = as_invariants(poly_mul(u0, zd, 3), 3)
        t1 = poly_mul(u02, zd, 3)
        t2 = {e: (2 * v) % 3 for e, v in poly_mul(u03, nf, 3).items() if (2 * v) % 3 != 0}
        # -2 ≡ +1 mod 3: u^2*z^3 = u_0^2*z + 2 u_0^3 (-NF) = u_0^2*z + u_0^3 * NF (mod 3)!
        return tuple(sorted(as_invariants(poly_add(t1, poly_mul(u03, nf, 3), 3), 3).items()))
    # Wait: even with u_0 = h in span(t^4..t^8) (zero lower part!), h^2 * z has valuation >= 8 - 9 = -1!
    # So h = c*t^4 gives h^2 * z = c^2 * t^{-1}, hitting [t^{-1}] and [2*t^{-1}]? No, c^2 = 1 mod 3!
    vals = set()
    # Enumerate ALL u_0 in span(v_basis) + span(t^4, t^5, t^6)
    free_hi = [4, 5]
    total_dims = len(v_basis) + len(free_hi)
    for mask in range(3 ** total_dims):
        tmp = mask
        u0 = {}
        for bv in v_basis:
            c = tmp % 3; tmp //= 3
            if c:
                for idx, val in enumerate(bv):
                    if val: u0[idx + 1] = (u0.get(idx + 1, 0) + c * val) % 3
        for e in free_hi:
            c = tmp % 3; tmp //= 3
            if c: u0[e] = (u0.get(e, 0) + c) % 3
        u0 = {e: v for e, v in u0.items() if v != 0}
        vals.add(eval_u2(u0))
    print(f"  p=3, d=27 [{name:10s}]: dim(V_lo)={len(v_basis)}, |fiber_u2 (with t^4,t^5)|={len(vals)}, sample={sorted(vals)[:6]}")
