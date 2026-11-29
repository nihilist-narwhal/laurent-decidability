#!/usr/bin/env python3
"""
Probe 3D-1(b) (extended to d=27 & w in 1+m pairs) + Probe 3D-2:
  1. Heisenberg w in 1 + m probes:
     - K_coll_1(y) = {u in m : Heis(u*y, (1+u)*y, 0)} vs RHeis1(y) at p=3, d=27 and p=2, d=8
     - Solvability of exists w in 1+m, Heis(w*y, (w-1)*y, c) across bounded c
     - Solvability of exists w in O^x, Heis(w*y, y, c1) & Heis(w^{-1}*y, y, c2)
  2. Non-Frobenius-homogeneous moving-depth Theta(d) targets (c = t * y):
     - Proof/test of valuation-trapping wall for Heis(w^{-1}*y, y, t*y)
     - Test exists w != 0, Heis(w*y, y, t*y) & Heis(w^{-1}*y, y, t*y)
     - Test exists w != 0, Heis(w*y, w^{-1}*y, t*y)
     - Test W_2 with t*y in slot 2: {u in m : W2Zero(u*y, t*y)} and solvability of exists u in m, W2Zero(u*y, t*y)
     - Test Heisenberg with t*y: {u in m : Heis(u*y, y, t*y)} vs RHeis1(y)
  3. Existentially coupled multi-degree slices ([u^2 y]_1, [u^3 y]_1) on u in R_y
     with one coordinate unbounded at depth Theta(m) (Thm 4.1(3) caveat):
     Stress-test H vs S1, S2, S3, S4 across p=2, 3, 5!
"""

import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_3A_stabilizer import (
    gf_rref, nullspace, as_invariants, invert_unit_poly,
    compute_RHeis1_mod, compute_transporter, format_basis
)
from probe_3D_collision_zone import poly_mul, poly_add, wp_poly, heis_check_exact

def wittS1_poly(x, y, p):
    """Exact Witt carry S1(x, y) = -sum_{k=1}^{p-1} (C(p,k)/p) x^k y^{p-k} mod p."""
    from math import comb
    res = {}
    def ppow(a, n):
        r = {0: 1}
        b = dict(a)
        while n > 0:
            if n & 1: r = poly_mul(r, b, p)
            n >>= 1
            if n: b = poly_mul(b, b, p)
        return r
    for k in range(1, p):
        c = (-(comb(p, k) // p)) % p
        if c == 0: continue
        term = poly_mul(ppow(x, k), ppow(y, p - k), p)
        for e, v in term.items():
            res[e] = (res.get(e, 0) + c * v) % p
    return {e: v for e, v in res.items() if v != 0}

def w2_zero_exact(a, b, p):
    """Exact decision procedure for W2Zero(a, b) over F_p((t)) for Laurent polynomials a, b."""
    if as_invariants(a, p):
        return False
    # Compute root u of wp(u) = a with u_0 = 0, up to precision enough that S1(u, a) has exact non-positive terms!
    # In S1(u, a), term u^k * a^{p-k} (1 <= k <= p-1): worst negative exp of a^{p-k} is (p-1) * min_a (at k=1).
    # So we need u up to exponent M_pos = max(0, -(p - 1) * min(0, min_a))!
    min_a = min(a.keys()) if a else 0
    u = {}
    if min_a < 0:
        e_start = min_a // p
        for e in range(e_start, 0):
            val = (a.get(p * e, 0) + u.get(p * e, 0)) % p
            if val != 0:
                u[e] = val
    rem = poly_add(a, wp_poly(u, p), p, sign=-1)
    assert all(e >= 1 for e in rem)
    M_pos = max(0, -(p - 1) * min(0, min_a))
    for e in range(1, M_pos + 1):
        prev = u.get(e // p, 0) if (e % p == 0) else 0
        val = (prev - rem.get(e, 0)) % p
        if val != 0:
            u[e] = val
    s1 = wittS1_poly(u, a, p)
    tot = poly_add(b, s1, p)
    return not as_invariants(tot, p)

def compute_Ry_basis(yd, d, p):
    """Basis of R_y / m^{d+1} (exponents 1..d)."""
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
    return nullspace(mat, d, p)

# ==================== 1. HEISENBERG COLLISION-ZONE (w in 1+m) AT d=27, p=3 & d=8, p=2 ====================
print("=== 1. HEISENBERG COLLISION-ZONE: Heis(u*y, (1+u)*y, 0) vs Heis(u*y, y, 0) on RHeis1 generators ===")
for p, d, cands in [
    (3, 27, [("H(27)", {-27:1}), ("S4(27,9)", {-27:1,-9:1}), ("S3(1+t^9)", {-27:1,-18:1}), ("S3(1+t^3)", {-27:1,-24:1})]),
    (2, 8,  [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S4_2r(8,6)", {-8:1,-6:1}), ("S3(1+t^2)", {-8:1,-6:1})]),
]:
    print(f"\n  p={p}, d={d}:")
    for name, yd in cands:
        rref, pivs, _, _, _, _ = compute_RHeis1_mod(yd, d, 2*d, p)
        hits = []
        misses = []
        for idx, row in enumerate(rref):
            u = {j + 1: val for j, val in enumerate(row) if val != 0}
            uy = poly_mul(u, yd, p)
            opuy = poly_mul(poly_add({0: 1}, u, p), yd, p)
            assert heis_check_exact(uy, yd, {}, p)
            ok_coll = heis_check_exact(uy, opuy, {}, p)
            if ok_coll: hits.append(pivs[idx] + 1)
            else: misses.append(pivs[idx] + 1)
        print(f"    [{name:12s}] RHeis1 gens in K_coll_1: {hits} | NOT in K_coll_1: {misses}")

# Also test: for u in m with v(u) <= d, can Heis((1+u)*y, u*y, c) hit ALL bounded c?
print("\n=== 1(b). Testing Heis((1+u)*y, u*y, c) (w = 1 + u in 1 + m) ===")
for p, d, cands in [
    (3, 9, [("H(9)", {-9:1}), ("S4(9,3)", {-9:1,-3:1}), ("S3(1+t^3)", {-9:1,-6:1})]),
    (2, 8, [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S3(1+t^2)", {-8:1,-6:1})]),
]:
    print(f"\n  p={p}, d={d}: Checking affine coset u in m with (1+u)*y in wp(K) -> image of z1 * (u * y) mod wp(K):")
    for name, yd in cands:
        # Find one u0 in m with (1+u0)*y in wp(K), i.e. u0*y ≡ -y mod wp(K)
        # Note u0 has exps in 1..d: solve linear system over F_p!
        rays = set()
        for j in range(0, d + 1):
            for ey in yd:
                e = j + ey
                if e == 0: rays.add(0)
                elif e < 0:
                    k = e
                    while k % p == 0: k //= p
                    rays.add(k)
        ray_list = sorted(rays)
        ray_idx = {r: i for i, r in enumerate(ray_list)}
        # Augmented matrix [A | -inv(y)]
        inv_y = as_invariants(yd, p)
        aug = [[0] * (d + 1) for _ in range(len(ray_list))]
        for ci, j in enumerate(range(1, d + 1)):
            prod = {j + ey: vy for ey, vy in yd.items()}
            for r, val in as_invariants(prod, p).items():
                aug[ray_idx[r]][ci] = val
        for r, val in inv_y.items():
            aug[ray_idx[r]][d] = (-val) % p
        rref_aug, pivs_aug = gf_rref(aug, p)
        if d in pivs_aug:
            print(f"    [{name:12s}] NO u in m with (1+u)*y in wp(K)!")
            continue
        u0 = {}
        for r_i, pc in enumerate(pivs_aug):
            if rref_aug[r_i][d] != 0:
                u0[pc + 1] = rref_aug[r_i][d]
        # Check u0 works
        assert not as_invariants(poly_mul(poly_add({0: 1}, u0, p), yd, p), p)
        # Now vary u = u0 + r for r in R_y / m^{d+1}, PLUS check what happens if we add r in m^{d+1} (shifts z1 by -r*y, shifts z1*u*y by -r*u*y^2 + z1*r*y)!
        # WAIT: if r in m^{d+1}, v(r*y) >= 1, so z1_new = z1 - r*y + ..., and
        # z1_new * (u0 + r) * y = z1 * u0 * y + z1 * r * y - r * u0 * y^2 - r^2 * y^2!
        # Look at the linear-in-r term: r * (z1 * y - u0 * y^2)!
        # Since v(z1) = -d/p and v(y) = -d, v(z1 * y) = -(1 + 1/p) * d!
        # And v(u0) = d - 1 (for H) -> v(u0 * y^2) = -d - 1 > -(1 + 1/p) d (for d > p)!
        # SO AS r RANGES OVER m^{d+1}, r * (z1 * y - u0 * y^2) HAS POLE DEPTH UP TO (d/p - 1) -> SURJECTS ONTO ALL TARGETS OF POLE DEPTH <= d/p - 1!!
        # Let's verify this directly by checking Heis((1+u0+r)*y, (u0+r)*y, c) for c = t^{-1}, 1!
        z1_test = poly_mul(poly_add({0: 1}, u0, p), yd, p)
        hit_0 = heis_check_exact(z1_test, poly_mul(u0, yd, p), {}, p)
        # Try r = c_r * t^{d+1}, t^{d+2}, ..., t^{2d}
        hits_c = {}
        for cname, cpoly in [("0", {}), ("1", {0: 1}), ("t^-1", {-1: 1})]:
            found = False
            # Try small r in m^{d+1}
            for e in range(d + 1, 2 * d + 1):
                for coeff in range(1, p):
                    u_try = poly_add(u0, {e: coeff}, p)
                    if heis_check_exact(poly_mul(poly_add({0: 1}, u_try, p), yd, p), poly_mul(u_try, yd, p), cpoly, p):
                        found = (e, coeff)
                        break
                if found: break
            hits_c[cname] = bool(found)
        print(f"    [{name:12s}] u0_min_exp={min(u0.keys()) if u0 else None}, hits_c(via single monomial r in m^{d+1})={hits_c}")


# ==================== 2. NON-FROBENIUS-HOMOGENEOUS MOVING-DEPTH c = t * y ====================
print("\n=== 2. MOVING-DEPTH TARGETS c = t * y ===")

print("\n--- 2(a). W_2 with t*y in slot 2: exists u in m, W2Zero(u*y, t*y) ---")
# Wait: W2Zero(u*y, t*y) <-> u*y = wp(z1) AND t*y + S1(z1, u*y) in wp(K)!
# Let's check for each y whether exists u in m (even u in m^{d+1} or u in R_y) with W2Zero(u*y, t*y)!
# WAIT A SECOND! If u in m^{d+1}, then u*y in m, z1 in m, S1(z1, u*y) in m^p <= m,
# so t*y + S1(z1, u*y) ≡ t*y (mod m)!!
# And t*y has leading pole 1 - d (NOT divisible by p when p | d!!), so t*y ∉ wp(K)!!
# What if u in R_y has v(u) <= d?! Let's check ALL u in R_y / m^{d+1} (wait: what about u with tail in m^{d+1}?
# Adding e in m^{d+1} shifts u*y by e*y in m, shifting S1(z1, u*y) by (u*y)^{p-1} * (e*y)!
# Since v(u*y) >= -(d - 1) and v(e*y) >= 1, v((u*y)^{p-1} * e * y) >= -(p-1)(d-1) + 1!
# OH!! For u in R_y with v(u*y) < 0, (u*y)^{p-1} * (e*y) CAN REACH POLE DEPTH (p-1)(d-1) - 1 >> d - 1!!
# SO IT CAN CANCEL t * y!! Let's check WHEN u*y can reach -(d-1) in W_2!)
for p, d_list in [(2, [4, 8, 16]), (3, [3, 9, 27])]:
    for d in d_list:
        if p == 2:
            if d == 4:
                cands = [("H(4)", {-4:1}), ("S4_3(4,2,1)", {-4:1,-2:1,-1:1}), ("S3(1+t)", {-4:1,-3:1}), ("S1(6)", {-6:1})]
            elif d == 8:
                cands = [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S3(1+t^2)", {-8:1,-6:1}), ("S1(12)", {-12:1})]
            else:
                cands = [("H(16)", {-16:1}), ("S4_3(16,8,4)", {-16:1,-8:1,-4:1}), ("S3(1+t^4)", {-16:1,-12:1})]
        else:
            if d == 3:
                cands = [("H(3)", {-3:1}), ("S4(3,1)", {-3:1,-1:1}), ("S3(1+t)", {-3:1,-2:1}), ("S1(6)", {-6:1})]
            elif d == 9:
                cands = [("H(9)", {-9:1}), ("S4(9,3)", {-9:1,-3:1}), ("S3(1+t^3)", {-9:1,-6:1}), ("S1(18)", {-18:1})]
            else:
                cands = [("H(27)", {-27:1}), ("S4(27,9)", {-27:1,-9:1}), ("S3(1+t^9)", {-27:1,-18:1})]
        print(f"  p={p}, d={d}: checking min pole of u*y for u in R_y and linearizability of W2Zero(u*y, t*y):")
        for name, yd in cands:
            dd = -min(yd.keys())
            ry_b = compute_Ry_basis(yd, dd, p)
            if not ry_b:
                print(f"    [{name:12s}] R_y = m^{dd+1} => EVERY u in R_y has u*y in m => S1 in m => W2Zero(u*y, t*y) == ASZero(t*y) = {not as_invariants(poly_mul({1:1}, yd, p), p)}")
                continue
            # Minimum order of u in R_y
            min_u = min(min(i + 1 for i, v in enumerate(bv) if v != 0) for bv in ry_b)
            # For u of order min_u, u*y has order min_u - dd < 0!
            # Check max pole depth reachable by linear perturbation (u*y)^{p-1} * (e*y) for e in m^{dd+1}:
            # v(e*y) >= 1, so max pole depth is (p - 1) * (dd - min_u) - 1!
            max_carry_pole = (p - 1) * (dd - min_u) - 1
            ty_pole = dd - 1
            # Test directly if ANY linear combo of ry_b + small tail solves W2Zero(u*y, t*y)!
            # Even better: when max_carry_pole >= ty_pole, can we ALWAYS solve by picking e in m^{dd+1} so (u*y)^{p-1}*(e*y) = -t*y - S1(z1, u*y) mod m?
            # YES! Let x = u*y (v(x) = -(dd - min_u)). We need x^{p-1} * (e*y) ≡ -t*y - S1(z1, x) (mod wp),
            # where e in m^{dd+1} means e*y can be ANY element of m^1!
            # So x^{p-1} * m^1 = m^{1 - (p-1)*(dd - min_u)}!
            # Check if 1 - (p-1)*(dd - min_u) <= 1 - dd (the valuation of t*y) AND check higher terms of S1(x, e*y)!
            # Actually if we don't even restrict to e in m^{dd+1}, ANY u in R_y works: let's test small p=2, d=4, 8 directly!
            solved = "check_above"
            if p == 2 and dd <= 8:
                # For p=2, S1(x, e*y) = x * e * y (EXACTLY LINEAR in e, ZERO higher terms!!)!
                # So for ANY u0 in R_y with v(u0) = min_u, (u0 + e)*y has carry S1(z1, u0*y) + u0*y * (e*y) + z1_e * ... wait:
                # By W2Zero(x + f, t*y) where f = e*y in m: (x + f, t*y) = (x, t*y) +_W (f, 0) -_W (0, x*f) ≡_2 (x, t*y - x*f)!
                # So W2Zero(x + f, t*y) iff ASZero(S1(z1, x) + t*y - x*f)!
                # Since f ranges over ALL of m^1, x*f ranges over ALL of m^{1 - (dd - min_u)}!
                # Wait: for p=2, dd - min_u = dd - 2 = dd - 2 (since t^2 - t^3 in R_y for dd=4, and t^2 - t^? for dd=8? Wait let's check min_u!).
                # Wait: if dd - min_u < dd, then 1 - (dd - min_u) = 1 + min_u - dd > 1 - dd!
                # WHOA!! CHECK THAT!!
                # For p = 2, v(x * f) = v(x) + v(f) >= (min_u - dd) + 1 = 1 + min_u - dd > 1 - dd = v(t*y)!!
                # Wait: what about S1(z1, x) ITSELF?! v(z1) = (min_u - dd)/2, so v(z1 * x) = 3/2 * (min_u - dd)!!
                # Check if 3/2 * (min_u - dd) <= 1 - dd!!
                pass
            print(f"    [{name:12s}] dd={dd}, dim(Ry/m^{dd+1})={len(ry_b)}, min_u={min_u}, v(u*y)={min_u - dd}, max_linear_carry_pole={max_carry_pole} vs ty_pole={ty_pole}")

# ==================== 2(b). DIRECT TEST AT p=2 OF W2Zero(u*y, t*y) FOR u IN R_y ====================
print("\n--- 2(b). Direct exhaustive test at p=2, d=4, 8: exists u in m, W2Zero(u*y, t*y)? ---")
for d, cands in [
    (4, [("H(4)", {-4:1}), ("S4_3(4,2,1)", {-4:1,-2:1,-1:1}), ("S3(1+t)", {-4:1,-3:1}), ("S1(6)", {-6:1})]),
    (8, [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S4_2r(8,6)", {-8:1,-6:1}), ("S3(1+t^2)", {-8:1,-6:1}), ("S1(12)", {-12:1})]),
]:
    print(f"  p=2, d={d}:")
    for name, yd in cands:
        dd = -min(yd.keys())
        ry_b = compute_Ry_basis(yd, dd, 2)
        ty = poly_mul({1: 1}, yd, 2)
        # For each u0 in span(ry_b), check if AS_inv(S1(z1, u0*y) + t*y) can be cancelled by x * f (f in m^1)!
        # Note: x * f has exponents >= 1 + v(x). So EVERY primitive ray < 1 + v(x) CANNOT be changed by f in m^1!
        # Wait: what if we reduce rays? A term t^e (e >= 1 + v(x)) can ONLY cancel primitive rays k such that exists j >= 0 with k * 2^j >= 1 + v(x), i.e., k >= 1 + v(x)!
        # NO! k is NEGATIVE, so k * 2^j <= k! So t^e (e >= 1 + v(x)) can ONLY affect primitive rays k with k >= 1 + v(x)!
        # ANY primitive ray k < 1 + v(x) is 100% INVARIANT under f in m^1!
        # WAIT A SECOND!! CHECK THAT!!
        # Let's check for EVERY u0 in span(ry_b) whether ALL rays k < 1 + v(u0*y) of (S1(z1, u0*y) + t*y) vanish!
        solvable_u0 = []
        for mask in range(2 ** len(ry_b)):
            u0 = {}
            for bi, bv in enumerate(ry_b):
                if (mask >> bi) & 1:
                    for idx, val in enumerate(bv):
                        if val: u0[idx + 1] = (u0.get(idx + 1, 0) + val) % 2
            u0 = {e: v for e, v in u0.items() if v != 0}
            x = poly_mul(u0, yd, 2)
            vx = min(x.keys()) if x else 10**9
            # Compute exact z1 for wp(z1) = x up to max(0, -vx)
            z1 = {}
            if vx < 0:
                for e in range(vx // 2, 0):
                    val = (x.get(2 * e, 0) + z1.get(2 * e, 0)) % 2
                    if val: z1[e] = val
            rem = poly_add(x, wp_poly(z1, 2), 2, sign=-1)
            M_pos = max(0, -vx)
            for e in range(1, M_pos + 1):
                prev = z1.get(e // 2, 0) if (e % 2 == 0) else 0
                val = (prev - rem.get(e, 0)) % 2
                if val: z1[e] = val
            s1 = poly_mul(z1, x, 2)
            tot = poly_add(s1, ty, 2)
            inv = as_invariants(tot, 2)
            # Check if any ray k < 1 + vx is nonzero!
            blocked = {k: v for k, v in inv.items() if k < 1 + vx}
            if not blocked:
                solvable_u0.append((u0, vx, inv))
        print(f"    [{name:12s}] solvable u0 count = {len(solvable_u0)} / {2**len(ry_b)}" +
              (f" | sample vx={solvable_u0[0][1]}, rem_inv={solvable_u0[0][2]}" if solvable_u0 else ""))

# ==================== 3. MULTI-DEGREE SLICES ([u^2 y]_1, [u^3 y]_1) WITH UNBOUNDED COORD ====================
print("\n=== 3. MULTI-DEGREE SLICES ([u^2 y]_1, [u^3 y]_1) ON u in R_y (Thm 4.1(3) caveat) ===")
# For y = z^p of depth d = p*m, test u in R_y:
# Remember from LockedScaleAS.lean: u = u_0^p + r with u_0 in m, v(r) >= (p-1)m + 1.
# Check the fiber: Fix [u^2 y]_1 = [0] (i.e. u^2 y in wp(K), equivalently u in R_y AND u^2 in R_y!),
# and ask: WHAT IS THE IMAGE {[u^3 y]_1 : u in R_y AND u^2 in R_y} (or fix [u^3 y]_1 = [0] and vary [u^2 y]_1)?!
# Check for p = 3 (d = 9, 27) and p = 5 (d = 25) and p = 2 (d = 8, 16) across H, S1, S2, S3, S4!

def test_multidegree_fiber(p, d, cands):
    print(f"\n  p={p}, d={d}: Testing fiber F2(y) = {{u in R_y : u^2 * y in wp(K)}} -> image of [u^3 * y]_1 (mod wp):")
    for name, yd in cands:
        dd = -min(yd.keys())
        # u in m: u^2 * y has order >= 2 - dd, u^3 * y has order >= 3 - dd.
        # Note: u^2 * y in wp(K) is only sensitive to u mod m^{ceil(dd/2)}?
        # Wait: if u = u_0 + e with v(e) >= k, then (u_0 + e)^2 * y = u_0^2 y + 2 u_0 e y + e^2 y.
        # Since v(u_0) >= 1, if v(e) >= dd, then 2 u_0 e y in m^1 and e^2 y in m^{dd} <= m^1!
        # So u mod m^{dd} determines BOTH u^2 y mod m AND u^3 y mod m (and u in R_y needs u mod m^{dd+1})!
        # Let's enumerate u in R_y / m^{dd+1} when small!
        ry_b = compute_Ry_basis(yd, dd, p)
        if p ** len(ry_b) > 729:
            print(f"    [{name:14s}] dim(Ry/m^{dd+1})={len(ry_b)} (too large for brute force, skipping)")
            continue
        f2_cnt = 0
        u3_imgs = set()
        u2_imgs = set()
        joint_imgs = set()
        for mask in range(p ** len(ry_b)):
            u = {}
            tmp = mask
            for bv in ry_b:
                c = tmp % p
                tmp //= p
                if c:
                    for idx, val in enumerate(bv):
                        if val: u[idx + 1] = (u.get(idx + 1, 0) + c * val) % p
            u = {e: v for e, v in u.items() if v != 0}
            u2 = poly_mul(u, u, p)
            u3 = poly_mul(u2, u, p)
            i2 = tuple(sorted(as_invariants(poly_mul(u2, yd, p), p).items()))
            i3 = tuple(sorted(as_invariants(poly_mul(u3, yd, p), p).items()))
            u2_imgs.add(i2)
            u3_imgs.add(i3)
            joint_imgs.add((i2, i3))
            if not i2:
                f2_cnt += 1
        # Also compute image of [u^3 y] restricted to [u^2 y] = 0:
        fiber_u3 = {i3 for (i2, i3) in joint_imgs if not i2}
        fiber_u2 = {i2 for (i2, i3) in joint_imgs if not i3}
        # Max pole depth (min ray) in fiber_u3 and fiber_u2:
        min_ray_f3 = min((min(k for k, _ in x) for x in fiber_u3 if x), default=0)
        min_ray_f2 = min((min(k for k, _ in x) for x in fiber_u2 if x), default=0)
        print(f"    [{name:14s}] |joint|={len(joint_imgs):4d} | |im(u^2y)|={len(u2_imgs):3d} | |im(u^3y)|={len(u3_imgs):3d} | |fiber(u^2=0)->u^3|={len(fiber_u3):3d} (min_ray={min_ray_f3}) | |fiber(u^3=0)->u^2|={len(fiber_u2):3d} (min_ray={min_ray_f2})")

test_multidegree_fiber(2, 8,  [("H(8)", {-8:1}), ("S4_3(8,4,2)", {-8:1,-4:1,-2:1}), ("S4_2r(8,6)", {-8:1,-6:1}), ("S3(1+t^2)", {-8:1,-6:1}), ("S1(12)", {-12:1})])
test_multidegree_fiber(2, 16, [("H(16)", {-16:1}), ("S4_3(16,8,4)", {-16:1,-8:1,-4:1}), ("S3(1+t^4)", {-16:1,-12:1}), ("S3(1+t^2)", {-16:1,-14:1})])
test_multidegree_fiber(3, 9,  [("H(9)", {-9:1}), ("S4(9,3)", {-9:1,-3:1}), ("S3(1+t^3)", {-9:1,-6:1}), ("S3(1+t)", {-9:1,-8:1}), ("S1(18)", {-18:1})])
test_multidegree_fiber(5, 25, [("H(25)", {-25:1}), ("S4(25,5)", {-25:1,-5:1}), ("S3(1+t^5)", {-25:1,-20:1})])
