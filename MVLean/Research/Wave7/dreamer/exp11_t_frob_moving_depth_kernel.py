#!/usr/bin/env python3
"""Exp 11 (Wild Hypothesis #1): t-Broken Frobenius-Linear Subspaces & Bilinear Radicals
in F_p((t)) tested against H = t^{-p^k} vs S1-S4!

Tests four pure F_p-linear / bilinear moving-depth gadgets that break K^p-homogeneity via t:
  (1) A_1(y) = { u in m : y*u in wp(K) AND t*(y*u)^p in wp(K) }
      (Proves exact identity: t*(y*u)^p in wp(K) <=> y*u in O_K, i.e., A_1(y) = m^d cap R_y!)
  (2) A_2(y) = { u in m : y*u in wp(K) AND t*y*u^p in wp(K) }
      (Exact F_p-linear subspace breaking Frobenius invariance! Computes exact dim,
       valuation spectrum, and exact Stab(A_2(y)) across H vs S1-S4!)
  (3) A_3(y) = R_y cap R_{t*y} = { u in m : y*u in wp(K) AND t*y*u in wp(K) }
      (Computes exact dim, valuation spectrum, and exact Stab(A_3(y)) across H vs S1-S4!)
  (4) Moving-depth imperfect bilinear radical:
      Rad_t(y) = { u in R_y : forall v in R_y, t*y^2*u*v in wp(K) }
      and Rad_t1(y) = { u in R_y : forall v in R_y, t*y*u*v in wp(K) }!
"""

from __future__ import annotations
from typing import Dict, List, Set, Tuple
from laurent_lib import Laurent, as_pole_class, benchmarks, nullspace_mod, rank_mod


def compute_linear_subspace(
    p: int,
    L: int,
    maps: List,
) -> Tuple[List[List[int]], Dict[int, int]]:
    """Given linear maps f_i : (m / m^{L+1}) -> (pole_class dict over F_p),
    compute an exact basis of ker = {u in m/m^{L+1} : all f_i(u) in wp(K)},
    and its exact valuation spectrum (dim of ker cap m^e / ker cap m^{e+1}).
    Basis vectors correspond to u = sum_{j=1}^L c_j t^j (index j-1).
    """
    # Evaluate all maps on basis elements t^1 .. t^L
    all_rows: List[List[int]] = []
    for f in maps:
        imgs = [f(j) for j in range(1, L + 1)]
        keys = sorted({k for d in imgs for k in d})
        for k in keys:
            all_rows.append([d.get(k, 0) for d in imgs])
    if all_rows:
        basis = nullspace_mod(all_rows, L, p)
    else:
        basis = [[1 if i == j else 0 for j in range(L)] for i in range(L)]
    # Compute valuation spectrum (leading exponents of rref of basis!)
    from laurent_lib import rref_mod
    rref, pivs = rref_mod(basis, L, p)
    # Pivot col c means leading valuation is c + 1!
    val_spec = {c + 1: 1 for c in pivs}
    return rref, val_spec


def compute_stabilizer_dim_and_vals(
    p: int,
    L: int,
    subspace_basis: List[List[int]],
    full_modulus_L: int,
) -> Tuple[int, List[int]]:
    """Compute exact stabilizer Stab = { h in O / m^L : h * V subset V mod m^{full_modulus_L} }
    where V = subspace_basis + m^{full_modulus_L} (provided m^{full_modulus_L} subset V).
    We represent h = sum_{r=0}^{L-1} h_r t^r.
    Condition: for each basis vector v in subspace_basis, h * v mod m^L lies in span(subspace_basis)!
    Let P be a parity-check matrix for V (rows spanning V^perp in F_p^L).
    Then h in Stab <=> for all v in subspace_basis and all row w in P: w . (h * v) = 0!
    """
    if not subspace_basis:
        return L, list(range(L))
    # Parity check matrix P = nullspace of subspace_basis
    P = nullspace_mod(subspace_basis, L, p)
    if not P:
        return L, list(range(L))
    # Build linear constraints on h = (h_0, ..., h_{L-1})
    eqs: List[List[int]] = []
    for v in subspace_basis:
        # (h * v)_k = sum_{r=0}^{k} h_r * v_{k - r} (here v_j is coeff of t^{j+1}, so index j = deg-1;
        # h_r is coeff of t^r, so (h * v) at t^{k+1} is sum_{r=0}^k h_r * v[k - r]!)
        for w in P:
            row = [0] * L
            for r in range(L):
                acc = 0
                for k in range(r, L):
                    acc = (acc + w[k] * v[k - r]) % p
                row[r] = acc
            if any(row):
                eqs.append(row)
    from laurent_lib import rref_mod
    stab_basis = nullspace_mod(eqs, L, p) if eqs else [[1 if i == j else 0 for j in range(L)] for i in range(L)]
    _, pivs = rref_mod(stab_basis, L, p)
    # Pivot col r means leading valuation r (0 = unit, 1 = t, ...)
    return len(stab_basis), pivs


def test_subspace_family(title: str, p: int, k: int, mode: str) -> None:
    d = p ** k
    # Choose L large enough so m^{L+1} is guaranteed inside the subspace!
    # For R_y: m^{d+1} subset R_y (since v(y*u) >= 1 => in m subset wp!).
    # For t*y*u^p: v(t*y*u^p) >= 1 <=> 1 - d + p*v(u) >= 1 <=> v(u) >= d/p.
    # For R_y cap R_{t*y}: m^{d+1} subset BOTH!
    # Wait: to test stabilizer accurately on R_y / m^{d+1}, L = d suffices (since m^{d+1} subset ker ALWAYS!).
    L = d + 1
    prec = max(p * L + 2 * d + 20, 60)
    bms = benchmarks(p, k, prec)
    print(f"\n=== {title} | p={p}, k={k} (d={d}, L={L}) ===")
    h_sig = None
    for name, y in bms.items():
        if mode == "A1":
            maps = [
                lambda j, yy=y: as_pole_class(yy * Laurent.monom(p, j, 1, prec)),
                lambda j, yy=y: as_pole_class((yy * Laurent.monom(p, j, 1, prec)).frob(1).shift(1)),
            ]
        elif mode == "A2":
            maps = [
                lambda j, yy=y: as_pole_class(yy * Laurent.monom(p, j, 1, prec)),
                lambda j, yy=y: as_pole_class((yy * Laurent.monom(p, j * p, 1, prec)).shift(1)),
            ]
        elif mode == "A3":
            maps = [
                lambda j, yy=y: as_pole_class(yy * Laurent.monom(p, j, 1, prec)),
                lambda j, yy=y: as_pole_class((yy * Laurent.monom(p, j, 1, prec)).shift(1)),
            ]
        elif mode == "A2_t2":
            # Double t-broken: y*u in wp /\ t*y*u^p in wp /\ t^2*y*u^p in wp (for p >= 3)
            maps = [
                lambda j, yy=y: as_pole_class(yy * Laurent.monom(p, j, 1, prec)),
                lambda j, yy=y: as_pole_class((yy * Laurent.monom(p, j * p, 1, prec)).shift(1)),
                lambda j, yy=y: as_pole_class((yy * Laurent.monom(p, j * p, 1, prec)).shift(2)),
            ]
        else:
            raise ValueError(mode)
        basis, vspec = compute_linear_subspace(p, L, maps)
        stab_dim, stab_vals = compute_stabilizer_dim_and_vals(p, L, basis, L)
        sig = (len(basis), sorted(vspec.keys()), stab_dim, stab_vals)
        if name == "H":
            h_sig = sig
        tag = "IDENTICAL to H" if sig == h_sig else "DIFFERS from H!"
        # Print concise summary (missing valuations from 1..L)
        miss_v = [e for e in range(1, L + 1) if e not in vspec]
        miss_stab = [e for e in range(L) if e not in stab_vals]
        print(
            f"  {name:10s}: dim={len(basis):2d}/{L}, miss_vals={miss_v[:8]} | "
            f"stab_dim={stab_dim:2d}/{L}, stab_miss={miss_stab[:8]} | {tag}"
        )


def test_bilinear_t_radical(p: int, k: int, power_y: int) -> None:
    """Compute exact bilinear radical:
      Rad = { u in R_y : forall v in R_y, t * y^{power_y} * u * v in wp(K) }!
    Note: for power_y = 2, v(t * y^2 * u * v) = 1 - 2d + v(u) + v(v), so for v(u) >= 2d it is always in m!
    For power_y = 1, v(t * y * u * v) = 1 - d + v(u) + v(v), so for v(u) >= d it is always in m!
    """
    d = p ** k
    L = 2 * d if power_y == 2 else d
    prec = max(4 * d + 20, 60)
    bms = benchmarks(p, k, prec)
    print(f"\n=== Bilinear t-Radical Rad_{{t*y^{power_y}}}(y) on R_y | p={p}, k={k} (d={d}, L={L}) ===")
    h_sig = None
    for name, y in bms.items():
        # First compute basis of R_y mod m^{L+1}
        ry_basis, _ = compute_linear_subspace(
            p, L, [lambda j, yy=y: as_pole_class(yy * Laurent.monom(p, j, 1, prec))]
        )
        # Convert each basis vector to Laurent
        ry_laur = [Laurent(p, {j + 1: c for j, c in enumerate(vec) if c}, prec) for vec in ry_basis]
        ypow = y.pow_int(power_y).shift(1)  # t * y^{power_y}
        # Find u = sum a_i * ry_laur[i] such that for ALL j, ypow * u * ry_laur[j] in wp(K)!
        n_ry = len(ry_laur)
        eq_rows: List[List[int]] = []
        for j in range(n_ry):
            vj = ry_laur[j]
            imgs = [as_pole_class(ypow * ry_laur[i] * vj) for i in range(n_ry)]
            keys = sorted({kk for dd in imgs for kk in dd})
            for kk in keys:
                row = [dd.get(kk, 0) for dd in imgs]
                if any(row):
                    eq_rows.append(row)
        rad_coords = nullspace_mod(eq_rows, n_ry, p) if eq_rows else [[1 if a == b else 0 for b in range(n_ry)] for a in range(n_ry)]
        # Map back to m/m^{L+1} vectors
        rad_vecs: List[List[int]] = []
        for coords in rad_coords:
            v = [0] * L
            for i, c in enumerate(coords):
                if c:
                    for col in range(L):
                        v[col] = (v[col] + c * ry_basis[i][col]) % p
            rad_vecs.append(v)
        from laurent_lib import rref_mod
        rref, pivs = rref_mod(rad_vecs, L, p)
        val_list = [c + 1 for c in pivs]
        min_v = val_list[0] if val_list else None
        # Check if Rad is a PURE VALUATION IDEAL m^r!
        is_ideal = (val_list == list(range(min_v, L + 1))) if min_v is not None else True
        stab_dim, stab_vals = compute_stabilizer_dim_and_vals(p, L, rref, L)
        sig = (len(rref), val_list, stab_dim, stab_vals)
        if name == "H":
            h_sig = sig
        tag = "IDENTICAL to H" if sig == h_sig else "DIFFERS from H!"
        miss_v = [e for e in range(1, L + 1) if e not in val_list]
        miss_stab = [e for e in range(L) if e not in stab_vals]
        print(
            f"  {name:10s}: dim(Rad)={len(rref):2d}/{n_ry:2d}, min_v={min_v}, pure_ideal={str(is_ideal):5s}, "
            f"stab_dim={stab_dim:2d}/{L}, stab_miss={miss_stab[:6]} | {tag}"
        )


def main() -> None:
    print("Exp 11: t-Broken Frobenius-Linear Subspaces & Moving-Depth Bilinear Radicals in F_p((t))")
    # 1. Verify A1(y) = m^d cap R_y
    test_subspace_family("A1: y*u in wp /\\ t*(y*u)^p in wp", 2, 2, "A1")
    test_subspace_family("A1: y*u in wp /\\ t*(y*u)^p in wp", 3, 1, "A1")

    # 2. A2: y*u in wp /\ t*y*u^p in wp across p=2 (k=2,3,4) and p=3 (k=1,2)
    test_subspace_family("A2: y*u in wp /\\ t*y*u^p in wp", 2, 2, "A2")
    test_subspace_family("A2: y*u in wp /\\ t*y*u^p in wp", 2, 3, "A2")
    test_subspace_family("A2: y*u in wp /\\ t*y*u^p in wp", 2, 4, "A2")
    test_subspace_family("A2: y*u in wp /\\ t*y*u^p in wp", 3, 1, "A2")
    test_subspace_family("A2: y*u in wp /\\ t*y*u^p in wp", 3, 2, "A2")

    # 3. A3: R_y cap R_{t*y} across p=2 (k=2,3) and p=3 (k=1,2)
    test_subspace_family("A3: R_y cap R_{t*y}", 2, 2, "A3")
    test_subspace_family("A3: R_y cap R_{t*y}", 2, 3, "A3")
    test_subspace_family("A3: R_y cap R_{t*y}", 3, 2, "A3")

    # 4. Moving-depth bilinear radicals Rad_{t*y}(y) and Rad_{t*y^2}(y) on R_y!
    test_bilinear_t_radical(2, 2, power_y=1)
    test_bilinear_t_radical(2, 3, power_y=1)
    test_bilinear_t_radical(2, 2, power_y=2)
    test_bilinear_t_radical(2, 3, power_y=2)
    test_bilinear_t_radical(3, 1, power_y=2)
    test_bilinear_t_radical(3, 2, power_y=2)


if __name__ == "__main__":
    main()
