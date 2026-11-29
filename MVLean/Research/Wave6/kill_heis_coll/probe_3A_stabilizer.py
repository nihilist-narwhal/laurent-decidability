#!/usr/bin/env python3
"""
Probe 3A: Exact computation of RHeis1(y), Stab(RHeis1(y)), Z_y, wp(Z_y),
and inter-scale transporter T(y) = {h in O : h * RHeis1(y) <= RHeis1(y^p)}
over F_p((t)) for H = t^{-p^k}, S4 = t^{-p^k} + t^{-p^{k-1}} (odd p),
and char-2 proper S4 variants.
"""

def gf_rref(mat, p):
    M = [[x % p for x in row] for row in mat]
    rows = len(M)
    if rows == 0:
        return [], []
    cols = len(M[0])
    pivots = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                factor = M[i][c]
                M[i] = [(M[i][j] - factor * M[r][j]) % p for j in range(cols)]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return M[:r], pivots

def nullspace(mat, nvars, p):
    rref, pivots = gf_rref(mat, p)
    piv_set = set(pivots)
    free = [c for c in range(nvars) if c not in piv_set]
    basis = []
    for f in free:
        vec = [0] * nvars
        vec[f] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-rref[row_idx][f]) % p
        basis.append(vec)
    return basis

def as_invariants(coeffs_dict, p):
    inv = {}
    for e, v in coeffs_dict.items():
        v %= p
        if v == 0 or e > 0:
            continue
        if e == 0:
            inv[0] = (inv.get(0, 0) + v) % p
        else:
            k = e
            while k % p == 0:
                k //= p
            inv[k] = (inv.get(k, 0) + v) % p
    return {k: v for k, v in inv.items() if v != 0}

def invert_unit_poly(u_poly, deg_max, p):
    inv_u = {0: pow(u_poly[0] % p, p - 2, p)}
    for n in range(1, deg_max + 1):
        s = 0
        for k, vk in u_poly.items():
            if k > 0 and n - k >= 0:
                s = (s + vk * inv_u.get(n - k, 0)) % p
        inv_u[n] = (-s * inv_u[0]) % p
    return {n: v for n, v in inv_u.items() if v != 0}

def compute_RHeis1_mod(y_dict, d, N_mod, p):
    """
    Compute RHeis1(y) mod m^{N_mod+1}, assuming N_mod >= 2*d.
    Returns (rref, pivots) on coordinates t^1 .. t^{N_mod}.
    Also returns wp(Z_y) mod m^{N_mod - d + 1} on coordinates t^{1-d} .. t^{N_mod - d}.
    """
    assert N_mod >= 2 * d
    # u in m, u*y has order >= 1 - d. So z1 has order >= -floor((d-1)/p).
    # We need wp(z1) up to t^{N_mod - d}, so z1 ranges up to t^{N_mod - d}.
    m0 = (d - 1) // p
    z_max = N_mod - d
    z_exps = list(range(-m0, z_max + 1))
    rays = set()
    for j in z_exps:
        for ey in y_dict:
            e = j + ey
            if e == 0:
                rays.add(0)
            elif e < 0:
                k = e
                while k % p == 0:
                    k //= p
                rays.add(k)
    ray_list = sorted(rays)
    ray_idx = {r: idx for idx, r in enumerate(ray_list)}
    mat = [[0] * len(z_exps) for _ in range(len(ray_list))]
    for ci, j in enumerate(z_exps):
        prod = {}
        for ey, vy in y_dict.items():
            prod[j + ey] = (prod.get(j + ey, 0) + vy) % p
        inv = as_invariants(prod, p)
        for r, val in inv.items():
            mat[ray_idx[r]][ci] = val
    z_basis = nullspace(mat, len(z_exps), p)

    u_poly = {e + d: v % p for e, v in y_dict.items()}
    inv_u = invert_unit_poly(u_poly, N_mod, p)
    y_inv = {n + d: v for n, v in inv_u.items()}

    u_vecs = []
    wpz_vecs = []
    wpz_lo = 1 - d
    wpz_len = z_max - wpz_lo + 1
    for zv in z_basis:
        wpz = {}
        for ci, j in enumerate(z_exps):
            val = zv[ci] % p
            if val == 0:
                continue
            if p * j <= z_max:
                wpz[p * j] = (wpz.get(p * j, 0) + val) % p
            if j <= z_max:
                wpz[j] = (wpz.get(j, 0) - val) % p
        wvec = [0] * wpz_len
        for e1, v1 in wpz.items():
            if wpz_lo <= e1 <= z_max and v1 != 0:
                wvec[e1 - wpz_lo] = v1 % p
        wpz_vecs.append(wvec)

        u_vec = [0] * N_mod
        for e1, v1 in wpz.items():
            if v1 == 0:
                continue
            for e2, v2 in y_inv.items():
                e = e1 + e2
                if 1 <= e <= N_mod:
                    u_vec[e - 1] = (u_vec[e - 1] + v1 * v2) % p
        u_vecs.append(u_vec)
    rref_u, piv_u = gf_rref(u_vecs, p)
    rref_w, piv_w = gf_rref(wpz_vecs, p)
    return rref_u, piv_u, rref_w, piv_w, z_basis, z_exps

def compute_transporter(rref_src, N_src, rref_dst, N_dst, p):
    """
    Compute T = {h in O : h * S_src <= S_dst} mod m^{N_dst},
    where S_src >= m^{N_src+1} and S_dst >= m^{N_dst+1}.
    Note: for h in O, h * m^{N_src+1} <= m^{N_src+1}. If N_src < N_dst,
    we must lift S_src to mod m^{N_dst+1} by adding basis vectors t^{N_src+1}..t^{N_dst}!
    """
    n = N_dst
    src_lifted = []
    for row in rref_src:
        src_lifted.append(row + [0] * (n - len(row)))
    for e in range(N_src + 1, n + 1):
        v = [0] * n
        v[e - 1] = 1
        src_lifted.append(v)

    H_chk = nullspace(rref_dst, n, p)
    eqs = []
    for u in src_lifted:
        for chk in H_chk:
            row = [0] * n
            for i in range(n):
                s = 0
                for j in range(1, n + 1):
                    e = i + j
                    if e <= n:
                        s = (s + chk[e - 1] * u[j - 1]) % p
                row[i] = s
            if any(row):
                eqs.append(row)
    t_basis = nullspace(eqs, n, p)
    return gf_rref(t_basis, p)

def frob_poly(y_dict, p):
    return {p * e: v % p for e, v in y_dict.items() if v % p != 0}

def format_basis(rref, offset, max_show=10):
    out = []
    for row in rref[:max_show]:
        terms = []
        for idx, v in enumerate(row):
            if v != 0:
                e = idx + offset
                terms.append(f"{v}*t^{e}" if v != 1 else f"t^{e}")
        out.append(" + ".join(terms) if terms else "0")
    return out

def main():
    print("=== PART 1: ODD PRIMES H = t^{-p^k} vs S4 = t^{-p^k} + t^{-p^{k-1}} ===")
    for p, ks in [(3, [1, 2, 3]), (5, [1, 2])]:
        for k in ks:
            d = p ** k
            yH = {-d: 1}
            yS4 = {-d: 1, -(p ** (k - 1)): 1}
            rH, pH, wH, pwH, _, _ = compute_RHeis1_mod(yH, d, 2 * d, p)
            rS4, pS4, wS4, pwS4, _, _ = compute_RHeis1_mod(yS4, d, 2 * d, p)
            sH, spH = compute_transporter(rH, 2 * d, rH, 2 * d, p)
            sS4, spS4 = compute_transporter(rS4, 2 * d, rS4, 2 * d, p)
            print(f"\np={p}, k={k}, d={d}:")
            print(f"  wp(Z_H) == wp(Z_S4)? {wH == wS4} (dims {len(wH)}, {len(wS4)})")
            print(f"  RHeis1(H) == RHeis1(S4)? {rH == rS4} (dims {len(rH)}, {len(rS4)})")
            print(f"  Stab(H) == Stab(S4)? {sH == sS4} (dims {len(sH)}, {len(sS4)})")
            print(f"  Stab(H) missing exps in [0..{2*d-1}]:", [i for i in range(2*d) if i not in spH])
            print(f"  Stab(S4) missing exps in [0..{2*d-1}]:", [i for i in range(2*d) if i not in spS4])
            # Check exact cutoff of Stab(H)
            min_tail = min((i for i in range(1, 2*d) if i in spH), default=2*d)
            print(f"  Stab(H) first non-const pivot: {min_tail}, basis head: {format_basis(sH, 0, 5)}")
            if sH != sS4:
                print(f"  DIFF Stab(S4) basis head: {format_basis(sS4, 0, 5)}")
            # Check RHeis1(H) vs RHeis1(S4) minimal exps
            print(f"  RHeis1(H) pivots (1-based): {[x+1 for x in pH[:10]]} ... (total {len(pH)})")
            print(f"  wp(Z_H) pivots (shifted): {[x + 1 - d for x in pwH[:10]]}")
            print(f"  wp(Z_S4) pivots (shifted): {[x + 1 - d for x in pwS4[:10]]}")

    print("\n=== PART 2: INTER-SCALE TRANSPORTER T(y) = {h in O : h * RHeis1(y) <= RHeis1(y^p)} ===")
    for p, ks in [(3, [1, 2]), (5, [1])]:
        for k in ks:
            d = p ** k
            dp = p * d
            yH = {-d: 1}
            yS4 = {-d: 1, -(p ** (k - 1)): 1}
            yHp = frob_poly(yH, p)
            yS4p = frob_poly(yS4, p)
            rH, _, _, _, _, _ = compute_RHeis1_mod(yH, d, 2 * d, p)
            rHp, _, _, _, _, _ = compute_RHeis1_mod(yHp, dp, 2 * dp, p)
            rS4, _, _, _, _, _ = compute_RHeis1_mod(yS4, d, 2 * d, p)
            rS4p, _, _, _, _, _ = compute_RHeis1_mod(yS4p, dp, 2 * dp, p)
            tH, tpH = compute_transporter(rH, 2 * d, rHp, 2 * dp, p)
            tS4, tpS4 = compute_transporter(rS4, 2 * d, rS4p, 2 * dp, p)
            print(f"\np={p}, k={k}, d={d} -> dp={dp}:")
            print(f"  T(H) == T(S4)? {tH == tS4} (dims {len(tH)}, {len(tS4)})")
            print(f"  T(H) missing exps in [0..{2*dp-1}]: {[i for i in range(2*dp) if i not in tpH]}")
            print(f"  T(S4) missing exps in [0..{2*dp-1}]: {[i for i in range(2*dp) if i not in tpS4]}")
            # Also check reverse transporter {h in O : h * RHeis1(y^p) <= RHeis1(y)}!
            rtH, rtpH = compute_transporter(rHp, 2 * dp, rH, 2 * d, p)
            rtS4, rtpS4 = compute_transporter(rS4p, 2 * dp, rS4, 2 * d, p)
            print(f"  RevT(H) == RevT(S4)? {rtH == rtS4} (dims {len(rtH)}, {len(rtS4)})")

    print("\n=== PART 3: CHARACTERISTIC 2 PROPER S4 BENCHMARK ===")
    p = 2
    for k in [2, 3, 4]:
        d = 2 ** k
        yH = {-d: 1}
        # Note: (t^{-2}+t^{-1})^{2^{k-1}} = t^{-2^k} + t^{-2^{k-1}} IS in wp(K)!
        # Proper char-2 S4 spoofs NOT in wp(K):
        # S4a: (t^{-4} + t^{-2} + t^{-1})^{2^{k-2}} = t^{-2^k} + t^{-2^{k-1}} + t^{-2^{k-2}} (has 3 terms -> ray sum = 1 mod 2!)
        # S4b: (t^{-4} + t^{-1})^{2^{k-2}} = t^{-2^k} + t^{-2^{k-2}} -> wait, ray sum = 1+1 = 0 mod 2! THAT IS IN wp(K) too!
        # Let's check AS-invariant of S4a, S4b, and S4c = (t^{-4} + t^{-3})^{2^{k-2}} (2-ray spoof!)
        candidates = {
            "H: t^{-2^k}": yH,
            "S4_3term: (t^{-4}+t^{-2}+t^{-1})^{2^{k-2}}": {-d: 1, -(d//2): 1, -(d//4): 1},
            "S4_tworay: (t^{-4}+t^{-3})^{2^{k-2}}": {-d: 1, -(3*(d//4)): 1},
            "S4_wp: (t^{-2}+t^{-1})^{2^{k-1}} [IN wp!]": {-d: 1, -(d//2): 1},
            "S2: (t^{-1}+wp(t^{-2}))^{2^{k-2}}": {-d: 1, -(d//2): 1, -(d//4): 1}, # same as S4_3term!
            "S4_5: (t^{-8}+t^{-4}+t^{-1})^{2^{k-3}}": {-d: 1, -(d//2): 1, -(d//8): 1} if k >= 3 else None,
        }
        rH, pH, wH, pwH, _, _ = compute_RHeis1_mod(yH, d, 2 * d, p)
        sH, spH = compute_transporter(rH, 2 * d, rH, 2 * d, p)
        print(f"\np=2, k={k}, d={d}: Stab(H) missing exps: {[i for i in range(2*d) if i not in spH]}")
        print(f"  RHeis1(H) pivots (1-based): {[x+1 for x in pH]}")
        for name, yd in candidates.items():
            if yd is None or name.startswith("H:"):
                continue
            rC, pC, wC, pwC, _, _ = compute_RHeis1_mod(yd, d, 2 * d, p)
            sC, spC = compute_transporter(rC, 2 * d, rC, 2 * d, p)
            print(f"  {name}: AS_inv={as_invariants(yd, 2)} | wpZ==H? {wC==wH} | RHeis1==H? {rC==rH} | Stab==H? {sC==sH} | Stab missing: {[i for i in range(2*d) if i not in spC]}")

if __name__ == "__main__":
    main()
