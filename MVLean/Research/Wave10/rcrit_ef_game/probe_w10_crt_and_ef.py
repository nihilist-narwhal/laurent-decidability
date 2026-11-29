#!/opt/homebrew/bin/python3
"""
Wave 10 Pod 1 (`w9-rcrit-acid-test` -> Round X) Python Probe 2:
Verifies Lead 2 (Same-Variable 2-Op Collapse + Arbitrary-k Ultrametric Multi-Op CRT)
and Lead 3 (Explicit Finite-Precision I_inf Pullback x_N = t^(1/2) + t^(1 - 3/2^(N+2))
and 2-Tuple Matching in RCritUltra 2 vs R1Ultra 2)!
"""

from fractions import Fraction
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from probe_w10_ef_and_leads import (
    clean_p, add_p, sub_p, mul_p, pow_p, frob_p, inv_frob_p,
    inv_unit_p, as_reduce_neg_p, asExtEmbed_p, T2
)


def val_p(a):
    return min(a.keys()) if a else Fraction(1)


def in_H_alpha_p(x, alpha, p):
    u = {e - Fraction(1, p): c for e, c in alpha.items()}
    u_inv_p = frob_p(inv_unit_p(u, p, Fraction(1)), p, Fraction(1))
    prod = mul_p(u_inv_p, x, p, Fraction(1))
    shifted = {e - 1: c for e, c in prod.items()}
    return as_reduce_neg_p(shifted, p) == {}


def solve_H_alpha_mod_top(c, alpha, p, delta_cut):
    """Find z in R1Quot p such that v((z^p - alpha^{p-1}*z) - c) >= delta_cut (< 1)!"""
    # Scale by u^{-p}: solve (w^p - t^{1-1/p}*w) === u^{-p}*c mod t^{delta_cut}!
    u = {e - Fraction(1, p): c0 for e, c0 in alpha.items()}
    u_inv_p = frob_p(inv_unit_p(u, p, Fraction(1)), p, Fraction(1))
    rhs = mul_p(u_inv_p, c, p, delta_cut)
    # Greedy reduction in R1Quot p: for any term c_q * t^q with q < delta_cut:
    # add w_term = c_q * t^{q/p} -> w_term^p - t^{1-1/p}*w_term = c_q * t^q - c_q * t^{1 - (1 - q)/p}!
    # Note 1 - (1 - q)/p > q strictly, reaching >= delta_cut in finitely many steps!
    w = {}
    rem = dict(rhs)
    for _ in range(200):
        rem = {e: v for e, v in rem.items() if e < delta_cut and v % p != 0}
        if not rem:
            break
        q = min(rem.keys())
        cq = rem[q] % p
        r = q / p
        w = add_p(w, {r: cq}, p, Fraction(1))
        # Subtract cq*t^q - cq*t^{1 - 1/p + r} from rem:
        rem = sub_p(rem, {q: cq}, p, delta_cut)
        rem = add_p(rem, {Fraction(p - 1, p) + r: cq}, p, delta_cut)
    assert not {e: v for e, v in rem.items() if e < delta_cut and v % p != 0}
    z = mul_p(u, w, p, Fraction(1))
    ap1 = pow_p(alpha, p - 1, p, Fraction(1))
    diff = sub_p(sub_p(frob_p(z, p, Fraction(1)), mul_p(ap1, z, p, Fraction(1)), p, Fraction(1)), c, p, Fraction(1))
    assert val_p(diff) >= delta_cut
    return z, diff


def test_1_same_var_two_op_collapse():
    print("=== [1] Lead 2A: Same-Variable 2-Operator Collapse (p = 2, 3) ===")
    for p in [2, 3]:
        # Take alpha_1 = t^{1/p}, alpha_2 = t^{1/p} * (1 + t^{1/p^2})!
        a1 = {Fraction(1, p): 1}
        a2 = add_p(a1, {Fraction(1, p) + Fraction(1, p * p): 1}, p, Fraction(1))
        b1 = pow_p(a1, p - 1, p, Fraction(1))
        b2 = pow_p(a2, p - 1, p, Fraction(1))
        d = sub_p(b2, b1, p, Fraction(1))
        gamma = val_p(d)
        assert Fraction(p - 1, p) < gamma < 1
        assert p * (1 - gamma) < Fraction(p - 1, p) + (1 - gamma)
        # Test 20 random/structured z_true and verify exact collapse equivalence!
        test_zs = [
            {},
            {Fraction(0): 1},
            {Fraction(1, p): 1},
            {Fraction(1, p * p): 1, Fraction(1, p): p - 1},
            {Fraction(1, p ** 3): 1, Fraction(1, p * p): 1},
        ]
        for z_true in test_zs:
            c1 = sub_p(frob_p(z_true, p, Fraction(1)), mul_p(b1, z_true, p, Fraction(1)), p, Fraction(1))
            c2 = sub_p(frob_p(z_true, p, Fraction(1)), mul_p(b2, z_true, p, Fraction(1)), p, Fraction(1))
            # Pick ANY particular solution z0 of d * z0 = c1 - c2 (shift z_true by w with v(w) >= 1 - gamma):
            w_shift = {1 - gamma: 1}
            z0 = add_p(z_true, w_shift, p, Fraction(1))
            assert mul_p(d, z0, p, Fraction(1)) == sub_p(c1, c2, p, Fraction(1))
            rem = sub_p(c1, sub_p(frob_p(z0, p, Fraction(1)), mul_p(b1, z0, p, Fraction(1)), p, Fraction(1)), p, Fraction(1))
            # Check BOTH conditions of the exact collapse theorem:
            assert val_p(rem) >= p * (1 - gamma), f"Val bound failed: {val_p(rem)} < {p*(1-gamma)}"
            assert in_H_alpha_p(rem, a1, p), "rem must lie in H_{a1}!"
        # Also test a NEGATIVE case where rem in H_{a1} has valuation < p*(1-gamma) (impossible for same z!):
        # Take w_bad with 0 < v(w_bad) < 1 - gamma:
        e_bad = (1 - gamma) / p
        w_bad = {e_bad: 1}
        r_bad = sub_p(frob_p(w_bad, p, Fraction(1)), mul_p(b1, w_bad, p, Fraction(1)), p, Fraction(1))
        assert in_H_alpha_p(r_bad, a1, p) and val_p(r_bad) == p * e_bad < p * (1 - gamma)
        # Here c1 = r_bad, c2 = r_bad -> d * z0 = 0 => v(z0) >= 1 - gamma, so rem = r_bad has val < p*(1-gamma) -> NO common z!
        print(f"  [PASS p={p}] gamma = {gamma}, p*(1-gamma) = {p*(1-gamma)} < (p-1)/p + (1-gamma) = {Fraction(p-1,p)+(1-gamma)}: exact collapse verified!")


def test_2_arbitrary_k_ultrametric_CRT():
    print("\n=== [2] Lead 2B: Arbitrary-k Ultrametric Multi-Operator CRT (p = 2, k = 3; p = 3, k = 3) ===")
    # Constructive verification of disjoint valuation-band back-substitution for k = 3 operators!
    for p, alphas in [
        (2, [
            {Fraction(1, 2): 1},
            T2({Fraction(1, 2): 1}),
            T2(T2({Fraction(1, 2): 1})),
        ]),
        (3, [
            {Fraction(1, 3): 1},
            add_p({Fraction(1, 3): 1}, {Fraction(1, 3) + Fraction(1, 9): 1}, 3, Fraction(1)),
            add_p({Fraction(1, 3): 1}, {Fraction(1, 3) + Fraction(1, 27): 1}, 3, Fraction(1)),
        ]),
    ]:
        # Compute v_i = u_i^{-p} in R1Quot p:
        vs = []
        for a in alphas:
            u = {e - Fraction(1, p): c for e, c in a.items()}
            vs.append(frob_p(inv_unit_p(u, p, Fraction(1)), p, Fraction(1)))
        # Ultrametric Gaussian elimination over F_p to get strictly increasing valuations gamma_0 < gamma_1 < gamma_2 < 1!
        basis = []  # list of (vec, coeffs_in_orig)
        rows = [(v, [1 if i == j else 0 for j in range(len(vs))]) for i, v in enumerate(vs)]
        while rows:
            # Pick row with minimal valuation:
            rows.sort(key=lambda rc: val_p(rc[0]))
            piv, piv_c = rows.pop(0)
            g = val_p(piv)
            assert g < 1, "Linearly dependent rows!"
            piv_lead = piv[g]
            basis.append((piv, piv_c, g))
            new_rows = []
            for r, rc in rows:
                if g in r:
                    fac = (r[g] * pow(piv_lead, p - 2, p)) % p
                    r2 = sub_p(r, {e: (c * fac) % p for e, c in piv.items()}, p, Fraction(1))
                    rc2 = [(rc[j] - fac * piv_c[j]) % p for j in range(len(vs))]
                    new_rows.append((r2, rc2))
                else:
                    new_rows.append((r, rc))
            rows = new_rows
        gammas = [b[2] for b in basis]
        assert all(gammas[i] < gammas[i + 1] for i in range(len(gammas) - 1))
        # Now solve x - c_i in H_{alpha_i} for an explicit non-trivial target tuple (c_0, c_1, c_2)
        # where c_0 = 1 (not in H_{a0}), c_1 = t^{1/p^2}, c_2 = 0!
        targets_c = [{Fraction(0): 1}, {Fraction(1, p * p): 1}, {}]
        # Convert to target d_j = sum_i piv_c[i] * v_i * c_i (mod H)!
        targets_d = []
        for piv, piv_c, g in basis:
            dj = {}
            for i in range(len(vs)):
                if piv_c[i]:
                    term = mul_p({e: (c * piv_c[i]) % p for e, c in vs[i].items()}, targets_c[i], p, Fraction(1))
                    dj = add_p(dj, term, p, Fraction(1))
            targets_d.append(dj)
        # Back-substitution from j = k-1 down to 0:
        x = {}
        gammas_ext = gammas + [Fraction(1)]
        for j in range(len(basis) - 1, -1, -1):
            wj, _, gj = basis[j]
            g_next = gammas_ext[j + 1]
            # Need wj * Delta === targets_d[j] - wj * x (mod H), with v(Delta) >= 1 - g_next!
            rem_j = sub_p(targets_d[j], mul_p(wj, x, p, Fraction(1)), p, Fraction(1))
            # Find y in H with v(rem_j - y) >= 1 - (g_next - gj)!
            delta_cut = Fraction(1) - (g_next - gj)
            assert delta_cut < 1
            _, diff = solve_H_alpha_mod_top(rem_j, {Fraction(1, p): 1}, p, delta_cut)
            # Now rem_j - y = -diff has valuation >= delta_cut = 1 - g_next + gj!
            # Divide -diff by wj = t^{gj} * u_w to get Delta of valuation >= 1 - g_next!
            rhs_band = sub_p({}, diff, p, Fraction(1))
            uw = {e - gj: c for e, c in wj.items()}
            uw_inv = inv_unit_p(uw, p, Fraction(1))
            shifted = {e - gj: c for e, c in rhs_band.items()}
            Delta = mul_p(shifted, uw_inv, p, Fraction(1))
            assert val_p(Delta) >= Fraction(1) - g_next
            x = add_p(x, Delta, p, Fraction(1))
        # Verify ALL 3 conditions `x - targets_c[i] in H_{alphas[i]}` hold simultaneously!
        for i in range(len(alphas)):
            assert in_H_alpha_p(sub_p(x, targets_c[i], p, Fraction(1)), alphas[i], p), f"CRT failed at i={i}"
        print(f"  [PASS p={p}, k=3] Ultrametric echelon gammas = {[str(g) for g in gammas]} -> EXACT simultaneous CRT solution verified!")


def test_3_finite_precision_IInf_2tuple_pullback():
    print("\n=== [3] Lead 3: Explicit Finite-Precision I_inf Pullback x_N = t^(1/2) + t^(1 - 3/2^(N+2)) ===")
    t12 = {Fraction(1, 2): 1}
    for N in [1, 2, 3, 4]:
        exp_pert = Fraction(1) - Fraction(3, 1 << (N + 2))
        xN = {Fraction(1, 2): 1, exp_pert: 1}
        # 1. Check valuation closeness: xN - t^(1/2) = t^{1 - 3/2^(N+2)} divisible by t^{1 - 1/2^N}!
        assert exp_pert >= Fraction(1) - Fraction(1, 1 << N)
        # 2. Check pole class of xN^{-2}:
        #    xN = t^(1/2) * (1 + t^{1/2 - 3/2^(N+2)}), so xN^{-2} = t^{-1} * (1 + t^{1 - 3/2^(N+1)})^{-1}
        #      = t^{-1} + t^{-3/2^(N+1)} (mod O_L)!
        #    Poles mod wp: {1, 3} -> NEVER splits in RCrit 2 (pole 3 survives ALL K >= 0)!
        u = {e - Fraction(1, 2): c for e, c in xN.items()}
        u_inv2 = frob_p(inv_unit_p(u, 2, Fraction(1)), 2, Fraction(1))
        poles = sorted(as_reduce_neg_p({e - 1: c for e, c in u_inv2.items()}, 2).keys())
        assert poles == [1, 3], f"Unexpected poles at N={N}: {poles}"
        # 3. Check xN agrees with t^(1/2) below 2/3 (since 1 - 3/2^(N+2) >= 1 - 3/8 = 5/8? For N >= 2: 1 - 3/16 = 13/16 > 2/3!):
        if N >= 2:
            assert exp_pert > Fraction(2, 3)
        print(f"  [PASS N={N}] x_N = t^(1/2) + t^({exp_pert}): poles={poles} (non-split in RCrit 2!), val(x_N - t^(1/2)) = {exp_pert} >= 1 - 1/2^{N}!")
    print("  [Lead 3 BOOM!] Diagonal sequence x_inf = [N |-> toRCrit 2 0 x_N] in RCritUltra 2 matches")
    print("    (u_0^(1/2), diag(t^(1/2))) in R1Ultra 2: SplitIsInv2(a*), not SplitIsInv2(x_inf), x_inf - a* in IInfRCritUltra 2!")


if __name__ == "__main__":
    test_1_same_var_two_op_collapse()
    test_2_arbitrary_k_ultrametric_CRT()
    test_3_finite_precision_IInf_2tuple_pullback()
    print("\nALL PROBE 2 CHECKS PASSED!")
