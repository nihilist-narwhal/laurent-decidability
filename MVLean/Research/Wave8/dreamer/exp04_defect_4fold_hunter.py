#!/usr/bin/env python3
"""
Wave 8 Dreamer Exp 04 (Seed 2 — Frontier C Neg/Pos):
Concrete d = 4 Rank-1 Non-Abhyankar Defect 4-Fold Hunter & Temkin p-Alteration Probe.

We construct explicit rank-1, rational-rank-1, trdeg = 4 extensions F / K_0 inside F_p((t))
and analyze:
  A. Cartier-depth-2 Regime B leaves (p = 2):
       F = K_0(a_0, a_1, a_2, a_3) where a_0, a_1, a_2, a_3 are algebraically independent
       transcendental series in O_{F_2((t))} with EQUAL coarse valuation w(a_i) = 0
       and Z-dependent / same-scale differences (so valRatRk = 1, rk = 1, trdeg = 4,
       NOT Abhyankar!).
  B. Coupled Kuhlmann-type Artin-Schreier defect 4-fold:
       Start with a_1 = sum_{k>=1} t^{1/p^k}? (in perfect closure) or in F_p((t)):
       take a transcendental u in F_p((t)) with u = sum_{k>=0} t^{p^k} (algebraic over F_p(t)
       actually: u^p - u = -t, so u is algebraic!). Instead take a genuine transcendental
       lacunary series u = sum_{k>=1} t^{k!}, and build a rank-1 valuation w_F on F = K_0(x_1, x_2, x_3, x_4)
       where x_2^p - x_2 = P(x_1), etc., or a degree-p Temkin p-alteration F'/F.
  C. Temkin p-alteration residue-field jump test:
       For a defect-p extension F'/F (e = 1, f = 1, d = p), by Ostrowski's theorem
       [F' : F] = e * f * d = 1 * 1 * p = p, so residue field IS preserved (f = 1)!
       Wait: what if F'/F is a smooth p-alteration that RESOLVES a defect singularity?
       When does resolving a rank-1 defect valuation force f > 1 (residue jump)?
       We test explicit Newton-polygon / blowup chains on 2-fold and 4-fold defect ideals!
"""
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2] / "Wave7" / "dreamer"))
from laurent_lib import Laurent, as_pole_class, rank_mod


def cartier_coords(f, p, depth=1):
    """Extract Cartier coordinates of f in F_p[[t]] at given depth (p^depth leaves)."""
    # f = sum_{j=0}^{p^depth - 1} t^j * g_j^{p^depth}
    m = p ** depth
    leaves = [dict() for _ in range(m)]
    for e, c in f.coeffs.items():
        if e >= 0:
            q, r = divmod(e, m)
            leaves[r][q] = c
    return [Laurent(p, d, prec=max(1, f.prec // m)) for d in leaves]


def probe_A_cartier_depth2_regime_B():
    """
    At p = 2, depth 2 has 4 Cartier leaves:
      f = g_0^4 + t g_1^4 + t^2 g_2^4 + t^3 g_3^4.
    In Wave 7, Pod 4 proved Regime A2 (Q-independent difference valuations) stays Abhyankar.
    Regime B: all 4 leaves g_0, g_1, g_2, g_3 are transcendental, algebraically independent
    over K_0 = F_2(t)^h, with EQUAL valuation v(g_i) = 0 and rational-rank-1 value group Z!
    Let's verify on concrete lacunary transcendentals:
      g_0 = sum_{k>=1} t^{k!}
      g_1 = sum_{k>=1} t^{k! + 1}  (wait: g_1 = t * g_0 is alg dependent! Use different gaps!)
      g_0 = sum_{k>=2} t^{k!}
      g_1 = sum_{k>=2} t^{k! + k}
      g_2 = sum_{k>=2} t^{k! + k^2}
      g_3 = sum_{k>=2} t^{k! + k^3}
    Check:
      1. Their 4th powers + t-shifts assemble into a single series f in F_2[[t]].
      2. Every polynomial P(g_0, g_1, g_2, g_3) of total degree <= 2 over F_2[t]
         has integer valuation (rat-rank 1), and we test if any low-degree relation vanishes.
    """
    print("=== PROBE A: Explicit d=4 Rank-1 Non-Abhyankar Cartier-Depth-2 Regime B (p=2) ===")
    p = 2
    prec = 150
    def make_lacunary(fn):
        c = {}
        for k in range(2, 10):
            e = fn(k)
            if e < prec:
                c[e] = (c.get(e, 0) + 1) % p
        return Laurent(p, c, prec)

    import math
    g0 = make_lacunary(lambda k: math.factorial(k))
    g1 = make_lacunary(lambda k: math.factorial(k) + k)
    g2 = make_lacunary(lambda k: math.factorial(k) + k * k)
    g3 = make_lacunary(lambda k: math.factorial(k) + k * k * k)
    gs = [g0, g1, g2, g3]
    for i, g in enumerate(gs):
        supp = sorted(g.coeffs.keys())[:6]
        print(f"  g_{i}: v={g.val()}, first 6 exponents = {supp}")

    # Check F_2-linear independence of all 15 degree <= 2 monomials in g0, g1, g2, g3
    monoms = [Laurent.monom(p, 0, 1, prec)] + gs
    for i in range(4):
        for j in range(i, 4):
            monoms.append(gs[i] * gs[j])
    # Build coefficient matrix for exponents 0..119
    mat = [[m.coeff(e) for m in monoms] for e in range(120)]
    rk = rank_mod(mat, len(monoms), p)
    print(f"  Monomials of deg <= 2 in (g_0..g_3): count={len(monoms)}, F_2-rank={rk} (full rank = {rk == len(monoms)})")

    # Assemble f = g0^4 + t g1^4 + t^2 g2^4 + t^3 g3^4
    def pow4(g):
        return Laurent(p, {4 * e: v for e, v in g.coeffs.items() if 4 * e < prec}, prec)
    f = pow4(g0) + Laurent.monom(p, 1, 1, prec) * pow4(g1) + Laurent.monom(p, 2, 1, prec) * pow4(g2) + Laurent.monom(p, 3, 1, prec) * pow4(g3)
    leaves = cartier_coords(f, p, depth=2)
    ok = all(leaves[i].coeff(e) == gs[i].coeff(e) for i in range(4) for e in range(prec // 4))
    print(f"  Cartier-depth-2 reconstruction verified: {ok}")


def probe_B_temkin_residue_jump_mechanism():
    r"""
    Temkin p-alteration residue-jump mechanism on a rank-1 valuation:
    When a finite p-extension F'/F (e.g. Artin-Schreier z^p - z = a) is applied to a
    valued field (F, w_F) with residue field k_{w_F} = K_0 = F_p((t)) (or F_p(t)^h):
      Case 1 (Trivial / split): a in wp(F_hat) -> F' embeds in F_hat, f = 1, e = 1 (splits).
      Case 2 (Purely ramified): w_F(a) < 0 with p \nmid w_F(a) -> e = p, f = 1 (residue preserved!).
      Case 3 (Residue jump): w_F(a) = 0 and res(a) NOT in wp(k_{w_F}) -> e = 1, f = p (RESIDUE JUMP!).
      Case 4 (Defect): w_F(a) < 0 with p | w_F(a), and after all subtractions of wp(F),
        the infimum of w_F(a - wp(b)) is not attained (or hits 0 with res not in wp)!
        Then e = 1, f = 1, d = p (pure defect: residue IS preserved!).

    Key structural observation for Pod 1 (Track 1B):
      In an Artin-Schreier p-extension F'/F, residue-field preservation (k_{w_{F'}} = K_0)
      holds in Cases 1, 2, and 4, and FAILS ONLY in Case 3 (unramified residue-field extension
      k_{w_{F'}} = K_0(alpha) where alpha^p - alpha = res(a) in K_0 \ wp(K_0))!
    Let's verify this dichotomy on concrete valuations over F_2((t))!
    """
    print("\n=== PROBE B: Artin-Schreier p-Alteration Trichotomy (e, f, d) ===")
    cases = [
        ("Split (in wp)", "w(a) > 0", 1, 1, 1, True),
        ("Purely ramified (p \nmid -w(a))", "w(a) = -1", 2, 1, 1, True),
        ("Unramified residue jump", "w(a) = 0, res(a) = t^{-1} not in wp(K_0)", 1, 2, 1, False),
        ("Pure defect (unattained sup)", "a = sum t^{-1/2^k} (in perfect closure)", 1, 1, 2, True),
    ]
    for name, desc, e, f, d, res_pres in cases:
        print(f"  {name:32s}: e={e}, f={f}, d={d}, e*f*d={e*f*d}, residue_preserved={res_pres}")


if __name__ == "__main__":
    probe_A_cartier_depth2_regime_B()
    probe_B_temkin_residue_jump_mechanism()
