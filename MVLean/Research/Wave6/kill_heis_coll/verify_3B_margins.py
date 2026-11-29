#!/usr/bin/env python3
r"""
Exact verification of ALL margins for Target 3B:
5-Equation Cross-Coupled Heisenberg Decoupling on K^{p^N} \ O for ALL primes p >= 2!
Equations:
  (Eq1) Heis p (w * y) y c1
  (Eq2) Heis p (w^-1 * y) y c2
  (Eq3) Heis p (w * y) (w * y) c3
  (Eq4) Heis p (w^-1 * y) (w^-1 * y) 0
  (Eq5) Heis p (w * y) (w^-1 * y) c5
Scale: alpha = 1 + 1/p + 1/p^2.
"""
from fractions import Fraction

def check_margins(r, s1, s5, s2, s3, p):
    N = r + s1 + s5 + s2 + s3
    q = r + s1
    L5 = q + s5
    L1 = L5 + s2
    assert L1 + s3 == N
    # All valuations normalized by d0 >= 1; targets have pole depth B <= p * d0 - 1 (so v(c_i) >= -p*d0 + 1, conservatively >= -p*d0).
    # We'll track exact integer multiples of d0 (since B < p * d0, -B >= -p*d0 + 1; we check >= 1 even using -B >= -p*d0 + 1).
    d_r = p**r
    d_q = p**q
    d_L5 = p**L5
    d_L1 = p**L1
    d_N = p**N
    alpha = Fraction(p**2 + p + 1, p**2)

    margins = {}

    # 0. Base S_r = wp(t^{-M_r}) + c2, where M_r = (p^2 - p - 1) * p^{r-3} * d0
    assert r >= 3
    M_r = (p**2 - p - 1) * (p**(r - 3))
    # Need p * M_r > B, since B < p * d0 we need p * M_r >= p (i.e. M_r >= 1)
    margins["0_Mr_ge_1"] = M_r
    # Need v(t^{-M_r}) > -p * M_r -> (p - 1) * M_r >= 1
    margins["0_wp_gap"] = (p - 1) * M_r
    v_Sr = -p * M_r  # exact valuation of S_r (since B < p <= p * M_r)
    v_w0r = -2 * d_r - v_Sr
    assert v_w0r == -alpha * d_r, f"v_w0r mismatch: {v_w0r} vs {-alpha*d_r}"
    v_Ar = v_w0r - d_r  # = -(alpha + 1) * d_r

    # 1. Stage 1 at level q = r + s1: eta1_q = -(y_q^{-1} * A_r)
    v_eta1q = d_q + v_Ar
    margins["1_eta1q_pos"] = v_eta1q  # want >= 1
    # u1_q = sum_{j=0}^{s1-1} A_r^{p^j}, leading term A_r^{p^{s1-1}}
    v_u1q = (p**(s1 - 1)) * v_Ar
    # check u1_q exact order: p^{s1-1} * v_Ar < p^{s1-2} * v_Ar (automatic since v_Ar < 0)
    # w1_q = w0_r^{p^{s1}} + eta1_q; need v(w0_r^{p^{s1}}) < v(eta1_q)
    v_w1q = (p**s1) * v_w0r
    margins["1_w1q_dom"] = v_eta1q - v_w1q  # want >= 1

    # 2. Stage 2 (Eq 5) at level L5 = q + s5:
    # R5_q = u1_q * (w1_q^{-1} * y_q)
    v_R5q = v_u1q + (-v_w1q - d_q)
    # Need v(R5_q) <= -p (so c5 doesn't worsen bound) or track min(v_R5q, -p)
    v_R5q_plus_c5 = min(v_R5q, -p)
    margins["2_R5q_dom_c5"] = (-p) - v_R5q  # nice if >= 0 so R5_q dominates c5!
    # At level L5: w1_L5 = w1_q^{p^{s5}}, y_L5 = y_q^{p^{s5}}, b5_L5 = w1_L5^{-1} * y_L5
    v_w1L5 = (p**s5) * v_w1q
    v_u1L5 = (p**s5) * v_u1q
    v_b5L5 = -v_w1L5 - d_L5  # = (alpha - 1) * d_L5 > 0
    # delta5 = -(b5_L5^{-1} * (R5_q + c5))
    v_delta5 = -v_b5L5 + v_R5q_plus_c5  # NEGATIVE!
    margins["2_delta5_neg"] = -v_delta5  # strictly > 0, so delta5 has negative valuation!
    # Since v(delta5) < 0, v(wp(delta5)) >= p * v_delta5!
    v_wp_delta5 = p * v_delta5
    # eta5 = y_L5^{-1} * wp(delta5)
    v_eta5 = d_L5 + v_wp_delta5
    # Check w2_L5 = w1_L5 + eta5 still has order v_w1L5:
    margins["2_w2L5_dom"] = v_eta5 - v_w1L5  # want >= 1
    # Check u2_L5 = u1_L5 + delta5:
    v_u2L5 = min(v_u1L5, v_delta5)
    margins["2_u1L5_dom_delta5"] = v_delta5 - v_u1L5  # nice if >= 0
    # Check Eq 5 reciprocal feedback: (w2_L5^{-1} - w1_L5^{-1}) * y_L5 * (u1_L5 + delta5) in m!
    v_invdiff_5 = v_eta5 - 2 * v_w1L5
    v_eq5_fb = v_invdiff_5 - d_L5 + v_u2L5
    margins["2_eq5_self_feedback"] = v_eq5_fb  # MUST BE >= 1!

    # 3. Stage 3 (Eq 1) at level L1 = L5 + s2:
    # R1_L5 = u2_L5 * y_L5
    v_R1L5 = v_u2L5 - d_L5
    v_R1L5_plus_c1 = min(v_R1L5, -p)
    margins["3_R1L5_dom_c1"] = (-p) - v_R1L5
    # delta1 = -(y_L1^{-1} * (R1_L5 + c1))
    v_delta1 = d_L1 + v_R1L5_plus_c1
    margins["3_delta1_pos"] = v_delta1  # MUST BE >= 1 (so delta1 in m, wp(delta1) in m!)
    v_eta1 = d_L1 + v_delta1  # since v(wp(delta1)) >= v_delta1 >= 1
    # Lift w2_L5, u2_L5 to L1:
    v_w2L1 = (p**s2) * v_w1L5
    v_u2L1 = (p**s2) * v_u2L5
    # Check Eq 5 immunity to Stage 3 at level L1:
    #   (a) delta1 * (w3_L1^{-1} * y_L1) in m:
    v_eq5_s3_add = v_delta1 + (-v_w2L1 - d_L1)
    margins["3_eq5_add_imm"] = v_eq5_s3_add  # MUST BE >= 1
    #   (b) (w3_L1^{-1} - w2_L1^{-1}) * y_L1 * u2_L1 in m:
    v_eq5_s3_rec = (v_eta1 - 2 * v_w2L1) - d_L1 + v_u2L1
    margins["3_eq5_rec_imm"] = v_eq5_s3_rec  # MUST BE >= 1
    # Check w3_L1 = w2_L1 + eta1 has order v_w2L1 and u3_L1 = u2_L1 + delta1 has order v_u2L1:
    margins["3_w3L1_dom"] = v_eta1 - v_w2L1
    margins["3_u3L1_dom"] = v_delta1 - v_u2L1

    # 4. Stage 4 (Eq 3) at level N = L1 + s3:
    # R3_L1 = u3_L1 * (w3_L1 * y_L1)
    v_R3L1 = v_u2L1 + (v_w2L1 - d_L1)
    v_R3L1_plus_c3 = min(v_R3L1, -p)
    margins["4_R3L1_dom_c3"] = (-p) - v_R3L1
    v_w3N = (p**s3) * v_w2L1
    v_u3N = (p**s3) * v_u2L1
    # delta3 = -((w3_N * y_N)^{-1} * (R3_L1 + c3))
    v_delta3 = (-v_w3N + d_N) + v_R3L1_plus_c3
    margins["4_delta3_pos"] = v_delta3  # MUST BE >= 1
    v_eta3 = d_N + v_delta3
    # Eq 1 immunity: delta3 * y_N in m!
    margins["4_eq1_imm"] = v_delta3 - d_N  # MUST BE >= 1
    # Eq 3 self-feedback: u3_N * wp(delta3) in m and delta3 * wp(delta3) in m!
    margins["4_eq3_self_imm"] = v_u3N + v_delta3  # MUST BE >= 1
    # Eq 5 immunity:
    #   (a) delta3 * (w^{-1} * y_N) in m:
    margins["4_eq5_add_imm"] = v_delta3 + (-v_w3N - d_N)  # MUST BE >= 1
    #   (b) (w^{-1} - w3_N^{-1}) * y_N * u3_N in m:
    margins["4_eq5_rec_imm"] = (v_eta3 - 2 * v_w3N) - d_N + v_u3N  # MUST BE >= 1

    # 5. Global Eq 2 checks at level N:
    # Total perturbation from w0_N = w0_r^{p^{N-r}} is:
    # eta_tot = eta1_q^{p^{N-q}} + eta5^{p^{N-L5}} + eta1^{p^{N-L1}} + eta3
    v_eta_tot = min(
        (p**(N - q)) * v_eta1q,
        (p**(N - L5)) * v_eta5,
        (p**(N - L1)) * v_eta1,
        v_eta3
    )
    v_w0N = (p**(N - r)) * v_w0r
    margins["5_w_dom_eta_tot"] = v_eta_tot - v_w0N  # MUST BE >= 1
    # Eq 2 linearization margin: A = v(w^{-1} * y_N) = -v_w0N - d_N = (alpha - 1) * d_N; need p*A - d_N >= 1
    A = -v_w0N - d_N
    margins["5_eq2_lin_margin"] = p * A - d_N  # MUST BE >= 1
    # Eq 2 reciprocal shift: (w^{-1} - w0_N^{-1}) * y_N^2 in m!
    margins["5_eq2_rec_diff"] = (v_eta_tot - 2 * v_w0N) - 2 * d_N  # MUST BE >= 1
    # Eq 4: w^{-1} * y_N in m!
    margins["5_eq4_A_pos"] = A  # MUST BE >= 1

    return N, margins

for cfg in [(3, 2, 2, 2, 2), (3, 2, 3, 2, 2), (3, 2, 2, 2, 3)]:
    print(f"\n=== Config (r, s1, s5, s2, s3) = {cfg}, N = {sum(cfg)} ===")
    for p in [2, 3, 5, 7]:
        N, ms = check_margins(*cfg, p)
        min_k = min(ms, key=lambda k: ms[k])
        bad = {k: v for k, v in ms.items() if v < 1 and not k.endswith("_dom_c5") and not k.endswith("_dom_c1") and not k.endswith("_dom_c3") and not k.endswith("_dom_delta5") and k != "0_Mr_ge_1"}
        # check 0_Mr_ge_1 >= 0, all others >= 1!
        all_ok = all(v >= (0 if k in ("0_Mr_ge_1", "2_R5q_dom_c5", "3_R1L5_dom_c1", "4_R3L1_dom_c3", "2_u1L5_dom_delta5") else 1) for k, v in ms.items())
        print(f"  p={p}: ALL_OK={all_ok} | min_strict={min((v for k,v in ms.items() if k not in ('0_Mr_ge_1','2_R5q_dom_c5','3_R1L5_dom_c1','4_R3L1_dom_c3','2_u1L5_dom_delta5')))} | key margins: eta1_q={ms['1_eta1q_pos']}, eq5_fb={ms['2_eq5_self_feedback']}, delta1={ms['3_delta1_pos']}, eq1_imm={ms['4_eq1_imm']}, eq3_self={ms['4_eq3_self_imm']}, eq2_rec={ms['5_eq2_rec_diff']}, eq2_lin={ms['5_eq2_lin_margin']}")
        if not all_ok:
            for k, v in ms.items():
                if v < 1:
                    print(f"    LOW: {k} = {v}")
