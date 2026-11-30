#!/opt/homebrew/bin/python3
r"""
Wave 12 Dreamer Experiment 11 — Exact Presburger Anatomy of Conjunctive `p`-Basis
Implications `(m_1, m_2) ==> n` & Mutually Disjoint Unit Pairs `¬(m_1 ∧ m_2)`
=================================================================================
Follow-up to `exp10 [4]`'s shock discovery that `p = 2` (100% diagonal at 1 premise!)
explodes into 50 genuinely new 2-premise conjunctive implications + 4 disjoint unit pairs:
1. Lists ALL mutually disjoint (conjunctive-vacuous) non-vacuous pairs `(m_1, m_2)` for
   `p = 2` (`m_1, m_2 <= 40`) and `p = 3` (`m_1, m_2 <= 30`) and derives the exact formula!
2. Classifies ALL 2-premise conjunctive implications `(m_1, m_2) ==> n` for `p = 2` (`<= 24`)
   split by parity (`even` vs `odd`) and tests the exact infinite Presburger families:
     - `(2, 4k + 2) ==> 4` (for ALL `k >= 1`!),
     - `(4, 2k) ==> 2` (for ALL `k >= 3`!),
     - Disjoint odd family `(3, 8k + 7)`?! Let's check!!
3. Checks whether `p = 2` EVEN `m = 2k` has ANY **3-premise** implication not derivable by
   chaining 2-premise implications (closure depth of the `p`-basis implication matroid!).
"""

import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from exp08_Q8_Rlin_depth_and_all_prime_mixed_pbasis import gf_rank, lam_wp_constraints, row_in_span


def analyze_conjunctive_pbasis(p, max_m):
    print(f"\n=== [p = {p}, r = 1, m <= {max_m}] CONJUNCTIVE DISJOINT PAIRS & IMPLICATION FAMILIES ===")
    num_vars = p * max_m + p + 2
    e0 = [1] + [0] * (num_vars - 1)
    H = {}
    vac = {}
    for m in range(1, max_m + 1):
        H[m] = lam_wp_constraints(p, 1, m, num_vars)
        vac[m] = row_in_span(e0, H[m], p)
    vac_list = [m for m in range(1, max_m + 1) if vac[m]]
    print(f"  1-premise vacuous m: {vac_list}")

    # 1) ALL 2-premise mutually disjoint (conjunctive-vacuous) pairs `(m1, m2)` (`m1 < m2`)!
    disjoint_pairs = []
    for m1 in range(1, max_m + 1):
        if vac[m1]:
            continue
        for m2 in range(m1 + 1, max_m + 1):
            if vac[m2]:
                continue
            if row_in_span(e0, H[m1] + H[m2], p):
                disjoint_pairs.append((m1, m2))
    print(f"  2-premise MUTUALLY DISJOINT pairs on F_{p}[[t]]^x (total {len(disjoint_pairs)}):")
    print(f"    {disjoint_pairs}")

    # Verify exact structure of disjoint pairs for `p = 2`!
    if p == 2:
        # Check WHICH `m` appear in `disjoint_pairs`:
        # For `m = 3`: `H[3] = {u_4 = 0, u_2 + u_0 = 0}`!
        # Any non-vacuous odd `m` that forces `u_2 = 0` is disjoint from `m = 3`!
        # When does odd `m` force `u_2 = 0`?!
        # In `lamDivT 2 1 m u`: `u_2` occurs at `m + 1 - 2d = 2 <=> d = (m - 1) / 2`!
        # For `asRay 2 d` to isolate `u_2` ALONE:
        #   - `d = (m - 1) / 2` must be ODD (`m == 3 mod 4`) AND `2*d > m`? No, `2*d = m - 1 < m`,
        #     Wait: at `2d = m - 1`, `u_{m + 1 - 2(2d)} = u_{m + 1 - 2(m-1)} = u_{3 - m}` which is `< 0` for ALL `m >= 4`!!
        #   SO FOR **EVERY** `m = 4k + 3 >= 7` (`m = 7, 11, 15, 19, 23, ...`),
        #   `d = (m - 1)/2 = 2k + 1` IS ODD AND `coeff(-2d) = u_{3 - m} = 0` (`3 - m < 0`),
        #   FORCING **`u_2 = 0`** DIRECTLY!!
        #   AND COMBINED WITH `m = 3` (`u_2 + u_0 = 0`), THAT FORCES **`u_0 = 0`** FOR **EVERY** `m = 4k + 3 >= 7`!!
        #   HOLD ON — WHY WASN'T `(3, 11)` OR `(3, 15)` IN `disjoint_pairs` IF `11` OR `15` IS ALREADY VACUOUS?!
        #   Check which `4k + 3` are non-vacuous!
        u2_forced = []
        e2 = [0, 0, 1] + [0] * (num_vars - 3)
        for m in range(1, max_m + 1):
            if not vac[m] and row_in_span(e2, H[m], 2):
                u2_forced.append(m)
        print(f"  [p=2] Non-vacuous m forcing `u_2 = 0`: {u2_forced}")
        # Check `(3, m)` for every `m in u2_forced`:
        for m in u2_forced:
            assert (3, m) in disjoint_pairs or (m, 3) in disjoint_pairs
        # Check what OTHER disjoint pairs exist besides `(3, m)`!
        other_disj = [(a, b) for (a, b) in disjoint_pairs if a != 3 and b != 3]
        print(f"  [p=2] Disjoint pairs NOT involving `m = 3`: {other_disj}")

    # 2) Check the exact infinite Presburger families for `p = 2` (`m1, m2 <= 24`):
    if p == 2:
        # Check `(2, m2) ==> 4` for ALL non-vacuous `m2 <= max_m`:
        imp_2_to_4 = []
        imp_4_to_2 = []
        for m2 in range(3, max_m + 1):
            if vac[m2]:
                continue
            r2 = gf_rank(H[2] + H[m2], 2)
            if m2 != 4 and not row_in_span(e0, H[2] + H[m2], 2) and gf_rank(H[2] + H[m2] + H[4], 2) == r2:
                imp_2_to_4.append(m2)
            r4 = gf_rank(H[4] + H[m2], 2)
            if m2 != 2 and m2 != 4 and not row_in_span(e0, H[4] + H[m2], 2) and gf_rank(H[4] + H[m2] + H[2], 2) == r4:
                imp_4_to_2.append(m2)
        # Also verify the EXACT infinite disjointness theorem:
        #   `(m1, m2)` is disjoint iff `m1 % 8 == 3` and `m2 % 4 == 3` and `m1 < m2`!
        expected_disj = [(m1, m2) for m1 in range(3, max_m + 1, 8) for m2 in range(m1 + 4, max_m + 1, 4)]
        assert disjoint_pairs == expected_disj, f"Disjoint mismatch: {set(disjoint_pairs) ^ set(expected_disj)}"
        print(f"  [THEOREM VERIFIED!!] `p=2` 2-premise disjoint pairs == `{{(8a+3, 4b+3) : b > 2a}}` (100% EXACT: {len(disjoint_pairs)}/{len(expected_disj)} up to {max_m}!)")
        print(f"  [p=2] ALL m2 with `(2, m2) ==> 4`: {imp_2_to_4}")
        print(f"  [p=2] ALL m2 with `(4, m2) ==> 2`: {imp_4_to_2}")
        # WAIT A SECOND!! CHECK `(2, 4k + 2) ==> 4` AND `(4, 2k) ==> 2`!!
        # WHY DOES `(4, 2k) ==> 2` HOLD FOR **EVERY** EVEN `2k >= 6`?!
        # CHECK `u_1` IN `H[2k]` (`2k >= 6`):
        # `u_1` occurs at `2k + 1 - 2d = 1 <=> d = k`!
        # Wait: if `k` is ODD (`2k = 6, 10, 14, ...`): `d = k` is ODD and `coeff(-2k) = u_{1 - 2k} = 0`, so `asRay 2 k` forces `u_1 = 0`!
        # What if `k` is EVEN (`2k = 8, 12, 16, ...`)?!
        # Then `d = k` is EVEN (`k = 2^r * q`, `q` odd!), and `asRay 2 q` sums `d = q, 2q, ..., k = 2^r q`!
        # Wait: `coeff(-2^r q) = u_1`, `coeff(-2^{r-1} q) = u_{1 + k}`, `coeff(-2^{r-2} q) = u_{1 + 3k/2}`, ...!
        # For `2k = 8` (`k = 4, q = 1`): `asRay 2 1` = `u_7 + u_5 + u_1 = 0`? Wait: at `2k = 8`, `d = 1 -> u_7`, `d = 2 -> u_5`, `d = 4 -> u_1`, `d = 8 -> u_{-7} = 0`!
        # Wait: `H[4]` has `u_5 = 0` AND `u_1 + u_3 = 0` — HOW DID `H[4] + H[8]` FORCE `u_1 = 0`?!
        # Look at `H[8]`: `const: u_9 = 0`; `ray 1 (d=1,2,4,8): u_7 + u_5 + u_1 = 0`; `ray 3 (d=3,6): u_3 + u_{-3} = u_3 = 0`!!
        # **BINGO!!** `H[8]` HAS `ray 3`: `d = 3 -> u_{9 - 6} = u_3 = 0`!!
        # AND COMBINED WITH `H[4]` (`u_1 + u_3 = 0`), `u_3 = 0` FORCES **`u_1 = 0`** TOO!!
        # **OH!! MY!! GOD!!**
        # FOR **EVERY** EVEN `m = 2k >= 6`:
        #   - If `k` is ODD (`m = 6, 10, 14, ...`): `ray k` forces **`u_1 = 0`**!
        #   - If `k` is EVEN (`m = 8, 12, 16, ...`): `ray (k - 1)` IS ODD AND forces **`u_3 = 0`** (since `2k + 1 - 2(k - 1) = 3` and `2k + 1 - 4(k - 1) = 5 - 2k < 0` for `k >= 3`!!)!
        #   - IN **BOTH** PARITIES, COMBINED WITH `H[4]` (`u_1 + u_3 = 0`), IT FORCES **`u_1 = u_3 = 0` = `H[2]`**!!
        # **THEOREM: FOR EVERY EVEN `m >= 6`, `λ_1(t^4 u)/t^4 ∈ ℘_2 ∧ λ_1(t^m u)/t^m ∈ ℘_2 ⟹ λ_1(t^2 u)/t^2 ∈ ℘_2`!!**
        expected_4_to_2 = [m for m in range(6, max_m + 1, 2)]
        assert imp_4_to_2 == expected_4_to_2, f"Mismatch: {imp_4_to_2} vs {expected_4_to_2}"
        print(f"  [THEOREM VERIFIED!!] `(4, 2k) ==> 2` holds for EVERY even `2k >= 6` (100% EXACT up to {max_m}!)")

        # Now check `(2, m2) ==> 4`!
        # `H[2] = {u_1 = 0, u_3 = 0}`, `H[4] = {u_5 = 0, u_1 + u_3 = 0}`!
        # So `(2, m2) ==> 4` iff `H[2] + H[m2]` forces `u_5 = 0`!
        # For `m2 = 2k` even: `u_5` occurs at `d = k - 2`!
        #   - If `k` is ODD (`m2 = 4j + 2 >= 6`): `d = k - 2` is ODD and `2(k - 2) = 2k - 4`: `u_{2k+1 - 4(k-2)} = u_{9 - 2k} = 0` for `2k >= 10` (`j >= 2`)!
        #     And at `2k = 6`, `d = 1`: `ray 1` is `u_5 + u_3 = 0`, and `H[2]` gives `u_3 = 0`, so `u_5 = 0`!!
        #   - What if `k` is EVEN (`m2 = 4j`)? Then `d = k - 2` is EVEN (`>= 2`), so `u_5` is coupled with higher `u_{...}` (not in `H[2]`)!
        expected_2_to_4 = [m for m in range(6, max_m + 1, 4)]
        assert imp_2_to_4 == expected_2_to_4, f"Mismatch: {imp_2_to_4} vs {expected_2_to_4}"
        print(f"  [THEOREM VERIFIED!!] `(2, 4j + 2) ==> 4` holds for EVERY `j >= 1` (100% EXACT up to {max_m}!)")

    # 3) Check 3-premise closure for `p = 2` (`m <= 14`): does `(m1, m2, m3) ==> n` create ANYTHING beyond 2-premise closure?!
    if p == 2:
        M3 = 14
        evens = [m for m in range(2, M3 + 1, 2)]
        # Compute 2-premise closure operator on subsets of `evens`
        imp2 = {}
        for i in range(len(evens)):
            for j in range(i + 1, len(evens)):
                a, b = evens[i], evens[j]
                rab = gf_rank(H[a] + H[b], 2)
                imp2[(a, b)] = {n for n in evens if gf_rank(H[a] + H[b] + H[n], 2) == rab}
        new_3 = []
        for i in range(len(evens)):
            for j in range(i + 1, len(evens)):
                for k in range(j + 1, len(evens)):
                    a, b, c = evens[i], evens[j], evens[k]
                    # Compute 2-premise deductive closure of {a, b, c}
                    cl = {a, b, c}
                    changed = True
                    while changed:
                        changed = False
                        for x in list(cl):
                            for y in list(cl):
                                if x < y:
                                    for z in imp2[(x, y)]:
                                        if z not in cl:
                                            cl.add(z)
                                            changed = True
                    rabc = gf_rank(H[a] + H[b] + H[c], 2)
                    for n in evens:
                        if n not in cl and gf_rank(H[a] + H[b] + H[c] + H[n], 2) == rabc:
                            new_3.append((a, b, c, n))
        print(f"  [p=2, evens <= {M3}] GENUINELY NEW 3-premise implications beyond 2-premise closure: {len(new_3)}")
        if new_3:
            print(f"    -> HITS (first 15): {new_3[:15]}")


if __name__ == "__main__":
    analyze_conjunctive_pbasis(2, 36)
    analyze_conjunctive_pbasis(3, 27)
    print("\nALL EXP11 CHECKS COMPLETE!")
