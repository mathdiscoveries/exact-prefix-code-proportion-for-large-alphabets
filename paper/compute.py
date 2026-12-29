"""Hermetic exact computation script for the Woryna prefix-code proportion manuscript.

Theorem numbers below are the printed numbers of the manuscript: Theorem 1
(large alphabets, tex label thm:A), Theorem 4 (five binary words, thm:B),
Lemma 7, Theorem 8 and Corollary 9 (binary bounds), Theorem 10 (general
slack and comb bounds). The Lean declarations keep their original library names
(theoremA, theoremB, theoremFour_*, theoremSix); the Lean package's
formalization.yaml maps them.

Every number that the manuscript takes from numbers.gen.tex is derived
here using exact integer and rational arithmetic (no floats decide any check, and this script
never reads the manuscript source).

Groups:
1. Exact finite UD/PR enumeration via Sardinas-Patterson for binary cores
   (1,2), (1,3), (2,2), (2,2,2), (1,2,3), and (1,2,3,4).
2. Exact composition counts c_N(P) and the 14-node certificate table for
   Theorem 4 (xi_{2,5} = 1/160).
3. Exact Theorem 1 evaluations min_{1<=j<=m-1} (1 - j/b)^(m-j), minimizers j*,
   comparison with Woryna's j = m - 1 bound (Theorem 4 of Woryna 2018), and
   the j = m - 2 vs j = m - 1 comparison on the grid 4 <= m <= 30, m <= b <= 80.
4. Corollary 9: the j = 3 bound 2^(-3(m-4))/20 of Theorem 8 against 1/m!
   for m = 5..9, and 2^25 > 10!.
5. Four sample Theorem 10 slack factors s_{b,i}, and the comparisons with
   Woryna (2018) Theorems 2 and 3 for 2 <= b <= 8, 2 <= m <= 10.
6. Verbatim execution of the Section 1 Python witness box.
"""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from math import factorial
import io

try:
    from ouropen_emit import Emitter
except ImportError:  # standalone run, e.g. python3 -I compute.py

    class Emitter:
        """Minimal stand-in that prints the checks when run outside the build."""

        def __init__(self) -> None:
            self.vals = {}
            self.tabs = {}
            self.checks = []

        def emit(self, key, value, *args, **kwargs):
            self.vals[key] = value
            return value

        def emit_ratio(self, key, value, *args, **kwargs):
            self.vals[key] = value
            return value

        def emit_table(self, key, latex_rows):
            self.tabs[key] = latex_rows
            return latex_rows

        def check(self, name, condition, detail=''):
            self.checks.append((name, bool(condition), detail))

        def save(self):
            passed = sum(ok for _, ok, _ in self.checks)
            print(f'{passed}/{len(self.checks)} exact checks passed; '
                  f'{len(self.vals)} values, {len(self.tabs)} tables.')
            for name, ok, detail in self.checks:
                if not ok:
                    print(f'FAIL {name}: {detail}')
            if passed != len(self.checks):
                raise SystemExit(1)


# ------------------------------------------------ Sardinas-Patterson & PR/UD
def is_prefix_code(words):
    """Return True iff the ordered tuple of words is a prefix code."""
    n = len(words)
    for i in range(n):
        wi = words[i]
        for j in range(n):
            if i != j and words[j].startswith(wi):
                return False
    return True


def is_ud_code(words):
    """Exact Sardinas-Patterson test for an ordered tuple of nonempty words."""
    if len(set(words)) != len(words):
        return False
    cset = set(words)
    seen = set()
    # D_1: nonempty suffixes u such that c1 + u = c2 for c1, c2 in C
    cur = set()
    for w1 in cset:
        for w2 in cset:
            if w1 != w2 and w2.startswith(w1):
                cur.add(w2[len(w1):])
    while cur:
        if cur & cset:
            return False
        nxt = set()
        for d in cur:
            if d in seen:
                continue
            seen.add(d)
            for c in cset:
                if c.startswith(d) and len(c) > len(d):
                    nxt.add(c[len(d):])
                elif d.startswith(c) and len(d) > len(c):
                    nxt.add(d[len(c):])
        cur = nxt
    return True


def count_binary_codes(profile):
    """Count (|PR_2(L)|, |UD_2(L)|) by exact enumeration over {0,1}."""
    # Exploit 0<->1 alphabet symmetry on the first word to halve work cleanly.
    a0 = profile[0]
    first_words = ["0" + "".join(bits) for bits in product("01", repeat=a0 - 1)]
    rest_pools = [
        ["".join(bits) for bits in product("01", repeat=a)]
        for a in profile[1:]
    ]
    pr_half = 0
    ud_half = 0
    for w0 in first_words:
        for rest in product(*rest_pools):
            code = (w0,) + rest
            if is_prefix_code(code):
                pr_half += 1
                ud_half += 1
            elif is_ud_code(code):
                ud_half += 1
    return 2 * pr_half, 2 * ud_half


def pr_formula(b, profile):
    """Exact |PR_b(L)| via Fact (F1) for any admissible profile."""
    s = sorted(profile)
    kraft = Q(0)
    prod = Q(1)
    total_len = sum(s)
    for a in s:
        prod *= (1 - kraft)
        kraft += Q(1, b**a)
    res = prod * (b**total_len)
    assert res.denominator == 1
    return res.numerator


def comp_count(profile, n):
    """Exact number c_n(L) of index sequences with length sum n."""
    dp = [0] * (n + 1)
    dp[0] = 1
    for k in range(1, n + 1):
        dp[k] = sum(dp[k - a] for a in profile if a <= k)
    return dp[n]


def kraft_sum(b, profile):
    return sum(Q(1, b**a) for a in profile)


def theorem_a_value(b, m):
    """Return (min_val, list_of_minimizers) for min_{1<=j<=m-1} (1 - j/b)^(m-j)."""
    vals = [(j, (1 - Q(j, b)) ** (m - j)) for j in range(1, m)]
    best = min(v for _, v in vals)
    js = [j for j, v in vals if v == best]
    return best, js


def slack_factor(b, i):
    q, r = divmod(i, b - 1)
    return Q(b - r, b ** (q + 1))


def frac_tex(x):
    if x.denominator == 1:
        return str(x.numerator)
    return r"\tfrac{%d}{%d}" % (x.numerator, x.denominator)


def comma_tex(n):
    return f"{n:,}".replace(",", "{,}")


def frac_inline(x):
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


# ------------------------------------------------- Section 1 Python witness box
def box():
    from fractions import Fraction as F
    from itertools import product

    def xi_large(b, m):
        return min((1 - F(j, b)) ** (m - j)
                   for j in range(1, m))

    for b, m in ((4, 4), (5, 5), (6, 6)):
        print(b, m, xi_large(b, m), 1 - F(m - 1, b))

    ud, w1 = 0, ("0", "1")
    w2 = ("00", "01", "10", "11")
    w3 = ["".join(t) for t in product("01", repeat=3)]
    for a, w, v in product(w1, w2, w3):
        C = {a, w, v}
        if len(C) < 3:
            continue
        s = lambda U, V: {x[len(y):] for x in U
            for y in V if x != y and x.startswith(y)}
        D, seen = s(C, C), set()
        while D and not (D & C):
            seen |= D
            D = (s(C, D) | s(D, C)) - seen
        ud += not D
    print("core123", ud, F(1, 8) ** 2 * F(8, ud))


def main():
    e = Emitter()

    # 1. Exact binary counts for Theorem 4 and Lemma 7
    pr1, ud1 = count_binary_codes((1,))
    pr12, ud12 = count_binary_codes((1, 2))
    pr13, ud13 = count_binary_codes((1, 3))
    pr22, ud22 = count_binary_codes((2, 2))
    pr222, ud222 = count_binary_codes((2, 2, 2))
    pr123, ud123 = count_binary_codes((1, 2, 3))
    pr1234, ud1234 = count_binary_codes((1, 2, 3, 4))

    e.check("pr_formula_matches_enum", all(
        pr_formula(2, prof) == pr_val
        for prof, pr_val in [
            ((1,), pr1), ((1, 2), pr12), ((1, 3), pr13),
            ((2, 2), pr22), ((2, 2, 2), pr222),
            ((1, 2, 3), pr123), ((1, 2, 3, 4), pr1234),
        ]
    ))
    e.check("counts_exact", (
        ud1 == 2 and ud12 == 6 and ud13 == 14 and ud22 == 12
        and ud222 == 24 and ud123 == 20 and ud1234 == 62
        and pr123 == 8 and pr1234 == 16
    ))
    e.check("staircase_lower_ge_2pow", (
        ud1 >= 2**1 and ud12 >= 2**2 and ud123 >= 2**3 and ud1234 >= 2**4
    ))

    # Upper bound for Theorem 4: P = (1,2,3), t = 2
    k123 = kraft_sum(2, (1, 2, 3))
    rho123 = Q(pr123, ud123)
    xi25_upper = (1 - k123) ** 2 * rho123
    e.check("xi25_upper_exact", k123 == Q(7, 8) and rho123 == Q(2, 5) and xi25_upper == Q(1, 160))

    # 2. Exact 14-node certificate table for the Theorem 4 lower bound
    # Composition counts
    c4_12 = comp_count((1, 2), 4)
    c5_123 = comp_count((1, 2, 3), 5)
    c4_124 = comp_count((1, 2, 4), 4)
    e.check("comp_counts", c4_12 == 5 and c5_123 == 13 and c4_124 == 6)

    # Row 4: (1,2,3,4), leaf
    b_row4 = Q(1, 2) * Q(1, 4) * Q(1, 8) * Q(1, 16) / Q(ud1234, 2**10)
    # Row 5: (1,2,3,d), d >= 5, comp (rest=1, s=1/8, ub=20/64)
    s5 = 1 - kraft_sum(2, (1, 2, 3))
    ub5 = Q(ud123, 2**6)
    b_row5 = Q(1, 2) * Q(1, 4) * Q(1, 8) * s5 / ub5
    e.check("row5_comp_ok", c5_123 >= Q(1 * 2, 2 * s5))
    # Row 6: (1,2,4,d), d >= 4, comp (rest=1, s=3/16, ub=(6/8)*(1-5/16)=33/64)
    s6 = 1 - kraft_sum(2, (1, 2, 4))
    ub6 = Q(ud12, 2**3) * (1 - Q(c4_12, 2**4))
    b_row6 = Q(1, 2) * Q(1, 4) * Q(3, 16) * s6 / ub6
    e.check("row6_comp_ok", ub6 == Q(33, 64) and c4_124 >= Q(1 * 2, 2 * s6))
    # Row 7: (1,2,c,d), c >= 5, slack (rest=2, l=5, s=1/4, ub=6/8=3/4)
    s7 = 1 - kraft_sum(2, (1, 2))
    ub7 = Q(ud12, 2**3)
    v7 = Q(1, 2) * Q(1, 4) * (s7 ** 2) / ub7
    b_row7 = v7 * (1 - Q(1, 32) / s7) * (1 - Q(2, 32) / s7)
    # Row 8: (1,3,c,d), c >= 3, slack (rest=2, l=3, s=3/8, ub=14/16=7/8)
    s8 = 1 - kraft_sum(2, (1, 3))
    ub8 = Q(ud13, 2**4)
    v8 = Q(1, 2) * Q(3, 8) * (s8 ** 2) / ub8
    b_row8 = v8 * (1 - Q(1, 8) / s8) * (1 - Q(2, 8) / s8)
    # Row 9: (1,b,c,d), b >= 4, slack (rest=3, l=4, s=1/2, ub=1)
    s9 = 1 - kraft_sum(2, (1,))
    v9 = Q(1, 2) * (s9 ** 3)
    b_row9 = v9 * (1 - Q(1, 16) / s9) * (1 - Q(2, 16) / s9) * (1 - Q(3, 16) / s9)
    # Row 11: (2,2,2,d), d >= 3, slack (rest=1, l=3, s=1/4, ub=24/64=3/8)
    s11 = 1 - kraft_sum(2, (2, 2, 2))
    ub11 = Q(ud222, 2**6)
    v11 = Q(3, 4) * Q(1, 2) * Q(1, 4) * s11 / ub11
    b_row11 = v11 * (1 - Q(1, 8) / s11)
    # Row 12: (2,2,c,d), c >= 3, slack (rest=2, l=3, s=1/2, ub=12/16=3/4)
    s12 = 1 - kraft_sum(2, (2, 2))
    ub12 = Q(ud22, 2**4)
    v12 = Q(3, 4) * Q(1, 2) * (s12 ** 2) / ub12
    b_row12 = v12 * (1 - Q(1, 8) / s12) * (1 - Q(2, 8) / s12)
    # Row 13: (2,b,c,d), b >= 3, slack (rest=3, l=3, s=3/4, ub=1)
    s13 = 1 - kraft_sum(2, (2,))
    v13 = Q(3, 4) * (s13 ** 3)
    b_row13 = v13 * (1 - Q(1, 8) / s13) * (1 - Q(2, 8) / s13) * (1 - Q(3, 8) / s13)
    # Row 14: (a,b,c,d), a >= 3, slack (rest=4, l=3, s=1, ub=1)
    b_row14 = Q(7, 8) * Q(6, 8) * Q(5, 8) * Q(4, 8)

    row_bounds = [
        b_row4, b_row5, b_row6, b_row7, b_row8, b_row9,
        b_row11, b_row12, b_row13, b_row14,
    ]
    e.check("all_14_nodes_ge_1_160", all(v >= Q(1, 160) for v in row_bounds))
    e.check("row_bounds_exact", (
        b_row4 == Q(1, 62) and b_row5 == Q(1, 160) and b_row6 == Q(3, 352)
        and b_row7 == Q(7, 1024) and b_row8 == Q(3, 448) and b_row9 == Q(105, 4096)
        and b_row11 == Q(1, 32) and b_row12 == Q(3, 64)
        and b_row13 == Q(45, 512) and b_row14 == Q(105, 512)
    ))

    # 3. Theorem 1 exact evaluations & E1 dominance verification
    e.check("m2_3_4_agreement", (
        theorem_a_value(5, 2) == (Q(4, 5), [1])
        and theorem_a_value(3, 3) == (Q(1, 3), [2])
        and theorem_a_value(4, 4) == (Q(1, 4), [2, 3])
        and theorem_a_value(5, 4) == (Q(9, 25), [2])
    ))
    # Verify (b-m+2)^2 <= b(b-m+1) for 4 <= m <= 30, m <= b <= 80, tie iff (4,4)
    e1_ok = True
    e1_pairs = 0
    for m in range(4, 31):
        for b in range(m, 81):
            e1_pairs += 1
            t_m2 = (1 - Q(m - 2, b)) ** 2
            t_m1 = 1 - Q(m - 1, b)
            if (b, m) == (4, 4):
                if t_m2 != t_m1:
                    e1_ok = False
            else:
                if not (t_m2 < t_m1):
                    e1_ok = False
    e.check("e1_j_m2_beats_m1", e1_ok)

    # Diagonal values b = m for m = 2..10
    diag = {}
    for m in range(2, 11):
        val, js = theorem_a_value(m, m)
        diag[m] = (val, js)
    e.check("diag_samples", (
        diag[4] == (Q(1, 4), [2, 3])
        and diag[5] == (Q(4, 25), [3])
        and diag[6] == (Q(1, 9), [4])
        and diag[8] == (Q(27, 512), [5])
        and diag[10] == (Q(16, 625), [6])
    ))

    # 4. Theorem 8 binary bounds & Corollary 9 factorial comparison (m = 5..10)
    fact_ok = True
    bin_ub3 = {}
    for m in range(5, 10):
        ub = Q(1, (2 ** (3 * (m - 4))) * ud123)
        bin_ub3[m] = ub
        if not (ub < Q(1, factorial(m))):
            fact_ok = False
    e.check("binary_m5_to_m9_lt_inv_fact", fact_ok)
    e.check("binary_m10_pow_gt_fact", 2 ** (10**2 // 4) > factorial(10))

    # 5. Theorem 10 small checks and Woryna (2018) Theorem 2 & Theorem 3 comparisons
    e.check("slack_sample_values", (
        slack_factor(2, 1) == Q(1, 2)
        and slack_factor(3, 1) == Q(2, 3)
        and slack_factor(3, 2) == Q(1, 3)
        and slack_factor(3, 3) == Q(2, 9)
    ))
    from math import comb
    woryna_thm3_ok = True
    for b in range(2, 9):
        for m in range(2, 11):
            eta = Q(1) + sum(Q(comb(m - 1, i), b**i - 1) for i in range(1, m))
            g1 = (1 - Q(1, b)) ** (m - 1)
            if m == 2:
                if g1 != Q(1) / eta:
                    woryna_thm3_ok = False
            else:
                if not (g1 < Q(1) / eta):
                    woryna_thm3_ok = False
    e.check("g1_strictly_beats_woryna_thm3", woryna_thm3_ok)

    woryna_thm2_ok = True
    for b in range(2, 9):
        for m in range(2, 11):
            our_lb = Q(1)
            for i in range(1, m):
                our_lb *= slack_factor(b, i)
            q_bm = Q(1) if b >= m else Q(factorial(m - 1), (m - 1) ** (m - 1))
            w_lb = q_bm * (slack_factor(b, m) ** (m - 1))
            if not (our_lb > w_lb):
                woryna_thm2_ok = False
    e.check("thm10_strictly_beats_woryna_thm2", woryna_thm2_ok)

    # 6. Verbatim Section 1 Python box check
    buf = io.StringIO()
    with redirect_stdout(buf):
        box()
    box_lines = buf.getvalue().strip().splitlines()
    e.check("box_output_exact", box_lines == [
        "4 4 1/4 1/4",
        "5 5 4/25 1/5",
        "6 6 1/9 1/6",
        "core123 20 1/160",
    ])

    # Emit values referenced in the manuscript via \val{key} / {{val:key}}
    e.emit("xi25", xi25_upper, tex=frac_tex(xi25_upper), note="Theorem 4 exact value xi_{2,5}")
    e.emit("xi25Inline", xi25_upper, tex=frac_inline(xi25_upper), note="Inline 1/160")
    e.emit("ud12", ud12, note="|UD_2((1,2))|")
    e.emit("ud13", ud13, note="|UD_2((1,3))|")
    e.emit("ud22", ud22, note="|UD_2((2,2))|")
    e.emit("ud222", ud222, note="|UD_2((2,2,2))|")
    e.emit("ud123", ud123, note="S_3 = |UD_2((1,2,3))|")
    e.emit("pr123", pr123, note="|PR_2((1,2,3))|")
    e.emit("ud1234", ud1234, note="S_4 = |UD_2((1,2,3,4))|")
    e.emit("c4of12", c4_12, note="c_4((1,2))")
    e.emit("c5of123", c5_123, note="c_5((1,2,3))")
    e.emit("c4of124", c4_124, note="c_4((1,2,4))")
    e.emit("ub124", ub6, tex=frac_tex(ub6), note="ub((1,2,4)) = 33/64")

    # Theorem 4 table bounds
    e.emit("bRow4", b_row4, tex=frac_tex(b_row4))
    e.emit("bRow5", b_row5, tex=frac_tex(b_row5))
    e.emit("bRow6", b_row6, tex=frac_tex(b_row6))
    e.emit("bRow7", b_row7, tex=frac_tex(b_row7))
    e.emit("bRow8", b_row8, tex=frac_tex(b_row8))
    e.emit("bRow9", b_row9, tex=frac_tex(b_row9))
    e.emit("bRow11", b_row11, tex=frac_tex(b_row11))
    e.emit("bRow12", b_row12, tex=frac_tex(b_row12))
    e.emit("bRow13", b_row13, tex=frac_tex(b_row13))
    e.emit("bRow14", b_row14, tex=frac_tex(b_row14))

    # Theorem 1 table & diagonal highlights
    for m in (4, 5, 6, 8, 10):
        val, js = diag[m]
        e.emit(f"diagXi{m}", val, tex=frac_tex(val))
        if m == 4:
            e.emit("diagJ4a", js[0])
            e.emit("diagJ4b", js[1])
        else:
            e.emit(f"diagJ{m}", js[0])
        e.emit(f"diagWoryna{m}", Q(1, m), tex=frac_tex(Q(1, m)))
    val_54, js_54 = theorem_a_value(5, 4)
    val_65, js_65 = theorem_a_value(6, 5)
    val_85, js_85 = theorem_a_value(8, 5)
    val_105, js_105 = theorem_a_value(10, 5)
    e.emit("xi54", val_54, tex=frac_tex(val_54))
    e.emit("j54", js_54[0])
    e.emit("woryna54", 1 - Q(3, 5), tex=frac_tex(1 - Q(3, 5)))
    e.emit("xi65", val_65, tex=frac_tex(val_65))
    e.emit("j65", js_65[0])
    e.emit("woryna65", 1 - Q(4, 6), tex=frac_tex(1 - Q(4, 6)))
    e.emit("xi85", val_85, tex=frac_tex(val_85))
    e.emit("j85", js_85[0])
    e.emit("woryna85", 1 - Q(4, 8), tex=frac_tex(1 - Q(4, 8)))
    e.emit("xi105", val_105, tex=frac_tex(val_105))
    e.emit("j105", js_105[0])
    e.emit("woryna105", 1 - Q(4, 10), tex=frac_tex(1 - Q(4, 10)))
    e.emit("e1PairsChecked", e1_pairs, note="Grid pairs (b,m) verified for j=m-2 vs j=m-1")

    # Binary factorial table m = 5..10
    for m in range(5, 10):
        e.emit(f"binUb{m}", bin_ub3[m], tex=frac_tex(bin_ub3[m]))
        e.emit(f"invFact{m}", Q(1, factorial(m)), tex=frac_tex(Q(1, factorial(m))))
    m_ten = 10
    pow25_val = 2 ** ((m_ten ** 2) // 4)
    fact10_val = factorial(m_ten)
    e.emit("pow25", pow25_val, tex=comma_tex(pow25_val))
    e.emit("fact10", fact10_val, tex=comma_tex(fact10_val))

    # Total substantive checks emitted
    e.emit("checkCount", len(e.checks), note="Total substantive exact checks in compute.py")
    e.save()


if __name__ == "__main__":
    main()
