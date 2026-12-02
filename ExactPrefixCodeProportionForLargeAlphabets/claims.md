# Lean-facing claims: exact prefix-code proportion for large alphabets

Target `ExactPrefixCodeProportionForLargeAlphabets`; frozen statements in
`ExactPrefixCodeProportionForLargeAlphabets/Spec.lean` (sha256
`d378e941c92c675afe2174ec95994ee637091553546293b880d47ff3f7c72392`), 12 theorems.

Scope ceiling: "settles Woryna's exact-value question for b >= m (all m >= 2) and for (b,m) = (2,5)",
never "settles Woryna's question".

## Sources

The informal statements are quoted verbatim, line breaks aside, from the pod's
written object `object/theorem.md` (sha256
`c483f8fed0ecaf0dc5ab382b91a1cb4ec00a7c76f3262a316f7b00c7000a834a`, the input
digest recorded in both `Spec.provenance.json` and `SpecBlind.provenance.json`),
read with `object/errata.md` (sha256
`51088ace1415580f6380875a2d41901f8b3df7a06f3b84e3425583fe6d99fe0a`). Errata E1 and
E2 correct or add to credits only (item U20); no row C1 to C12 is touched by them.

## Claims with a Spec theorem

| claim_id | is_main | informal_statement (verbatim) | Spec theorem |
|---|---|---|---|
| C1 | true | "For every m >= 2 and every b >= m, xi_{b,m} = min_{1 <= j <= m-1} (1 - j/b)^{m-j}." (Theorem A) | `theoremA` |
| C2 | true | "For m >= 3 and 2 <= b <= m - 1, min_{1 <= j <= m-1} (1 - j/b)^{m-j} <= 0 < xi_{b,m}." (Proposition S, first sentence) | `propositionS_sign` |
| C3 | true | "So for m >= 2 and b >= 2 the formula of Theorem A, with the minimum over 1 <= j <= m - 1 as printed, holds if and only if b >= m." (Proposition S, second sentence) | `propositionS_iff` |
| C4 | true | "xi_{2,5} = 1/160." (Theorem B) | `theoremB` |
| C5 | false | "For b >= 2 and m >= 1, xi_{b,m+1} = inf { (1 - K_b(L)) rho_b(L) : \|L\| = m, K_b(L) < 1 }." (Theorem R) | `theoremR` |
| C6 | false | "If P is a nonempty profile with K_b(P) < 1 and t >= 1, then xi_{b,\|P\|+t} <= (1 - K_b(P))^t rho_b(P)." (Theorem 1) | `theoremOne` |
| C7 | false | "With S_j = \|UD_2((1,2,...,j))\| >= 2^j" (Theorem 4) | `theoremFour_count` |
| C8 | false | "for every m >= 2, 2^{-m(m-1)/2} <= xi_{2,m} <= min_{1<=j<m} 2^{-j(m-1-j)}/S_j <= 2^{-floor(m^2/4)}" (Theorem 4) | `theoremFour_bounds` |
| C9 | false | "xi_{2,m} < 1/m! for every m >= 5." (Theorem 4) | `theoremFour_factorial` |
| C10 | false | "prod_{i=1}^{m-1} s_{b,i} <= xi_{b,m} <= b^{-k(m-(b-1)k)} for every k >= 0 with (b-1)k < m, where s_{b,i} = (b - r)/b^{q+1} for i = q(b-1) + r, 0 <= r < b-1." (Theorem 6) | `theoremSix` |
| C11 | false | "PR_b(L) is contained in UD_b(L)." (Definitions) | `prefixCodes_subset_udCodes` |
| C12 | false | "By Kraft-McMillan UD_b(L) is nonempty iff PR_b(L) is nonempty iff K_b(L) <= 1." (Definitions) | `admissibility_iffs` |

Every Spec theorem name above is in the namespace `ExactPrefixCodeProportionForLargeAlphabets`.
A parenthetical after a quote is this file's gloss; `\|` in a cell is the source's `|`. `is_main` is true for what the text prints under "Headline" (Theorem A,
Proposition S, Theorem B); C2 and C3 are the two sentences of Proposition S, so
the main results are three and the main rows four.

Where the Spec and the quoted sentence differ in extent (reading aid):
- C6: the quoted sentence gives no range for b; the Spec states b ≥ 2 (from "Definitions").
- C7: the quoted clause gives no range for j; the Spec states every j ≥ 1 (the
  text uses S_j for 1 <= j < m, every m >= 2, which reaches the same j).
- C10: the quoted sentence gives no range for b or m ("all b, all m" is the title);
  the Spec states b ≥ 2 and m ≥ 1, and puts the k-free lower bound under the same
  k and hypothesis as the upper one (k = 0 is always allowed, since m ≥ 1).
- C11, C12: the Spec states b ≥ 2 explicitly; the text has it once, in the first definition.
- C3: the word "So" (that C3 follows from C1 and C2) is not stated; see U7.

### How the Spec reads each claim

These record what the frozen Spec states, for the fidelity audit; they are not grades.

- **Definitions.** `Profile` is a size in ℕ+ with a tuple of lengths in ℕ+.
  `Code b L` gives each index a list over `Fin b` of the prescribed length.
  `udCodes`: concatenation is injective on all finite index lists, the empty
  list included. `prefixCodes`: for all i, j, if some suffix completes word i to
  word j, then i = j. `kraft` is the real sum of 1/b^(a_i); `Admissible` is
  kraft ≤ 1. `rho` is the real quotient of the two `ncard`s, for every profile.
  `xi b m` is the real `sInf` of `rho b L` over admissible L of size exactly m.
- **The finite minimum.** `indexMin m f` is the real `sInf` of f j over j : ℕ+
  with j < m, so "min" is read as a finite infimum. `printedMinimum` takes
  f j = (1 - j/b)^(m - j), with the real difference 1 - j/b and the natural exponent m - j.
- **C1.** For all natural b, m with 2 ≤ m and m ≤ b: `xi b m = printedMinimum b m`.
  Equality of infima; nothing on attainment by a profile.
- **C2.** For all b, m with 3 ≤ m, 2 ≤ b and b ≤ m - 1:
  `printedMinimum b m ≤ 0` and `0 < xi b m`. For j > b the base is negative, as printed.
- **C3.** For all b, m with 2 ≤ m and 2 ≤ b: `xi b m = printedMinimum b m` if and only if
  m ≤ b, separately for each pair (b, m).
- **C4.** `xi 2 5 = 1 / 160` in the reals. No hypothesis.
- **C5.** For all b, m with 2 ≤ b and 1 ≤ m: `xi b (m + 1)` equals the real `sInf` of
  `(1 - kraft b L) * rho b L` over profiles L of size m with `kraft b L < 1`.
- **C6.** For all b, t and every profile P with 2 ≤ b, `kraft b P < 1` and 1 ≤ t:
  `xi b (P.size + t) ≤ (1 - kraft b P)^t * rho b P`. Every `Profile` is nonempty by its type.
- **C7.** For every j : ℕ+, `2^j ≤ staircaseCount j` in ℕ, where `staircaseCount j` is the
  number of binary UD codes of the profile with lengths 1, 2, ..., j in this order.
- **C8.** For every m ≥ 2, three inequalities: `1/2^(m(m-1)/2) ≤ xi 2 m`, `xi 2 m ≤ M` and
  `M ≤ 1/2^(m^2/4)`, with M the `indexMin` of `1/2^(j(m-1-j))/S_j`. Both exponent
  divisions are natural: the first is exact, the second is the floor.
- **C9.** For every m ≥ 5, `xi 2 m < 1 / m!` in the reals.
- **C10.** For all b, m, k with 2 ≤ b, 1 ≤ m and `(b - 1) * k < m`: the product over
  i = 1, ..., m-1 of `slack b i` is ≤ `xi b m`, and `xi b m ≤ 1/b^(k(m-(b-1)k))`. `slack b i` uses
  q = i / (b-1), r = i % (b-1) and (b - r)/b^(q+1). The product is empty (1) at m = 1.
- **C11.** For every b ≥ 2 and every profile L, `prefixCodes b L ⊆ udCodes b L`.
- **C12.** For every b ≥ 2 and every profile L: (UD nonempty iff prefix nonempty) and
  (prefix nonempty iff `Admissible b L`).

## Written claims with no Spec theorem (uncovered)

Quotes in double quotes; a quote that itself contains double quotes is in code style.

| id | written claim (verbatim or fragment) | kind |
|---|---|---|
| U1 | "Frozen 2026-11-30 by the pod manager. Source: `shadow/IT-allm/statement-v2.md` (028280a) with `statement.md`, `proof.md`, `threshold/proof.md` and `errata.md` in the same folder. Proof: `object/proof.md`. Changes after the freeze go through the pod manager and are logged at the foot of this file." and "2026-11-30 22:4xZ: frozen (pod manager)." | not formalized (record keeping) |
| U2 | "(Woryna 2018, arXiv:1804.02531; his n is our b)" | literature identification |
| U3 | "Codes are sequences, not sets." | definitional remark (built into `Code`) |
| U4 | "(so equal words at different indices are excluded)" | definitional remark |
| U5 | "By Kraft-McMillan" (the attribution; the equivalences are C12) | literature identification |
| U6 | "(the printed formula stops at b = m)" (the title of Proposition S; its content is C2, C3) | definitional remark |
| U7 | "So for m >= 2 and b >= 2" (the inference from C1 and C2 to C3) | proof method |
| U8 | "Supporting statements (proved, not headline)" (the status word) | not formalized |
| U9 | "The same statement as Theorem B of the sibling pod four-word-prefix-code-proportion-on-every-finite; it came from explore-inventor (GPT)." | literature identification |
| U10 | "Theorem 3 of the source (computed cells xi_{2,6}, ..., xi_{2,10}): no second check, never a headline." | not formalized |
| U11 | "Conjecture C of the source (comb cores): a conjecture." | not formalized |
| U12 | "Remarks (a) and (b) of section 8 of the source proof." and "The line b = m - 1 (`threshold/addendum.md` of the source)." | not formalized |
| U13 | "No value is claimed for b < m other than (b,m) = (2,5). No attainment, non-attainment or uniqueness claim is made." | not formalized (scope) |
| U14 | "Woryna, arXiv:1804.02531, p. 5 (section 1), read by the pod manager in the arXiv text:" and "In particular, for every n >= 2 and m >= 3 the question about the exact value of xi_{n,m} is open, and we have only the bounds from Theorems 2-4." and "(n is our b.)" | literature identification |
| U15 | "settles Woryna's exact-value question for b >= m (all m >= 2) and for (b,m) = (2,5)" (the identification of C1 and C4 with the printed question) | literature identification |
| U16 | "The range b < m is open apart from these cells: (2,3) (Woryna 2020), (2,4) and (3,4) (sibling pod, stated separately) and (2,5) (here)." | literature identification |
| U17 | "Inside b >= m these values were already known: m = 2 (Woryna 2018, Corollary 5); m = 3 (Woryna 2020: (b-2)/b for b > 2); m = 4 (sibling pod)." | literature identification |
| U18 | "Theorem A at m = 2, 3, 4 must agree with them: 1 - 1/b; 1 - 2/b for b >= 3; (1 - 2/b)^2 for b >= 4, where b = 4 is a tie with 1 - 3/b." (instances of C1, with no theorem of their own) | not formalized |
| U19 | "Corollary 5: the case m = 2. Formula (3): the count \|PR_b(L)\|. Proposition 1: the least slack used in Theorem 6. Theorem 2 already has 2^{-m(m-1)/2} for profiles with distinct lengths." | literature identification |
| U20 | "Woryna 2018, Theorem 4: for n >= m its bound is 1 - (m-1)/n, the j = m-1 term of Theorem A (his profiles differ)." (errata E1: the last words should read "from the same profiles") | literature identification |
| U21 | "Woryna 2020 (arXiv:2005.00301): the case m = 3." | literature identification |
| U22 | "Xu, Zheng, Tian, Chen, DCC 91 (2023): cited beside Woryna for the counting step \|UD\| <= \|injective codes\|; their theorem gives no case of ours." | literature identification |
| U23 | "Lemma 2 is a quantitative form of a classical step (Schutzenberger-Marcus 1959, Theorem IV; Ehrenfeucht-Rozenberg 1986, Claim 1)." | literature identification |
| U24 | `"Unbordered" is relaxed to "no border of length at least k", so that the admissible words have share tending to 1.` | proof method |
| U25 | "That form was not found in the sources read. Berstel-Perrin-Reutenauer [to check]; Restivo 1981 [to check]." | literature identification |
| U26 | `The marked-word device and "factor of C*" are not ours.` | literature identification |
| U27 | "Open [to check]: the third Google Scholar citer of Woryna 2018 (unidentified); OpenAlex (not searched so far)." | literature identification |

Two background theorems have no twin in `SpecBlind.lean`: `prefixCodes_subset_udCodes` (C11) and
`admissibility_iffs` (C12); `SpecBlind.provenance.json` lists them under `not_stated`. The other ten Spec
theorems face eleven blind ones, because the blind file states Theorem 6 as two theorems.

Statements only in `object/errata.md` (E2's exact count for one long word; where the minimum over j sits, in the
addition to E1) have no Spec theorem either; the U20 correction is quoted from E1.

## Ledger note

This list depends on `object/theorem.md`, `object/errata.md` and `Spec.lean` at the sha256 values above; any later
edit to one of them must be re-read against this list. The paper ledger was not read for this list; each
of its rows must map to an id here or join the uncovered list.
