# Exact infima of the prefix-code proportion

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/exact-prefix-code-proportion-for-large-alphabets
- **Repository:** https://github.com/mathdiscoveries/exact-prefix-code-proportion-for-large-alphabets
- **License:** Apache-2.0

## Build and Check

```bash
lake build
lake env lean ExactPrefixCodeProportionForLargeAlphabets/Verify.lean
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library, whose root module also imports the `Sanity` non-vacuity witnesses). The second command prints the axiom footprint (`#print axioms`) of the 245 explicitly listed public theorems in `ExactPrefixCodeProportionForLargeAlphabets/Verify.lean` (excluding public non-theorem declarations such as definitions, structures, abbreviations, and instances, as well as compiler-generated auxiliary theorems such as `*.eq_1`); the expected transcript is `ExactPrefixCodeProportionForLargeAlphabets/axioms.out`. Independent `Challenge`/`Solution` equivalence checking runs via the external Palomar comparator against `comparator.json`.

## Prior Work and Antecedents

- **A. Woryna**, *"On the ratio of prefix codes to all uniquely decodable codes with a given length distribution"* (`https://doi.org/10.1016/j.dam.2018.02.026`, `arXiv:1804.02531`, *Discrete Appl. Math.* 244 (2018), 205--213) — Woryna defines `xi_{b,m}` and poses the exact-value question for `b >= 2` and `m >= 3` (arXiv:1804.02531, p. 5). C1 (`theoremA`) extends Corollary 5 from `m = 2` to `b >= m >= 2`. Its upper bound extends the `j = m - 1` construction of Theorem 4 to all `1 <= j < m`. Lean proves a one-word recurrence for the prefix count in formula (3) via `pr_cons`. C10 uses the slack bound of Proposition 1 via `leastSlack_le`. C8 extends the binary lower bound of Theorem 2 to admissible binary profiles with repeated lengths for `m >= 2`.
- **A. Woryna**, *"On the set of uniquely decodable codes with a given sequence of code word lengths"* (`https://arxiv.org/abs/1608.08381`, *Discrete Math.* 340 (2017), no. 2, 51--57) — Woryna gives the ordered-tuple convention and the exact prefix-code count. Lean derives the recurrence for adding a longest word in `prN_opt` and `pr_cons`. For a single long word and otherwise unit lengths, C1 (`theoremA`) uses an inequality in place of the separate exact UD count.
- **A. Woryna**, *"On the proportion of prefix codes in the set of three-element codes"* (`https://arxiv.org/abs/2005.00301`, *Discrete Math.* 343 (2020), no. 8, 111939) — C1 (`theoremA`) extends Woryna’s three-word result for `b >= 3` to `b >= m >= 2`. At `m = 3` the minimum simplifies to `1 - 2/b`. Woryna’s separate value `xi_{2,3} = 1/6` lies outside C1.
- **J. Xu, Z. Zheng, K. Tian, and M. Chen**, *"Two properties of prefix codes and uniquely decodable codes"* (`https://doi.org/10.1007/s10623-023-01253-1`, *Des. Codes Cryptogr.* 91 (2023), 3321--3330) — The paper credits Lemma 2 for the counting step `|UD| <= |I|`. In the proof of C1, `udN_le_prN_const` derives the equal-length bound directly by applying unique decodability to singleton index lists. Theorem 2 gives a separate lower bound for `D/2`-sequences (even `D`, `m >= 3`).
- **A. Ehrenfeucht and G. Rozenberg**, *"Each regular code is included in a maximal regular code"* (`https://doi.org/10.1051/ita/1986200100891`, *RAIRO Inform. Théor. Appl.* 20 (1986), no. 1, 89--96) — The proofs of C5 and C6 adapt the unbordered-word construction of Theorem 1 and Claim 1. Lean splits a factorization in `ext_injective`, allowing proper borders and common factors shorter than `k` for `k >= 1` and `3k <= |w| + 2`. The estimate `card_not_extending_le` bounds the number of failed extensions.
- **M. P. Schützenberger and R. S. Marcus**, *"Full decodable code-word sets"* (`https://doi.org/10.1109/tit.1959.1057477`, *IRE Trans. Inform. Theory* 5 (1959), no. 1, 12--15) — The proofs of C5 and C6 adapt the unbordered extension word of Theorem IV. Lean uses a common length threshold for proper borders and shared factors in `ext_injective`, then bounds the number of failed extensions in `card_not_extending_le`.
- **B. McMillan**, *"Two inequalities implied by unique decipherability"* (`https://doi.org/10.1109/tit.1956.1056818`, *IRE Trans. Inform. Theory* 2 (1956), no. 4, 115--116) — For C12 (`admissibility_iffs`), `kr_le_one_of_injective` transfers the Kraft–McMillan inequality from Mathlib’s `IsUniquelyDecodable` theorem for sets to finite indexed tuples. This gives the necessary Kraft bound for uniquely decodable codes over alphabets of size at least two.
- **R. Chandelkar and S. S. Chadha**, *"Quadratic bounds for uncompletable words and matrix mortality"* (`arXiv:2609.30817`, 2026) — Related work found in the prior-work search: a quadratic bound on the length of an uncompletable word for an incomplete uniquely decipherable code. It bears on the extension lemma, not on the prefix-code ratio (read depth: not recorded by the search, so it counts as not read).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
