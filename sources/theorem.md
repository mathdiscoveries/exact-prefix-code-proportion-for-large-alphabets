# Frozen statement: exact-prefix-code-proportion-for-large-alphabets (P1)

Frozen 2026-11-30 by the pod manager. Source: `shadow/IT-allm/statement-v2.md`
(028280a) with `statement.md`, `proof.md`, `threshold/proof.md` and `errata.md`
in the same folder. Proof: `object/proof.md`. Changes after the freeze go
through the pod manager and are logged at the foot of this file.

## Definitions (Woryna 2018, arXiv:1804.02531; his n is our b)

- Alphabet A with |A| = b, b >= 2.
- A length profile is an ORDERED tuple L = (a_1, ..., a_m) of positive
  integers, m >= 1.
- A code with profile L is an ordered tuple (v_1, ..., v_m) of words over A
  with |v_i| = a_i. Codes are sequences, not sets.
- It is uniquely decodable (UD) if v_{i_1}...v_{i_t} = v_{j_1}...v_{j_s}
  forces t = s and i_k = j_k for all k. It is a prefix code if v_i is a
  prefix of v_j only for i = j (so equal words at different indices are
  excluded).
- UD_b(L), PR_b(L): the sets of such codes; PR_b(L) is contained in UD_b(L).
- K_b(L) = sum_i b^{-a_i}. By Kraft-McMillan UD_b(L) is nonempty iff
  PR_b(L) is nonempty iff K_b(L) <= 1. Such L are admissible.
- rho_b(L) = |PR_b(L)| / |UD_b(L)| for admissible L.
- xi_{b,m} = inf { rho_b(L) : L an admissible profile of m words }.

## Headline

**Theorem A (all m, alphabets with b >= m).** For every m >= 2 and every
b >= m,

  xi_{b,m} = min_{1 <= j <= m-1} (1 - j/b)^{m-j}.

**Proposition S (the printed formula stops at b = m).** For m >= 3 and
2 <= b <= m - 1, min_{1 <= j <= m-1} (1 - j/b)^{m-j} <= 0 < xi_{b,m}. So for
m >= 2 and b >= 2 the formula of Theorem A, with the minimum over
1 <= j <= m - 1 as printed, holds if and only if b >= m.

**Theorem B.** xi_{2,5} = 1/160.

## Supporting statements (proved, not headline)

- **Theorem R (longest-word reduction).** For b >= 2 and m >= 1,
  xi_{b,m+1} = inf { (1 - K_b(L)) rho_b(L) : |L| = m, K_b(L) < 1 }.
  The same statement as Theorem B of the sibling pod
  four-word-prefix-code-proportion-on-every-finite; it came from
  explore-inventor (GPT).
- **Theorem 1 (core bound).** If P is a nonempty profile with K_b(P) < 1 and
  t >= 1, then xi_{b,|P|+t} <= (1 - K_b(P))^t rho_b(P).
- **Theorem 4 (binary, all m).** With S_j = |UD_2((1,2,...,j))| >= 2^j, for
  every m >= 2, 2^{-m(m-1)/2} <= xi_{2,m} <= min_{1<=j<m} 2^{-j(m-1-j)}/S_j
  <= 2^{-floor(m^2/4)}; and xi_{2,m} < 1/m! for every m >= 5.
- **Theorem 6 (all b, all m).** prod_{i=1}^{m-1} s_{b,i} <= xi_{b,m} <=
  b^{-k(m-(b-1)k)} for every k >= 0 with (b-1)k < m, where
  s_{b,i} = (b - r)/b^{q+1} for i = q(b-1) + r, 0 <= r < b-1.

## Not part of the claim

- Theorem 3 of the source (computed cells xi_{2,6}, ..., xi_{2,10}): no
  second check, never a headline.
- Conjecture C of the source (comb cores): a conjecture.
- Remarks (a) and (b) of section 8 of the source proof.
- The line b = m - 1 (`threshold/addendum.md` of the source).
- No value is claimed for b < m other than (b,m) = (2,5). No attainment,
  non-attainment or uniqueness claim is made.

## The printed question and the ceiling on wording

Woryna, arXiv:1804.02531, p. 5 (section 1), read by the pod manager in the arXiv
text: "In particular, for every n >= 2 and m >= 3 the question about the
exact value of xi_{n,m} is open, and we have only the bounds from Theorems
2-4." (n is our b.)

Ceiling: "settles Woryna's exact-value question for b >= m (all m >= 2) and
for (b,m) = (2,5)". Never "settles Woryna's question". The range b < m is
open apart from these cells: (2,3) (Woryna 2020), (2,4) and (3,4) (sibling
pod, stated separately) and (2,5) (here).

Inside b >= m these values were already known: m = 2 (Woryna 2018,
Corollary 5); m = 3 (Woryna 2020: (b-2)/b for b > 2); m = 4 (sibling pod).
Theorem A at m = 2, 3, 4 must agree with them: 1 - 1/b; 1 - 2/b for b >= 3;
(1 - 2/b)^2 for b >= 4, where b = 4 is a tie with 1 - 3/b.

## Credits required in every write-up

- Woryna 2018, Theorem 4: for n >= m its bound is 1 - (m-1)/n, the j = m-1
  term of Theorem A (his profiles differ). Corollary 5: the case m = 2.
  Formula (3): the count |PR_b(L)|. Proposition 1: the least slack used in
  Theorem 6. Theorem 2 already has 2^{-m(m-1)/2} for profiles with distinct
  lengths.
- Woryna 2020 (arXiv:2005.00301): the case m = 3.
- Xu, Zheng, Tian, Chen, DCC 91 (2023): cited beside Woryna for the counting
  step |UD| <= |injective codes|; their theorem gives no case of ours.
- Lemma 2 is a quantitative form of a classical step
  (Schutzenberger-Marcus 1959, Theorem IV; Ehrenfeucht-Rozenberg 1986, Claim
  1). "Unbordered" is relaxed to "no border of length at least k", so that
  the admissible words have share tending to 1. That form was not found in
  the sources read. Berstel-Perrin-Reutenauer [to check]; Restivo 1981
  [to check]. The marked-word device and "factor of C*" are not ours.
- Open [to check]: the third Google Scholar citer of Woryna 2018
  (unidentified); OpenAlex (not searched so far).

## Change log

- 2026-11-30 22:4xZ: frozen (pod manager).
