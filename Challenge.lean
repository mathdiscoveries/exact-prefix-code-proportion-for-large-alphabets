/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExactPrefixCodeProportionForLargeAlphabets

open scoped BigOperators

/- We label an alphabet of size b by Fin b. The paper's numbered results
   about b assume or imply b ≥ 2. Some helper identities hold for every natural b.
   Real infima of empty sets and real quotients with zero denominator have value zero.
   Natural subtraction truncates at zero. Exponent differences below are nonnegative
   on their stated ranges. The difference in the base of the printed formula is real. -/

/-- A length profile is a nonempty ordered tuple of positive word lengths. -/
structure Profile where
  size : ℕ+
  length : Fin (size : ℕ) → ℕ+

/-- A code assigns a word of the prescribed length to each index in the profile. -/
abbrev Code (b : ℕ) (L : Profile) :=
  (i : Fin (L.size : ℕ)) → {w : List (Fin b) // w.length = (L.length i : ℕ)}

/-- Uniquely decodable codes have injective concatenation on finite lists of indices. -/
def udCodes (b : ℕ) (L : Profile) : Set (Code b L) :=
  {c | Function.Injective (fun indices : List (Fin (L.size : ℕ)) =>
    indices.flatMap (fun i => (c i).val))}

/-- Prefix codes allow a word to be a prefix of another only at equal indices. -/
def prefixCodes (b : ℕ) (L : Profile) : Set (Code b L) :=
  {c | ∀ i j : Fin (L.size : ℕ),
    (∃ suffix : List (Fin b), (c i).val ++ suffix = (c j).val) → i = j}

/-- The inclusion in the definitions states that every prefix code is uniquely decodable. -/
theorem prefixCodes_subset_udCodes {b : ℕ} (hb : 2 ≤ b) (L : Profile) :
    prefixCodes b L ⊆ udCodes b L := by sorry

/-- The Kraft sum is the sum of b^(-a) over all indexed word lengths a. -/
def kraft (b : ℕ) (L : Profile) : ℝ :=
  ∑ i : Fin (L.size : ℕ), 1 / (b : ℝ) ^ (L.length i : ℕ)

/-- A profile is admissible when its Kraft sum is at most one. -/
def Admissible (b : ℕ) (L : Profile) : Prop :=
  kraft b L ≤ 1

/-- The equivalences in the definitions characterize admissibility by either code set. -/
theorem admissibility_iffs {b : ℕ} (hb : 2 ≤ b) (L : Profile) :
    ((udCodes b L).Nonempty ↔ (prefixCodes b L).Nonempty) ∧
      ((prefixCodes b L).Nonempty ↔ Admissible b L) := by sorry

/-- On admissible profiles, rho is the number of prefix codes divided by the number of UD codes. -/
def rho (b : ℕ) (L : Profile) : ℝ :=
  ((prefixCodes b L).ncard : ℝ) / ((udCodes b L).ncard : ℝ)

/-- The infimum of rho over admissible profiles of exactly m words. -/
def xi (b m : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ L : Profile, (L.size : ℕ) = m ∧ Admissible b L ∧ x = rho b L}

/-- The minimum over positive j < m, expressed as a finite infimum (zero for an empty range). -/
def indexMin (m : ℕ) (f : ℕ+ → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ j : ℕ+, (j : ℕ) < m ∧ x = f j}

/-- The printed minimum of the powers (1 − j/b)^(m − j). -/
def printedMinimum (b m : ℕ) : ℝ :=
  indexMin m fun j => (1 - ((j : ℕ) : ℝ) / (b : ℝ)) ^ (m - (j : ℕ))

/-- Theorem A gives the exact infimum for m ≥ 2 and b ≥ m. -/
theorem theoremA {b m : ℕ} (hm : 2 ≤ m) (hb : m ≤ b) :
    xi b m = printedMinimum b m := by sorry

/-- The first sentence of Proposition S gives the signs of the printed minimum and xi. -/
theorem propositionS_sign {b m : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b) (hbm : b ≤ m - 1) :
    printedMinimum b m ≤ 0 ∧ 0 < xi b m := by sorry

/-- The second sentence of Proposition S characterizes equality by b ≥ m. -/
theorem propositionS_iff {b m : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) :
    (xi b m = printedMinimum b m) ↔ m ≤ b := by sorry

/-- Theorem B gives the exact infimum for five binary words. -/
theorem theoremB : xi 2 5 = 1 / 160 := by sorry

/-- Theorem R reduces the infimum for m + 1 words to profiles of m words with Kraft sum < 1. -/
theorem theoremR {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    xi b (m + 1) =
      sInf {x : ℝ | ∃ L : Profile, (L.size : ℕ) = m ∧ kraft b L < 1 ∧
        x = (1 - kraft b L) * rho b L} := by sorry

/-- Theorem 1 gives an upper bound on the infimum for `|P| + t` words when `b ≥ 2`,
`P` is a nonempty profile with Kraft sum strictly below one, and `t ≥ 1`. -/
theorem theoremOne {b t : ℕ} (hb : 2 ≤ b) (P : Profile) (hP : kraft b P < 1) (ht : 1 ≤ t) :
    xi b ((P.size : ℕ) + t) ≤ (1 - kraft b P) ^ t * rho b P := by sorry

/-- The staircase count is the number of binary UD codes of ordered lengths 1 through j. -/
def staircaseCount (j : ℕ+) : ℕ :=
  (udCodes 2 ⟨j, fun i => ⟨i.val + 1, Nat.zero_lt_succ i.val⟩⟩).ncard

/-- Theorem 4 bounds the staircase count from below for every positive j. -/
theorem theoremFour_count (j : ℕ+) : 2 ^ (j : ℕ) ≤ staircaseCount j := by sorry

/-- Theorem 4 gives the three inequalities for the binary infimum and the staircase minimum. -/
theorem theoremFour_bounds {m : ℕ} (hm : 2 ≤ m) :
    let M := indexMin m fun j =>
      1 / (2 : ℝ) ^ ((j : ℕ) * (m - 1 - (j : ℕ))) / (staircaseCount j : ℝ)
    1 / (2 : ℝ) ^ (m * (m - 1) / 2) ≤ xi 2 m ∧
      xi 2 m ≤ M ∧ M ≤ 1 / (2 : ℝ) ^ (m ^ 2 / 4) := by sorry

/-- Theorem 4 gives the strict factorial bound for every m ≥ 5. -/
theorem theoremFour_factorial {m : ℕ} (hm : 5 ≤ m) :
    xi 2 m < 1 / (Nat.factorial m : ℝ) := by sorry

/-- The slack factor at i uses the quotient and remainder on dividing i by b − 1. -/
def slack (b i : ℕ) : ℝ :=
  let q := i / (b - 1)
  let r := i % (b - 1)
  ((b : ℝ) - (r : ℝ)) / (b : ℝ) ^ (q + 1)

/-- Theorem 6 bounds xi by the slack product and by the power for every allowed k. -/
theorem theoremSix {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (k : ℕ) (hk : (b - 1) * k < m) :
    (∏ i ∈ Finset.range (m - 1), slack b (i + 1)) ≤ xi b m ∧
      xi b m ≤ 1 / (b : ℝ) ^ (k * (m - (b - 1) * k)) := by sorry

end ExactPrefixCodeProportionForLargeAlphabets
