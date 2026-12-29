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

/-- The Kraft sum is the sum of b^(-a) over all indexed word lengths a. -/
def kraft (b : ℕ) (L : Profile) : ℝ :=
  ∑ i : Fin (L.size : ℕ), 1 / (b : ℝ) ^ (L.length i : ℕ)

/-- A profile is admissible when its Kraft sum is at most one. -/
def Admissible (b : ℕ) (L : Profile) : Prop :=
  kraft b L ≤ 1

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

/-- The staircase count is the number of binary UD codes of ordered lengths 1 through j. -/
def staircaseCount (j : ℕ+) : ℕ :=
  (udCodes 2 ⟨j, fun i => ⟨i.val + 1, Nat.zero_lt_succ i.val⟩⟩).ncard

/-- The slack factor at i uses the quotient and remainder on dividing i by b − 1. -/
def slack (b i : ℕ) : ℝ :=
  let q := i / (b - 1)
  let r := i % (b - 1)
  ((b : ℝ) - (r : ℝ)) / (b : ℝ) ^ (q + 1)

end ExactPrefixCodeProportionForLargeAlphabets
