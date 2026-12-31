/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.InformationTheory.Coding.KraftMcMillan
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FunProp

set_option autoImplicit false

/-! Algebra for Steps 1 to 5 of Theorem A (Theorem 1, §3.2 in the companion paper). -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

theorem weierstrass {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ t i) (h1 : ∀ i ∈ s, t i ≤ 1) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have iha := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs : 0 ≤ ∑ i ∈ s, t i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ha0 := h0 a (Finset.mem_insert_self _ _)
    have ha1 := h1 a (Finset.mem_insert_self _ _)
    nlinarith [mul_le_mul_of_nonneg_left iha (sub_nonneg.mpr ha1)]

/-- The tail product: `∏_{q=1}^r (1 - q y) ≥ 1 - r(r+1)/2 · y`. -/
theorem tail_prod (r : ℕ) (y : ℝ) (hy : 0 ≤ y) (hr : r * y ≤ 1) :
    1 - (r : ℝ) * (r + 1) / 2 * y ≤
      ∏ q ∈ Finset.range r, (1 - ((q : ℝ) + 1) * y) := by
  have hs : ∀ n : ℕ, ∑ q ∈ Finset.range n, ((q : ℝ) + 1) * y =
      (n : ℝ) * (n + 1) / 2 * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [← hs]
  apply weierstrass
  · intro q _; positivity
  · intro q hq
    rw [Finset.mem_range] at hq
    have : ((q : ℝ) + 1) ≤ r := by exact_mod_cast hq
    nlinarith

theorem bonferroni_two (r : ℕ) (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (1 - y) ^ r ≤ 1 - r * y + r * (r - 1) / 2 * y ^ 2 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hn : (0 : ℝ) ≤ n * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        nlinarith
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    have hy3 : 0 ≤ (n : ℝ) * (n - 1) * y ^ 3 := by positivity
    push_cast
    nlinarith

/-- The difference of squares supplies a lower bound for the denominator in `phi_ge`. -/
theorem sq_sub_sq_le (B J : ℝ) (hJ : 0 ≤ J) (hB : 1 ≤ B) (hJB : J ≤ B) :
    ∀ n : ℕ, B ^ 2 - J ^ 2 ≤ B ^ (n + 2) - J ^ (n + 2) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ B ^ (n + 2) - J ^ (n + 2) := by
      have := pow_le_pow_left₀ hJ hJB (n + 2); linarith
    have h2 : 0 ≤ J ^ (n + 2) * (B - J) := by
      have : 0 ≤ J ^ (n + 2) := by positivity
      exact mul_nonneg this (by linarith)
    have e : B ^ (n + 1 + 2) - J ^ (n + 1 + 2) =
        B * (B ^ (n + 2) - J ^ (n + 2)) + J ^ (n + 2) * (B - J) := by ring
    nlinarith [mul_le_mul_of_nonneg_right hB h1]

/-- Step 2, with `φ n = (b^n - A)/(b^n - j^n)`. -/
theorem phi_ge (B J A : ℝ) (n : ℕ) (hJ : 0 ≤ J) (hB : 1 ≤ B) (hJB : J < B)
    (hpow : J ^ 2 ≤ J ^ (n + 2)) :
    min 1 ((B ^ 2 - A) / (B ^ 2 - J ^ 2)) ≤
      (B ^ (n + 2) - A) / (B ^ (n + 2) - J ^ (n + 2)) := by
  have hD := sq_sub_sq_le B J hJ hB hJB.le n
  have hD2 : 0 < B ^ 2 - J ^ 2 := by nlinarith
  have hDn : 0 < B ^ (n + 2) - J ^ (n + 2) := by linarith
  by_cases hA : A ≤ J ^ (n + 2)
  · refine le_trans (min_le_left _ _) ?_
    rw [le_div_iff₀ hDn]; linarith
  · push Not at hA
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ hD2 hDn]
    have hu : 0 ≤ A - J ^ (n + 2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hD hu,
      mul_nonneg (sub_nonneg.mpr hpow) hDn.le]

/-- Step 3. -/
theorem phi_two_ge_one (S J r : ℝ) (hr : 0 ≤ r) (hS : r + 1 ≤ S)
    (hJ : r + 1 ≤ J) :
    1 ≤ ((S + J) ^ 2 - r * (r + 1) * (S + J) / (2 * S)) /
      ((S + J) ^ 2 - J ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hD : 0 < (S + J) ^ 2 - J ^ 2 := by nlinarith
  rw [le_div_iff₀ hD, one_mul]
  have : r * (r + 1) * (S + J) / (2 * S) ≤ J ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ J ^ 2 - r * (r + 1) := by nlinarith
    have h2 : 0 ≤ S * J - r * (r + 1) := by nlinarith
    nlinarith [mul_nonneg hS0.le h1, mul_nonneg (by linarith : (0 : ℝ) ≤ J) h2]
  linarith

/-- Step 4: `F(j) ≥ (1 - 1/s)^r`. -/
theorem step_four (S J : ℝ) (r : ℕ) (hr : 1 ≤ r) (hS : (r : ℝ) + 1 ≤ S)
    (hJ : 0 ≤ J) (hJr : J ≤ r) :
    (1 - 1 / S) ^ r ≤
      (2 * S * (S + J) - r * (r + 1)) / (2 * S * (S + 2 * J)) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hS0 : 0 < S := by linarith
  have hy1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  refine le_trans (bonferroni_two r (1 / S) (by positivity) hy1) ?_
  have hB : 1 - (r : ℝ) * (1 / S) + r * (r - 1) / 2 * (1 / S) ^ 2 =
      (2 * S ^ 2 - 2 * r * S + r * (r - 1)) / (2 * S ^ 2) := by
    field_simp
  rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 ≤ S * (2 * ((r - J) * S * (S - r)) +
      2 * (J * r * (S - r + 1))) := by
    have h1 : 0 ≤ (r - J) * S * (S - r) :=
      mul_nonneg (mul_nonneg (by linarith) hS0.le) (by linarith)
    have h2 : 0 ≤ J * r * (S - r + 1) :=
      mul_nonneg (mul_nonneg hJ (by linarith)) (by linarith)
    exact mul_nonneg hS0.le (by linarith)
  nlinarith [key]

/-- Steps 2 to 5 together, for `j` ones, `r ≥ 1` longer words and least longer
length `n + 2`, with `s = b - j ≥ r + 1`. -/
theorem steps_two_to_five (j r s n : ℕ) (hr : 1 ≤ r) (hs : r + 1 ≤ s) :
    let B : ℝ := s + j
    let V : ℝ := (s / B) ^ (r + 1) *
      ((B ^ (n + 2) - r * (r + 1) * B / (2 * s)) /
        (B ^ (n + 2) - (j : ℝ) ^ (n + 2)))
    (1 ≤ j ∧ (s / B) ^ (r + 1) ≤ V) ∨ ((s - 1) / B) ^ r ≤ V := by
  intro B V
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (r : ℝ) + 1 ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hB0 : 0 < B := by simp only [B]; linarith
  have hB1 : 1 ≤ B := by simp only [B]; linarith
  have hJB : (j : ℝ) < B := by simp only [B]; linarith
  have hpow : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (n + 2) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact pow_le_pow_right₀ (by exact_mod_cast hj) (by omega)
  have hσ : 0 < (s : ℝ) / B := by positivity
  have hphi := phi_ge B j (r * (r + 1) * B / (2 * s)) n hj0 hB1 hJB hpow
  set φ₂ := (B ^ 2 - r * (r + 1) * B / (2 * s)) / (B ^ 2 - (j : ℝ) ^ 2) with hφ₂
  have hV : (s / B) ^ (r + 1) * min 1 φ₂ ≤ V :=
    mul_le_mul_of_nonneg_left hphi (by positivity)
  -- Step 4 in product form
  have four : j ≤ r → ((s - 1) / B) ^ r ≤ (s / B) ^ (r + 1) * φ₂ := by
    intro hjr
    have hF := step_four s j r hr hsR hj0 (by exact_mod_cast hjr)
    have e1 : (s / B) ^ (r + 1) * φ₂ = (s / B) ^ r *
        ((2 * s * (s + j) - r * (r + 1)) / (2 * s * (s + 2 * j))) := by
      rw [pow_succ, mul_assoc]
      congr 1
      have hD : B ^ 2 - (j : ℝ) ^ 2 = s * (s + 2 * j) := by simp only [B]; ring
      rw [hφ₂, hD]
      have h2 : (s : ℝ) + 2 * j ≠ 0 := by positivity
      field_simp
      simp only [B]
      ring
    have e2 : ((s - 1) / B) ^ r = (s / B) ^ r * (1 - 1 / (s : ℝ)) ^ r := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  by_cases hjr : j ≤ r
  · by_cases h1 : 1 ≤ φ₂
    · rw [min_eq_left h1, mul_one] at hV
      rcases Nat.eq_zero_or_pos j with hj | hj
      · right
        refine le_trans ?_ hV
        have hB : B = s := by simp only [B, hj]; simp
        rw [hB, div_self hs0.ne', one_pow]
        refine pow_le_one₀ (div_nonneg (by linarith) hs0.le) ?_
        rw [div_le_one hs0]; linarith
      · exact Or.inl ⟨hj, hV⟩
    · right
      rw [min_eq_right (le_of_not_ge h1)] at hV
      exact (four hjr).trans hV
  · left
    have hj : r + 1 ≤ j := by omega
    refine ⟨by omega, ?_⟩
    have h1 : 1 ≤ φ₂ :=
      phi_two_ge_one s j r (by linarith) hsR (by exact_mod_cast hj)
    rwa [min_eq_left h1, mul_one] at hV

end ExactPrefixCodeProportionForLargeAlphabets
