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

/-! Least slack of a Kraft sum below `1` (Theorem 6, lower half). -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

/-- The printed `s_{b,i}`. -/
noncomputable def leastSlack (b i : ℕ) : ℝ :=
  ((b : ℝ) - (i % (b - 1) : ℕ)) / (b : ℝ) ^ (i / (b - 1) + 1)

variable {b : ℕ}

theorem leastSlack_pos (hb : 2 ≤ b) (i : ℕ) : 0 < leastSlack b i := by
  have h := Nat.mod_lt i (show 0 < b - 1 by omega)
  have : ((i % (b - 1) : ℕ) : ℝ) < b := by exact_mod_cast (by omega : i % (b - 1) < b)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  exact div_pos (by linarith) (by positivity)

theorem leastSlack_le_one (hb : 2 ≤ b) (i : ℕ) : leastSlack b i ≤ 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  rw [leastSlack, div_le_one (by positivity), pow_succ]
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (i / (b - 1)) := one_le_pow₀ hb1
  have h2 : (0 : ℝ) ≤ ((i % (b - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem leastSlack_add (hb : 2 ≤ b) (i : ℕ) :
    leastSlack b (i + (b - 1)) = leastSlack b i / b := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [leastSlack, leastSlack, Nat.add_mod_right,
    Nat.add_div_right _ (by omega : 0 < b - 1), div_div]
  rw [pow_succ _ ((i / (b - 1)).succ)]

theorem leastSlack_small {i : ℕ} (hi : i < b - 1) :
    leastSlack b i = ((b : ℝ) - i) / b := by
  rw [leastSlack, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, zero_add, pow_one]

/-- `M` has base-`b` digits `d` in `N` places with digit sum at most `i`. -/
def HasDigits (b N M i : ℕ) : Prop :=
  ∃ d : ℕ → ℕ, (∀ n, d n < b) ∧ ∑ n ∈ Finset.range N, d n * b ^ n = M ∧
    ∑ n ∈ Finset.range N, d n ≤ i

theorem HasDigits.add_pow (hb : 2 ≤ b) {N M i : ℕ} :
    ∀ (g e : ℕ), N = e + g → HasDigits b N M i → M + b ^ e < b ^ N →
      HasDigits b N (M + b ^ e) (i + 1) := by
  intro g
  induction g generalizing M i with
  | zero => intro e hN _ hlt; rw [hN] at hlt; simp at hlt
  | succ g ih =>
    rintro e hN ⟨d, hd, hM, hi⟩ hlt
    have he : e ∈ Finset.range N := by rw [Finset.mem_range]; omega
    have hupd : ∀ x : ℕ,
        (∑ n ∈ Finset.range N, Function.update d e x n * b ^ n) + d e * b ^ e =
          M + x * b ^ e ∧
        (∑ n ∈ Finset.range N, Function.update d e x n) + d e =
          (∑ n ∈ Finset.range N, d n) + x := by
      intro x
      have h1 : ∀ n ∈ (Finset.range N).erase e, Function.update d e x n = d n :=
        fun n hn => Function.update_of_ne (Finset.ne_of_mem_erase hn) _ _
      constructor
      · rw [← hM, ← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _
          (fun n => d n * b ^ n) he,
          Finset.sum_congr rfl fun n hn => by rw [h1 n hn]]
        simp only [Function.update_self]
        ring
      · rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ d he,
          Finset.sum_congr rfl h1]
        simp only [Function.update_self]
        ring
    by_cases hc : d e + 1 < b
    · refine ⟨Function.update d e (d e + 1), ?_, ?_, ?_⟩
      · intro n
        by_cases hn : n = e
        · subst hn; simpa using hc
        · simpa [Function.update_of_ne hn] using hd n
      · have := (hupd (d e + 1)).1; rw [add_mul] at this; omega
      · have := (hupd (d e + 1)).2; omega
    · have hde : d e = b - 1 := by have := hd e; omega
      have h0 := hupd 0
      rw [zero_mul, add_zero, add_zero] at h0
      set M' := ∑ n ∈ Finset.range N, Function.update d e 0 n * b ^ n with hM'
      have hsplit : b ^ (e + 1) = d e * b ^ e + b ^ e := by
        rw [hde, pow_succ]
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp; ring
      have hsum : M + b ^ e = M' + b ^ (e + 1) := by omega
      have hd' : HasDigits b N M' (i - (b - 1)) := by
        refine ⟨Function.update d e 0, ?_, rfl, ?_⟩
        · intro n
          by_cases hn : n = e
          · subst hn; simp; omega
          · simpa [Function.update_of_ne hn] using hd n
        · have := h0.2; omega
      rw [hsum] at hlt ⊢
      obtain ⟨d'', h1, h2, h3⟩ := ih (e + 1) (by omega) hd' hlt
      exact ⟨d'', h1, h2, by omega⟩

theorem hasDigits_sum (hb : 2 ≤ b) (N : ℕ) {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (he : ∀ j ∈ s, e j ≤ N) (h : ∑ j ∈ s, b ^ e j < b ^ N) :
    HasDigits b N (∑ j ∈ s, b ^ e j) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => (by omega : 0 < b), by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.card_insert_of_notMem ha, add_comm (b ^ e a)]
    have hea := he a (Finset.mem_insert_self _ _)
    exact (ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
      (by omega)).add_pow hb (N - e a) (e a) (by omega) (by omega)

theorem HasDigits.slack (hb : 2 ≤ b) :
    ∀ (N M i : ℕ), HasDigits b N M i →
      leastSlack b i * (b : ℝ) ^ N ≤ (b : ℝ) ^ N - M := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  intro N
  induction N with
  | zero =>
    rintro M i ⟨d, _, hM, _⟩
    simp at hM
    subst hM
    simpa using leastSlack_le_one hb i
  | succ N ih =>
    rintro M i ⟨d, hd, hM, hi⟩
    rw [Finset.sum_range_succ] at hM hi
    set M' := ∑ n ∈ Finset.range N, d n * b ^ n with hM'
    have hD := hd N
    have hIH := ih M' (i - d N) ⟨d, hd, rfl, by omega⟩
    have hP : (0 : ℝ) < (b : ℝ) ^ N := by positivity
    have hMR : (M : ℝ) = M' + d N * (b : ℝ) ^ N := by rw [← hM]; push_cast; ring
    have hDR : (d N : ℝ) + 1 ≤ b := by exact_mod_cast hD
    rw [hMR, pow_succ]
    by_cases htop : d N = b - 1
    · have hii : leastSlack b i = leastSlack b (i - d N) / b := by
        rw [← leastSlack_add hb]; congr 1; omega
      have hdN : (d N : ℝ) = b - 1 := by
        rw [htop, Nat.cast_sub (by omega)]; simp
      have e1 : leastSlack b (i - d N) / b * ((b : ℝ) ^ N * b) =
          leastSlack b (i - d N) * (b : ℝ) ^ N := by field_simp
      rw [hii, e1, hdN]
      linarith
    · have hlow : (1 : ℝ) ≤ b - 1 - d N := by
        have : d N + 2 ≤ b := by omega
        have : (d N : ℝ) + 2 ≤ b := by exact_mod_cast this
        linarith
      have key : leastSlack b i * b ≤ b - 1 - d N + leastSlack b (i - d N) := by
        by_cases hsm : i < b - 1
        · rw [leastSlack_small hsm, div_mul_cancel₀ _ hb0.ne']
          rcases Nat.lt_or_ge (d N) i with hlt | hge
          · have : (d N : ℝ) + 1 ≤ i := by exact_mod_cast hlt
            have := leastSlack_pos hb (i - d N)
            linarith
          · have hdi : d N = i := by omega
            have hz : leastSlack b (i - d N) = 1 := by
              rw [hdi, Nat.sub_self, leastSlack_small (by omega)]
              simp [hb0.ne']
            rw [hz, hdi]; linarith
        · have hii : i = (i - (b - 1)) + (b - 1) := by omega
          rw [hii, leastSlack_add hb, div_mul_cancel₀ _ hb0.ne']
          have h1 := leastSlack_le_one hb (i - (b - 1))
          have h2 := leastSlack_pos hb (i - (b - 1) + (b - 1) - d N)
          linarith
      nlinarith [mul_le_mul_of_nonneg_right key hP.le]

/-- A Kraft sum of `i` terms below `1` leaves slack at least `s_{b,i}`. -/
theorem leastSlack_le (hb : 2 ≤ b) {ι : Type*} [Fintype ι] (L : ι → ℕ)
    (hK : ∑ j, ((b : ℝ) ^ L j)⁻¹ < 1) :
    leastSlack b (Fintype.card ι) ≤ 1 - ∑ j, ((b : ℝ) ^ L j)⁻¹ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set N := ∑ j, L j with hN
  have hle : ∀ j, L j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hterm : ∀ j, ((b : ℝ) ^ (N - L j)) = (b : ℝ) ^ N * ((b : ℝ) ^ L j)⁻¹ := by
    intro j
    rw [pow_sub₀ _ hb0.ne' (hle j)]
  have hsum : ((∑ j, b ^ (N - L j) : ℕ) : ℝ) =
      (b : ℝ) ^ N * ∑ j, ((b : ℝ) ^ L j)⁻¹ := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have hP : (0 : ℝ) < (b : ℝ) ^ N := by positivity
  have hlt : ∑ j, b ^ (N - L j) < b ^ N := by
    have : ((∑ j, b ^ (N - L j) : ℕ) : ℝ) < ((b ^ N : ℕ) : ℝ) := by
      rw [hsum]; push_cast; nlinarith
    exact_mod_cast this
  have h := HasDigits.slack hb N _ _ (hasDigits_sum hb N Finset.univ
    (fun j => N - L j) (fun j _ => Nat.sub_le _ _) hlt)
  rw [hsum, Finset.card_univ] at h
  have : leastSlack b (Fintype.card ι) * (b : ℝ) ^ N ≤
      (1 - ∑ j, ((b : ℝ) ^ L j)⁻¹) * (b : ℝ) ^ N := by linarith
  exact le_of_mul_le_mul_right this hP

end ExactPrefixCodeProportionForLargeAlphabets
