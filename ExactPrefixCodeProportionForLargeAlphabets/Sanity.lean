/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactPrefixCodeProportionForLargeAlphabets.Main

set_option autoImplicit false

/-! Tests of the Spec definitions: non-vacuity of the hypotheses of every
theorem with binders, and for each definition a value it must take and a value
it must not take. -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

/-! ### Profiles used below -/

/-- One word of length `1`. -/
def sOne : Profile := ⟨1, fun _ => 1⟩
/-- Two words of length `1`. -/
def sTwo : Profile := ⟨2, fun _ => 1⟩
/-- Three words of length `1`. -/
def sThree : Profile := ⟨3, fun _ => 1⟩
/-- Lengths `(1, 2)`. -/
def sStair : Profile := ⟨2, fun i => ⟨i.val + 1, Nat.succ_pos _⟩⟩
/-- Lengths `(3, 2, 1)`. -/
def sCore : Profile := ⟨3, fun i => ⟨3 - i.val, by
  have h : i.val < 3 := i.isLt
  omega⟩⟩


/-! ### Kraft sums and admissibility -/

theorem kraft_sOne : kraft 2 sOne = 1 / 2 := by
  rw [kraft_eq, show sOne.list = [1] from rfl]; simp only [K_cons, K_nil]; norm_num

theorem kraft_sTwo : kraft 2 sTwo = 1 := by
  rw [kraft_eq, show sTwo.list = [1, 1] from rfl]; simp only [K_cons, K_nil]; norm_num

theorem kraft_sThree : kraft 2 sThree = 3 / 2 := by
  rw [kraft_eq, show sThree.list = [1, 1, 1] from rfl]; simp only [K_cons, K_nil]; norm_num

theorem kraft_sTwo_ne : kraft 2 sTwo ≠ 1 / 2 := by
  rw [kraft_sTwo]; norm_num

theorem kraft_sCore : kraft 2 sCore = 7 / 8 := by
  rw [kraft_eq, show sCore.list = [3, 2, 1] from rfl]; exact K_core.2.2.2.2.2.2.1

/-- Kraft sum exactly `1` is admissible. -/
theorem admissible_sTwo : Admissible 2 sTwo := by
  rw [Admissible, kraft_sTwo]

theorem not_admissible_sThree : ¬ Admissible 2 sThree := by
  rw [Admissible, kraft_sThree]; norm_num

/-! ### Codes -/

/-- The words `0` and `1`. -/
def codeGood : Code 2 sTwo := fun i => ⟨[⟨i.val, i.isLt⟩], rfl⟩
/-- The word `0` at both indices. -/
def codeEqual : Code 2 sTwo := fun _ => ⟨[0], rfl⟩
/-- The words `0` and `01`. -/
def codeSuffix : Code 2 sStair := fun i =>
  ⟨if i.val = 0 then [0] else [0, 1], by
    have h : i.val < 2 := i.isLt
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h <;> simp [sStair, h]⟩

theorem codeGood_prefix : codeGood ∈ prefixCodes 2 sTwo := by
  rintro i j ⟨s, hs⟩
  have : (⟨i.val, i.isLt⟩ : Fin 2) = ⟨j.val, j.isLt⟩ := by
    have h := congrArg List.head? hs
    simpa [codeGood] using h
  exact Fin.ext (Fin.mk.inj_iff.mp this)

theorem codeGood_ud : codeGood ∈ udCodes 2 sTwo :=
  prefixCodes_subset_udCodes le_rfl _ codeGood_prefix

/-- Equal words at two indices are a legal code tuple, but not a prefix code. -/
theorem codeEqual_not_prefix : codeEqual ∉ prefixCodes 2 sTwo := by
  intro h
  have := h (0 : Fin 2) (1 : Fin 2) ⟨[], rfl⟩
  exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

/-- Equal words at two indices are not uniquely decodable. -/
theorem codeEqual_not_ud : codeEqual ∉ udCodes 2 sTwo := by
  intro h
  have := h (a₁ := [(0 : Fin 2)]) (a₂ := [(1 : Fin 2)]) rfl
  exact absurd this (by decide)

/-- `(0, 01)` is uniquely decodable and not a prefix code. -/
theorem codeSuffix_ud : codeSuffix ∈ udCodes 2 sStair := by
  rw [mem_udCodes]
  change Function.Injective (cat fun i : Fin 2 =>
    if i.val = 0 then ([0] : List (Fin 2)) else [0, 1])
  exact Dangling.injective (D := [[1]])
    ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem codeSuffix_not_prefix : codeSuffix ∉ prefixCodes 2 sStair := by
  intro h
  have := h (0 : Fin 2) (1 : Fin 2) ⟨[1], rfl⟩
  exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

/-- Unique decodability as in the text: comparison of nonempty products only. -/
theorem mem_udCodes_iff_nonempty {b : ℕ} {L : Profile} (c : Code b L) :
    c ∈ udCodes b L ↔ ∀ s t : List (Fin (L.size : ℕ)), s ≠ [] → t ≠ [] →
      s.flatMap (fun i => (c i).val) = t.flatMap (fun i => (c i).val) → s = t := by
  constructor
  · intro h s t _ _ hst
    exact h hst
  · intro h s t hst
    have h0 : ∀ u : List (Fin (L.size : ℕ)),
        u.flatMap (fun i => (c i).val) = [] → u = [] := by
      intro u hu
      cases u with
      | nil => rfl
      | cons i u =>
        rw [List.flatMap_cons, List.append_eq_nil_iff] at hu
        have h1 := (c i).property
        rw [hu.1] at h1
        have := (L.length i).pos
        simp at h1
        omega
    have hst' : s.flatMap (fun i => (c i).val) = t.flatMap (fun i => (c i).val) := hst
    by_cases hs : s = []
    · subst hs
      exact (h0 t hst'.symm).symm
    · by_cases ht : t = []
      · subst ht
        exact absurd (h0 s hst') hs
      · exact h s t hs ht hst'

/-! ### Counts, ratio, infimum -/

theorem ncard_udCodes_sCore : (udCodes 2 sCore).ncard = 20 := by
  have h := ncard_udCodes 2 sCore
  rw [show sCore.list = [3, 2, 1] from rfl, ud_321] at h
  exact_mod_cast h

theorem ncard_prefixCodes_sCore : (prefixCodes 2 sCore).ncard = 8 := by
  have h := ncard_prefixCodes 2 sCore
  rw [show sCore.list = [3, 2, 1] from rfl, pr_core.2.2.2.2.2.2.1] at h
  exact_mod_cast h

theorem rho_sCore : rho 2 sCore = 2 / 5 := by
  rw [rho, ncard_udCodes_sCore, ncard_prefixCodes_sCore]; norm_num

theorem rho_sCore_ne_one : rho 2 sCore ≠ 1 := by
  rw [rho_sCore]; norm_num

/-- `xi` is the greatest lower bound: no default value of `sInf` is used. -/
theorem xi_isGLB {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    IsGLB {x : ℝ | ∃ L : Profile, (L.size : ℕ) = m ∧ Admissible b L ∧ x = rho b L}
      (xi b m) := by
  refine isGLB_csInf ?_ ⟨0, ?_⟩
  · refine ⟨_, ofList (List.replicate m (m + 1)) (pos_replicate _ _ (by omega))
      (List.ne_nil_of_length_pos (by simp; omega)), ?_, ?_, rfl⟩
    · exact List.length_replicate
    · rw [Admissible, kraft_eq, ofList_list]
      exact (K_replicate_lt hb m).le
  · rintro x ⟨L, _, _, rfl⟩
    rw [rho_eq]
    exact ρ_nonneg b _

/-- For b ≥ 2 and an admissible profile, the denominator of `rho` is positive. -/
theorem ncard_udCodes_pos {b : ℕ} (hb : 2 ≤ b) {L : Profile} (h : Admissible b L) :
    0 < (udCodes b L).ncard := by
  rw [Admissible, kraft_eq] at h
  have := ud_pos hb L.pos h
  rw [← ncard_udCodes] at this
  exact_mod_cast this

theorem indexMin_two (g : ℕ+ → ℝ) : indexMin 2 g = g 1 := by
  apply le_antisymm
  · exact indexMin_le g 1 (by simp)
  · refine le_indexMin le_rfl fun j hj => ?_
    have : j = 1 := PNat.eq (by have := j.pos; rw [PNat.one_coe]; omega)
    rw [this]

theorem indexMin_two_ne : indexMin 2 (fun j => (j : ℝ)) ≠ 0 := by
  rw [indexMin_two]; norm_num

/-- The empty range gives the value zero. -/
theorem indexMin_one (g : ℕ+ → ℝ) : indexMin 1 g = 0 := by
  rw [indexMin]
  have : {x : ℝ | ∃ j : ℕ+, (j : ℕ) < 1 ∧ x = g j} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, _⟩
    have := j.pos
    omega
  rw [this, Real.sInf_empty]

theorem printedMinimum_two_two : printedMinimum 2 2 = 1 / 2 := by
  rw [printedMinimum, indexMin_two]; norm_num

theorem xi_two_two : xi 2 2 = 1 / 2 := by
  rw [theoremA le_rfl le_rfl, printedMinimum_two_two]

theorem xi_two_two_ne_one : xi 2 2 ≠ 1 := by
  rw [xi_two_two]; norm_num

/-- Below `b = m` the printed minimum is not the infimum. -/
theorem xi_two_three_ne : xi 2 3 ≠ printedMinimum 2 3 := by
  intro h
  exact absurd ((propositionS_iff (by norm_num) le_rfl).mp h) (by norm_num)

theorem staircaseCount_three : staircaseCount 3 = 20 := by
  have h := staircaseCount_eq 3
  have h' : (staircaseCount 3 : ℝ) = 20 := h.trans ud_321
  exact_mod_cast h'

theorem staircaseCount_three_ne : staircaseCount 3 ≠ 2 ^ 3 := by
  rw [staircaseCount_three]; norm_num

theorem slack_values : slack 2 1 = 1 / 2 ∧ slack 3 1 = 2 / 3 ∧ slack 3 2 = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [slack]

theorem slack_three_two_ne : slack 3 2 ≠ 1 / 9 := by
  rw [slack_values.2.2]; norm_num

/-! ### Hypotheses that hold, and fail, at given values -/

theorem prefixCodes_subset_udCodes_witness :
    ∃ (b : ℕ) (_ : 2 ≤ b) (L : Profile), (prefixCodes b L).Nonempty :=
  ⟨2, le_rfl, sTwo, codeGood, codeGood_prefix⟩

theorem admissibility_iffs_witness :
    ∃ (b : ℕ) (_ : 2 ≤ b), (∃ L : Profile, Admissible b L) ∧
      ∃ L : Profile, ¬ Admissible b L :=
  ⟨2, le_rfl, ⟨sTwo, admissible_sTwo⟩, ⟨sThree, not_admissible_sThree⟩⟩

theorem theoremR_witness : ∃ (b m : ℕ), 2 ≤ b ∧ 1 ≤ m ∧
    ∃ L : Profile, (L.size : ℕ) = m ∧ kraft b L < 1 :=
  ⟨2, 1, le_rfl, le_rfl, sOne, rfl, by rw [kraft_sOne]; norm_num⟩

theorem theoremOne_witness : ∃ (b t : ℕ) (P : Profile),
    2 ≤ b ∧ kraft b P < 1 ∧ 1 ≤ t :=
  ⟨2, 2, sCore, le_rfl, by rw [kraft_sCore]; norm_num, by norm_num⟩

theorem theoremFour_count_witness : ∃ j : ℕ+, 2 ^ (j : ℕ) ≤ staircaseCount j :=
  ⟨3, theoremFour_count 3⟩

/-! ### Non-vacuity of hypotheses

One witness for the hypotheses of each Spec theorem with binders. -/

theorem prefixCodes_subset_udCodes_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (_ : Profile), True := ⟨2, le_rfl, sTwo, trivial⟩

theorem admissibility_iffs_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (_ : Profile), True := ⟨2, le_rfl, sTwo, trivial⟩

theorem theoremA_nonvacuous :
    ∃ (b : ℕ) (m : ℕ) (_ : 2 ≤ m) (_ : m ≤ b), True := ⟨2, 2, le_rfl, le_rfl, trivial⟩

theorem propositionS_sign_nonvacuous :
    ∃ (b : ℕ) (m : ℕ) (_ : 3 ≤ m) (_ : 2 ≤ b) (_ : b ≤ m - 1), True :=
  ⟨2, 3, le_rfl, le_rfl, le_rfl, trivial⟩

theorem propositionS_iff_nonvacuous :
    ∃ (b : ℕ) (m : ℕ) (_ : 2 ≤ m) (_ : 2 ≤ b), True := ⟨2, 2, le_rfl, le_rfl, trivial⟩

theorem theoremR_nonvacuous :
    ∃ (b : ℕ) (m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m), True := ⟨2, 1, le_rfl, le_rfl, trivial⟩

theorem theoremOne_nonvacuous :
    ∃ (b : ℕ) (t : ℕ) (_ : 2 ≤ b) (P : Profile) (_ : kraft b P < 1) (_ : 1 ≤ t), True :=
  ⟨2, 2, le_rfl, sCore, by rw [kraft_sCore]; norm_num, by norm_num, trivial⟩

theorem theoremFour_count_nonvacuous : ∃ (_ : ℕ+), True := ⟨3, trivial⟩

theorem theoremFour_bounds_nonvacuous : ∃ (m : ℕ) (_ : 2 ≤ m), True := ⟨2, le_rfl, trivial⟩

theorem theoremFour_factorial_nonvacuous : ∃ (m : ℕ) (_ : 5 ≤ m), True := ⟨5, le_rfl, trivial⟩

theorem theoremSix_nonvacuous :
    ∃ (b : ℕ) (m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (k : ℕ) (_ : (b - 1) * k < m), True :=
  ⟨3, 3, by norm_num, by norm_num, 1, by norm_num, trivial⟩

end ExactPrefixCodeProportionForLargeAlphabets
