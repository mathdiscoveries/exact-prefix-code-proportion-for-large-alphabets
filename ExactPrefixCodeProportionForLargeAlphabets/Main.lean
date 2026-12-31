/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactPrefixCodeProportionForLargeAlphabets.TheoremB
public import ExactPrefixCodeProportionForLargeAlphabets.Slack

set_option autoImplicit false

/-! The statements of the definitions, Proposition S and Theorems 4 and 6.

Scope. With Theorems A and B this settles Woryna's exact-value question
(arXiv:1804.02531, p. 5) for `b ≥ m` (all `m ≥ 2`) and for `(b, m) = (2, 5)`.
No value is claimed here for `b < m` other than `(2, 5)`. In the published
literature read, the range `2 ≤ b < m` remains open apart from `(2, 3)`
(Woryna 2020) and `(2, 5)` (Theorem B here). No claim is made about
attainment, non-attainment or uniqueness of minimizing profiles.

Credits, as in the companion paper.
* Woryna 2018 (arXiv:1804.02531): for `b ≥ m ≥ 2`, Theorem 4 gives the
  `j = m-1` term of Theorem A as an upper bound from the same profiles,
  with `m-1` initial lengths equal to one and one long word. Corollary 5 is the case `m = 2`;
  formula (3) is the count of prefix codes; Proposition 1 is the least slack
  used in Theorem 6; Theorem 2 has `2^{-m(m-1)/2}` for distinct lengths.
* Woryna 2017 (arXiv:1608.08381), §3.2: the exact count of uniquely decodable codes for `(a,…,a,c)`
  with `a` dividing `c`, including the unit-length case above (formula (11) of the 2018 paper).
* Woryna 2020 (arXiv:2005.00301): the case `m = 3`.
* Xu, Zheng, Tian, Chen (DCC 91, 2023): cited beside Woryna for the counting
  step `|UD| ≤ |injective codes|`.
* The extension lemma is a quantitative form of a classical step
  (Schützenberger and Marcus 1959; Ehrenfeucht and Rozenberg 1986).

The proofs follow the companion paper with two shorter steps: the extension lemma
is proved by splitting one factorization at an occurrence of the new word, and
the growth of the factor sets is bounded by induction, without series. -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

open InformationTheory

variable {b : ℕ}

theorem mem_prefixCodes {L : Profile} {c : Code b L} :
    c ∈ prefixCodes b L ↔ PF fun i => (c i).val := Iff.rfl

theorem mem_udCodes {L : Profile} {c : Code b L} :
    c ∈ udCodes b L ↔ Function.Injective (cat fun i => (c i).val) := Iff.rfl

theorem prefixCodes_subset_udCodes {b : ℕ} (hb : 2 ≤ b) (L : Profile) :
    prefixCodes b L ⊆ udCodes b L := by
  intro c hc
  rw [mem_udCodes]
  refine PF.injective (mem_prefixCodes.mp hc) fun i hi => ?_
  have h1 := (c i).property
  have h2 : (c i).val = [] := hi
  rw [h2] at h1
  have := (L.length i).pos
  simp at h1
  omega

/-- McMillan's inequality, indexed form, from Mathlib's set form. -/
theorem kr_le_one_of_injective (hb : 2 ≤ b) {ι : Type*} [Fintype ι]
    {c : ι → List (Fin b)} (hc : Function.Injective (cat c)) :
    ∑ i, ((b : ℝ) ^ (c i).length)⁻¹ ≤ 1 := by
  classical
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hinj : Function.Injective c := by
    intro i j hij
    have := hc (a₁ := [i]) (a₂ := [j]) (by simpa [cat] using hij)
    simpa using this
  have hlift : ∀ L : List (List (Fin b)),
      (∀ w ∈ L, w ∈ ((Finset.univ.image c : Finset _) : Set (List (Fin b)))) →
      ∃ s : List ι, L = s.map c := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons w L ih =>
      intro h
      obtain ⟨s, rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hw := h w List.mem_cons_self
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at hw
      obtain ⟨i, rfl⟩ := hw
      exact ⟨i :: s, rfl⟩
  have hud : IsUniquelyDecodable
      ((Finset.univ.image c : Finset _) : Set (List (Fin b))) := by
    intro L₁ L₂ h₁ h₂ h
    obtain ⟨s, rfl⟩ := hlift L₁ h₁
    obtain ⟨t, rfl⟩ := hlift L₂ h₂
    rw [hc (a₁ := s) (a₂ := t) h]
  have h := hud.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image fun i _ j _ hij => hinj hij] at h
  simpa [one_div, Fintype.card_fin, inv_pow] using h

theorem nonempty_prefixCodes (hb : 2 ≤ b) {L : Profile} (h : Admissible b L) :
    (prefixCodes b L).Nonempty := by
  rw [Admissible, kraft_eq] at h
  have hp := pr_pos' hb h
  rw [← ncard_prefixCodes] at hp
  have : (prefixCodes b L).ncard ≠ 0 := by
    intro h0; rw [h0] at hp; simp at hp
  exact Set.nonempty_of_ncard_ne_zero this

theorem admissible_of_udCodes (hb : 2 ≤ b) {L : Profile}
    (h : (udCodes b L).Nonempty) : Admissible b L := by
  obtain ⟨c, hc⟩ := h
  have := kr_le_one_of_injective hb (mem_udCodes.mp hc)
  rw [Admissible, kraft]
  simpa [(c _).property, one_div] using this

theorem admissibility_iffs {b : ℕ} (hb : 2 ≤ b) (L : Profile) :
    ((udCodes b L).Nonempty ↔ (prefixCodes b L).Nonempty) ∧
      ((prefixCodes b L).Nonempty ↔ Admissible b L) := by
  have h1 : (prefixCodes b L).Nonempty → (udCodes b L).Nonempty :=
    fun h => h.mono (prefixCodes_subset_udCodes hb L)
  exact ⟨⟨fun h => nonempty_prefixCodes hb (admissible_of_udCodes hb h), h1⟩,
    ⟨fun h => admissible_of_udCodes hb (h1 h), nonempty_prefixCodes hb⟩⟩

theorem slack_eq (b i : ℕ) : slack b i = leastSlack b i := rfl

/-- Lower half of Theorem 6 on one descending profile. -/
theorem prod_slack_le_ρ (hb : 2 ≤ b) : ∀ {l : List ℕ}, Desc l → Pos l → K b l ≤ 1 →
    ∏ i ∈ Finset.range l.length, slack b i ≤ ρ b l := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [ρ, pr_nil, ud_nil]
  | cons N l ih =>
    intro hd hp hK
    have hd' := List.pairwise_cons.mp hd
    have hK' := K_lt_one_of_cons hb hK
    rw [List.length_cons, Finset.prod_range_succ]
    refine le_trans ?_ (ρ_cons_ge hb hp.tail (hp N List.mem_cons_self)
      (fun a ha => hd'.1 a ha) hK)
    have hs : slack b l.length ≤ 1 - K b l := by
      have := leastSlack_le hb l.get hK'
      rwa [Fintype.card_fin] at this
    exact mul_le_mul (ih hd'.2 hp.tail hK'.le) hs (leastSlack_pos hb _).le
      (ρ_nonneg b l)

theorem slack_zero (hb : 2 ≤ b) : slack b 0 = 1 := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  simp [slack, hb0]

theorem prod_slack_le_xi (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ∏ i ∈ Finset.range (m - 1), slack b (i + 1) ≤ xi b m := by
  refine le_xi hb hm fun l hl hp hd hK => ?_
  have h := prod_slack_le_ρ hb hd hp hK
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [hl, Finset.prod_range_succ', slack_zero hb, mul_one] at h
  simpa using h

theorem xi_pos (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m) : 0 < xi b m :=
  lt_of_lt_of_le (Finset.prod_pos fun i _ => leastSlack_pos hb (i + 1))
    (prod_slack_le_xi hb hm)

/-- `b - 1` words of each length `1, ..., k`. -/
def comb (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => List.replicate (b - 1) (k + 1) ++ comb b k

theorem comb_pos (b : ℕ) : ∀ k, Pos (comb b k)
  | 0 => by intro a ha; simp [comb] at ha
  | k + 1 => by
    intro a ha
    rw [comb, List.mem_append] at ha
    rcases ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; omega
    · exact comb_pos b k a ha

theorem comb_length (b : ℕ) : ∀ k, (comb b k).length = (b - 1) * k
  | 0 => by simp [comb]
  | k + 1 => by
    rw [comb, List.length_append, List.length_replicate, comb_length b k]; ring

theorem K_comb (hb : 2 ≤ b) : ∀ k, K b (comb b k) = 1 - ((b : ℝ) ^ k)⁻¹
  | 0 => by simp [comb, K_nil]
  | k + 1 => by
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    rw [comb, K_append, K_replicate, K_comb hb k, Nat.cast_sub (by omega), pow_succ]
    field_simp
    push_cast
    ring

theorem theoremSix {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (k : ℕ)
    (hk : (b - 1) * k < m) :
    (∏ i ∈ Finset.range (m - 1), slack b (i + 1)) ≤ xi b m ∧
      xi b m ≤ 1 / (b : ℝ) ^ (k * (m - (b - 1) * k)) := by
  refine ⟨prod_slack_le_xi hb hm, ?_⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h := xi_le (b := b) (l := List.replicate m (m + 1))
      (List.ne_nil_of_length_pos (by simp; omega))
      (pos_replicate _ _ (by omega)) (K_replicate_lt hb m).le
    rw [List.length_replicate] at h
    simpa using h.trans (ρ_le_one (pos_replicate _ _ (by omega)))
  · have hlen : 0 < (comb b k).length := by
      rw [comb_length]; exact Nat.mul_pos (by omega) hk0
    have hK : K b (comb b k) < 1 := by
      rw [K_comb hb]
      have : 0 < ((b : ℝ) ^ k)⁻¹ := by positivity
      linarith
    have h := xi_add_le hb (m - (b - 1) * k) (by omega)
      (List.ne_nil_of_length_pos hlen) (comb_pos b k) hK
    rw [comb_length, show (b - 1) * k + (m - (b - 1) * k) = m by omega,
      K_comb hb, sub_sub_cancel] at h
    refine h.trans ?_
    refine (mul_le_of_le_one_right (by positivity) (ρ_le_one (comb_pos b k))).trans ?_
    rw [inv_pow, ← pow_mul, one_div]

theorem propositionS_sign {b m : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b) (hbm : b ≤ m - 1) :
    printedMinimum b m ≤ 0 ∧ 0 < xi b m := by
  refine ⟨?_, xi_pos hb (by omega)⟩
  refine (indexMin_le _ ⟨b, by omega⟩ (by simp; omega)).trans (le_of_eq ?_)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  simp only [PNat.mk_coe, div_self hb0, sub_self]
  exact zero_pow (by omega)

theorem propositionS_iff {b m : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) :
    (xi b m = printedMinimum b m) ↔ m ≤ b := by
  constructor
  · intro h
    by_contra hcon
    have := propositionS_sign (b := b) (m := m) (by omega) hb (by omega)
    linarith [this.1, this.2]
  · exact theoremA hm

/-- The staircase `(j, ..., 2, 1)`. -/
def stair : ℕ → List ℕ
  | 0 => []
  | j + 1 => (j + 1) :: stair j

theorem stair_le : ∀ (j a : ℕ), a ∈ stair j → 0 < a ∧ a ≤ j
  | 0, a, h => by simp [stair] at h
  | j + 1, a, h => by
    rw [stair, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := stair_le j a h; omega

theorem stair_length : ∀ j, (stair j).length = j
  | 0 => rfl
  | j + 1 => by rw [stair, List.length_cons, stair_length j]

theorem K_stair : ∀ j, K 2 (stair j) = 1 - ((2 : ℝ) ^ j)⁻¹
  | 0 => by simp [stair, K_nil]
  | j + 1 => by
    rw [stair, K_cons, K_stair j, pow_succ]; push_cast; field_simp; ring

theorem pr_stair : ∀ j, pr 2 (stair j) = (2 : ℝ) ^ j
  | 0 => by simp [stair, pr_nil]
  | j + 1 => by
    rw [stair, pr_cons le_rfl fun a ha => by have := stair_le j a ha; omega,
      pr_stair j, K_stair j]
    push_cast; rw [pow_succ]; field_simp; ring

theorem stair_perm (j : ℕ) :
    (List.ofFn fun i : Fin j => i.val + 1).Perm (stair j) := by
  induction j with
  | zero => simp [stair]
  | succ j ih =>
    rw [List.ofFn_succ', List.concat_eq_append, stair]
    refine List.perm_append_comm.trans ?_
    simpa using ih

theorem staircaseCount_eq (j : ℕ+) : (staircaseCount j : ℝ) = ud 2 (stair j) := by
  rw [staircaseCount, ncard_udCodes]
  exact ud_perm (stair_perm j)

theorem stair_pos (j : ℕ) : Pos (stair j) := fun a ha => (stair_le j a ha).1

theorem theoremFour_count (j : ℕ+) : 2 ^ (j : ℕ) ≤ staircaseCount j := by
  have h : ((2 ^ (j : ℕ) : ℕ) : ℝ) ≤ staircaseCount j := by
    rw [staircaseCount_eq]
    push_cast
    rw [← pr_stair]
    exact pr_le_ud (stair_pos _)
  exact_mod_cast h

theorem xi_le_stair {m : ℕ} (j : ℕ+) (hj : (j : ℕ) < m) :
    xi 2 m ≤ 1 / (2 : ℝ) ^ ((j : ℕ) * (m - 1 - (j : ℕ))) / (staircaseCount j : ℝ) := by
  have hK : K 2 (stair j) < 1 := by
    rw [K_stair]
    have : 0 < ((2 : ℝ) ^ (j : ℕ))⁻¹ := by positivity
    linarith
  have hne : stair j ≠ [] :=
    List.ne_nil_of_length_pos (by rw [stair_length]; exact j.pos)
  have h := xi_add_le (b := 2) le_rfl (m - j) (by omega) hne (stair_pos j) hK
  rw [stair_length, show (j : ℕ) + (m - j) = m by omega, K_stair, sub_sub_cancel,
    ρ, pr_stair, ← staircaseCount_eq] at h
  refine h.trans (le_of_eq ?_)
  have e : (j : ℕ) * (m - j) = j * (m - 1 - j) + j := by
    rw [show m - (j : ℕ) = (m - 1 - j) + 1 by omega]; ring
  rw [inv_pow, ← pow_mul, e, pow_add, mul_inv, one_div, ← mul_div_assoc]
  congr 1
  field_simp

theorem slack_two (i : ℕ) : slack 2 (i + 1) = 1 / (2 : ℝ) ^ (i + 1) := by
  simp only [slack, Nat.add_one_sub_one, Nat.div_one, Nat.mod_one]
  rw [pow_succ _ (i + 1)]
  push_cast
  field_simp
  norm_num

theorem prod_slack_two : ∀ n : ℕ, ∏ i ∈ Finset.range n, slack 2 (i + 1) =
    1 / (2 : ℝ) ^ ((n + 1) * n / 2)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_slack_two n, slack_two,
      show (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) by
        have := Nat.triangle_succ (n + 1)
        simpa using this, div_mul_div_comm, one_mul, ← pow_add]

theorem half_mul (m : ℕ) : m / 2 * (m - m / 2) = m ^ 2 / 4 := by
  rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
  · rw [show 2 * h / 2 = h by omega, show 2 * h - h = h by omega,
      show (2 * h) ^ 2 = 4 * (h * h) by ring]
    omega
  · rw [show (2 * h + 1) / 2 = h by omega, show 2 * h + 1 - h = h + 1 by omega,
      show (2 * h + 1) ^ 2 = 4 * (h * (h + 1)) + 1 by ring]
    omega

theorem theoremFour_bounds {m : ℕ} (hm : 2 ≤ m) :
    let M := indexMin m fun j =>
      1 / (2 : ℝ) ^ ((j : ℕ) * (m - 1 - (j : ℕ))) / (staircaseCount j : ℝ)
    1 / (2 : ℝ) ^ (m * (m - 1) / 2) ≤ xi 2 m ∧
      xi 2 m ≤ M ∧ M ≤ 1 / (2 : ℝ) ^ (m ^ 2 / 4) := by
  intro M
  refine ⟨?_, le_indexMin hm fun j hj => xi_le_stair j hj, ?_⟩
  · have h := prod_slack_le_xi (b := 2) le_rfl (m := m) (by omega)
    rw [prod_slack_two, show m - 1 + 1 = m by omega] at h
    exact h
  · refine (indexMin_le _ ⟨m / 2, by omega⟩ (by simp; omega)).trans ?_
    have hc := theoremFour_count ⟨m / 2, by omega⟩
    simp only [PNat.mk_coe] at hc ⊢
    have hcR : (2 : ℝ) ^ (m / 2) ≤ staircaseCount ⟨m / 2, by omega⟩ := by
      exact_mod_cast hc
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hcR).trans ?_
    have e : m ^ 2 / 4 = m / 2 * (m - 1 - m / 2) + m / 2 := by
      rw [← half_mul, show m - m / 2 = (m - 1 - m / 2) + 1 by omega]; ring
    rw [e, pow_add, div_div]

theorem factorial_lt_pow : ∀ m : ℕ, 10 ≤ m → m.factorial < 2 ^ (m ^ 2 / 4) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have hexp : m ^ 2 / 4 + (m + 1) / 2 ≤ (m + 1) ^ 2 / 4 := by
      rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
      · rw [show (2 * h) ^ 2 = 4 * (h * h) by ring,
          show (2 * h + 1) ^ 2 = 4 * (h * h + h) + 1 by ring]
        omega
      · rw [show (2 * h + 1) ^ 2 = 4 * (h * h + h) + 1 by ring,
          show (2 * h + 1 + 1) ^ 2 = 4 * (h * h + 2 * h + 1) by ring]
        omega
    have hgrow : ∀ n : ℕ, 5 ≤ n → 2 * n + 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have hle : m + 1 ≤ 2 ^ ((m + 1) / 2) := by
      have := hgrow ((m + 1) / 2) (by omega)
      omega
    calc (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      _ < (m + 1) * 2 ^ (m ^ 2 / 4) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 2 ^ ((m + 1) / 2) * 2 ^ (m ^ 2 / 4) := Nat.mul_le_mul_right _ hle
      _ = 2 ^ (m ^ 2 / 4 + (m + 1) / 2) := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ ((m + 1) ^ 2 / 4) := Nat.pow_le_pow_right (by norm_num) hexp

theorem theoremFour_factorial {m : ℕ} (hm : 5 ≤ m) :
    xi 2 m < 1 / (Nat.factorial m : ℝ) := by
  rcases Nat.lt_or_ge m 10 with h10 | h10
  · have h := xi_le_stair (m := m) 3 (by simp; omega)
    have hS : (staircaseCount 3 : ℝ) = 20 := by
      rw [staircaseCount_eq]; exact ud_321
    rw [hS] at h
    refine h.trans_lt ?_
    interval_cases m <;> norm_num [Nat.factorial]
  · have h := theoremFour_bounds (m := m) (by omega)
    refine (h.2.1.trans h.2.2).trans_lt ?_
    have := factorial_lt_pow m h10
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast Nat.factorial_pos m
    · exact_mod_cast this

end ExactPrefixCodeProportionForLargeAlphabets
