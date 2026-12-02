/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactPrefixCodeProportionForLargeAlphabets.Reduction
public import ExactPrefixCodeProportionForLargeAlphabets.Algebra

set_option autoImplicit false

/-! Theorem A. -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

variable {b : ℕ}

theorem indexMin_bddBelow (m : ℕ) (g : ℕ+ → ℝ) :
    BddBelow {x : ℝ | ∃ j : ℕ+, (j : ℕ) < m ∧ x = g j} := by
  have hfin : ({j : ℕ+ | (j : ℕ) < m}).Finite :=
    (Set.finite_lt_nat m).preimage PNat.coe_injective.injOn
  refine ((hfin.image g).subset ?_).bddBelow
  rintro x ⟨j, hj, rfl⟩
  exact ⟨j, hj, rfl⟩

theorem indexMin_le {m : ℕ} (g : ℕ+ → ℝ) (j : ℕ+) (hj : (j : ℕ) < m) :
    indexMin m g ≤ g j :=
  csInf_le (indexMin_bddBelow m g) ⟨j, hj, rfl⟩

theorem le_indexMin {m : ℕ} (hm : 2 ≤ m) {g : ℕ+ → ℝ} {r : ℝ}
    (h : ∀ j : ℕ+, (j : ℕ) < m → r ≤ g j) : r ≤ indexMin m g := by
  refine le_csInf ⟨g 1, 1, by simp; omega, rfl⟩ ?_
  rintro x ⟨j, hj, rfl⟩
  exact h j hj

theorem K_ones (b j : ℕ) : K b (List.replicate j 1) = j / b := by
  rw [K_replicate, pow_one, div_eq_mul_inv]

theorem theoremA_upper {m : ℕ} (hm : 2 ≤ m) (hb : m ≤ b) :
    xi b m ≤ printedMinimum b m := by
  refine le_indexMin hm fun j hj => ?_
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hjb : ((j : ℕ) : ℝ) < b := by exact_mod_cast (by omega : (j : ℕ) < b)
  have hp := pos_replicate (j : ℕ) 1 one_pos
  have hK : K b (List.replicate (j : ℕ) 1) < 1 := by
    rw [K_ones, div_lt_one hb0]; exact hjb
  have hne : List.replicate (j : ℕ) 1 ≠ [] :=
    List.ne_nil_of_length_pos (by simp)
  have h := xi_add_le (b := b) (by omega) (m - (j : ℕ)) (by omega) hne hp hK
  rw [List.length_replicate, K_ones, show (j : ℕ) + (m - j) = m by omega] at h
  have h0 : 0 ≤ 1 - ((j : ℕ) : ℝ) / b := by
    rw [sub_nonneg, div_le_one hb0]; exact hjb.le
  exact h.trans (mul_le_of_le_one_right (pow_nonneg h0 _) (ρ_le_one hp))

/-- Uniquely decodable words of one common length are prefix-free. -/
theorem udN_le_prN_const {ι : Type*} [Fintype ι] (L : ι → ℕ) (a : ℕ)
    (hL : ∀ i, L i = a) : udN b L ≤ prN b L := by
  refine Nat.card_le_card_of_injective (fun c => ⟨c.1, fun i j hij => ?_⟩) ?_
  · have hlen : (c.1.val i).length = (c.1.val j).length := by
      rw [(c.1 i).property, (c.1 j).property, hL, hL]
    have heq : c.1.val i = c.1.val j := hij.eq_of_length hlen
    have := c.2 (a₁ := [i]) (a₂ := [j]) (by simpa [cat] using heq)
    simpa using this
  · intro c c' h
    exact Subtype.ext (congrArg (fun x => x.val) h)

theorem one_le_ρ_ones (hb : 2 ≤ b) {j : ℕ} (hj : j < b) :
    1 ≤ ρ b (List.replicate j 1) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hjb : ((j : ℕ) : ℝ) < b := by exact_mod_cast hj
  have hK : K b (List.replicate j 1) ≤ 1 := by
    rw [K_ones, div_le_one hb0]; exact hjb.le
  rw [ρ, one_le_div (ud_pos hb (pos_replicate j 1 one_pos) hK), ud, pr]
  exact_mod_cast udN_le_prN_const _ 1 fun i =>
    List.eq_of_mem_replicate (List.get_mem _ i)

theorem pow_le_cN_ones (j N : ℕ) : j ^ N ≤ cN (List.replicate j 1) N := by
  have hp := pos_replicate j 1 one_pos
  have hone : ∀ i, (List.replicate j 1).get i = 1 := fun i =>
    List.eq_of_mem_replicate (List.get_mem _ i)
  have hsub : words (Fin (List.replicate j 1).length) N ⊆
      comps (List.replicate j 1).get N N := by
    intro s hs
    rw [mem_words] at hs
    rw [mem_comps hp.get N N le_rfl]
    have : s.map (List.replicate j 1).get = s.map fun _ => 1 :=
      List.map_congr_left fun i _ => hone i
    rw [this]; simp [hs]
  have := Finset.card_le_card hsub
  rw [card_words, Fintype.card_fin] at this
  calc j ^ N = (List.replicate j 1).length ^ N := by rw [List.length_replicate]
    _ ≤ _ := this

/-- Split a descending list at its ones. -/
theorem split_ones : ∀ {l : List ℕ}, Desc l → Pos l →
    ∃ (M : List ℕ) (j : ℕ), l = M ++ List.replicate j 1 ∧ ∀ a ∈ M, 2 ≤ a := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[], 0, by simp, by simp⟩
  | cons a l ih =>
    intro hd hp
    have hd' := List.pairwise_cons.mp hd
    have ha := hp a List.mem_cons_self
    by_cases h1 : a = 1
    · refine ⟨[], l.length + 1, ?_, by simp⟩
      rw [List.nil_append, List.replicate_succ, h1]
      congr 1
      refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
      have h2 := hd'.1 x hx
      have h3 := hp.tail x hx
      omega
    · obtain ⟨M, j, rfl, hM⟩ := ih hd'.2 hp.tail
      refine ⟨a :: M, j, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hM x hx

/-- Peel off the longest words, all at least `N`. -/
theorem peel (hb : 2 ≤ b) {Q : List ℕ} {N : ℕ} (hQ : ∀ a ∈ Q, a ≤ N) :
    ∀ (M : List ℕ), Desc (M ++ Q) → Pos (M ++ Q) → (∀ a ∈ M, N ≤ a) →
      K b (M ++ Q) ≤ 1 → (M.length : ℝ) * ((b : ℝ) ^ N)⁻¹ ≤ 1 - K b Q →
      K b (M ++ Q) ≤ K b Q + M.length * ((b : ℝ) ^ N)⁻¹ ∧
      ρ b Q * ∏ q ∈ Finset.range M.length,
        (1 - K b Q - q * ((b : ℝ) ^ N)⁻¹) ≤ ρ b (M ++ Q) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hx : (0 : ℝ) < ((b : ℝ) ^ N)⁻¹ := by positivity
  intro M
  induction M with
  | nil => intro _ _ _ _ _; simp
  | cons a M ih =>
    intro hd hp hM hK hs
    rw [List.cons_append] at hd hp hK ⊢
    have hd' := List.pairwise_cons.mp hd
    have hK' := K_lt_one_of_cons hb hK
    rw [List.length_cons] at hs ⊢
    push_cast at hs ⊢
    obtain ⟨ih1, ih2⟩ := ih hd'.2 hp.tail
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hK'.le (by linarith)
    have hNa := hM a List.mem_cons_self
    have hxa : ((b : ℝ) ^ a)⁻¹ ≤ ((b : ℝ) ^ N)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hb1 hNa)
    refine ⟨by rw [K_cons]; linarith, ?_⟩
    rw [Finset.prod_range_succ, ← mul_assoc]
    have h1 := ρ_cons_ge hb hp.tail (hp a List.mem_cons_self)
      (fun x hx => hd'.1 x hx) hK
    refine le_trans ?_ h1
    exact mul_le_mul ih2 (by linarith) (by linarith) (ρ_nonneg b _)

theorem theoremA_lower {m : ℕ} (hm : 2 ≤ m) (hb : m ≤ b) :
    printedMinimum b m ≤ xi b m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine le_xi_succ hb2 fun l hl hp hd hK => ?_
  obtain ⟨M, j, rfl, hM⟩ := split_ones hd hp
  rw [List.length_append, List.length_replicate] at hl
  rcases List.eq_nil_or_concat' M with rfl | ⟨M', N, rfl⟩
  · -- only ones
    simp only [List.length_nil, zero_add] at hl
    subst hl
    simp only [List.nil_append] at hK ⊢
    have h1 := indexMin_le (m := j + 1)
      (fun i => (1 - ((i : ℕ) : ℝ) / (b : ℝ)) ^ (j + 1 - (i : ℕ)))
      ⟨j, by omega⟩ (by simp)
    refine le_trans h1 ?_
    simp only [PNat.mk_coe, Nat.add_sub_cancel_left, pow_one]
    rw [f, K_ones]
    rw [K_ones] at hK
    exact le_mul_of_one_le_right (by linarith) (one_le_ρ_ones hb2 (by omega))
  · -- at least one longer word
    set P := List.replicate j 1 with hP
    have hlen : M'.length + 1 + j = m := by
      rw [List.length_append] at hl; simpa using hl
    have hN2 : 2 ≤ N := hM N (by simp)
    have hassoc : M' ++ [N] ++ P = M' ++ (N :: P) := by simp
    rw [hassoc] at hp hd hK ⊢
    set r := M'.length + 1 with hr
    obtain ⟨s, hs⟩ : ∃ s, b = s + j := ⟨b - j, by omega⟩
    have hrs : r + 1 ≤ s := by omega
    have hjb : j < b := by omega
    have hsR : (r : ℝ) + 1 ≤ s := by exact_mod_cast hrs
    have hs0 : (0 : ℝ) < s := by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have hbR : (b : ℝ) = s + j := by rw [hs]; push_cast; ring
    have hsb : (s : ℝ) ≤ b := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hdM := List.pairwise_append.mp hd
    have hMN : ∀ a ∈ M', N ≤ a := fun a ha => hdM.2.2 a ha N List.mem_cons_self
    have hpQ : Pos (N :: P) := fun a ha => hp a (List.mem_append_right _ ha)
    have hKP : K b P = j / b := K_ones b j
    set x : ℝ := ((b : ℝ) ^ N)⁻¹ with hx
    have hx0 : 0 < x := by positivity
    set σ : ℝ := s / b with hσ
    have hσ0 : 0 < σ := by positivity
    have hσK : 1 - K b P = σ := by
      rw [hKP, hσ, eq_div_iff hb0.ne', sub_mul, div_mul_cancel₀ _ hb0.ne']; linarith
    have hxb : x * b ^ 2 ≤ 1 := by
      rw [hx, inv_mul_le_one₀ (by positivity)]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hN2
    have hrx : (r : ℝ) * x ≤ σ := by
      rw [hσ, le_div_iff₀ hb0]
      have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      have h2 : x * b ≤ 1 := by nlinarith
      have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have hKQ : K b (N :: P) = K b P + x := K_cons b N P
    have hKQ1 : K b (N :: P) ≤ 1 := by
      have := K_append b M' (N :: P)
      have := K_nonneg b M'
      linarith
    have hrcast : (r : ℝ) = M'.length + 1 := by rw [hr]; push_cast; ring
    obtain ⟨hKl, hρl⟩ := peel hb2 (Q := N :: P) (N := N)
      (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · rw [List.eq_of_mem_replicate ha]; omega)
      M' hd hp hMN hK.le (by rw [hKQ]; rw [← hx]; nlinarith)
    obtain ⟨hden, hρQ⟩ := ρ_cons_ge' hb2 (pos_replicate j 1 one_pos)
      (by omega : 0 < N)
      (fun a ha => by rw [List.eq_of_mem_replicate ha]; omega) hKQ1
    rw [← hP, ← hx] at hden hρQ
    have hc : (j : ℝ) ^ N ≤ cN P N := by exact_mod_cast pow_le_cN_ones j N
    have hden' : 0 < 1 - (j : ℝ) ^ N * x := by nlinarith
    have hQ : σ / (1 - (j : ℝ) ^ N * x) ≤ ρ b (N :: P) := by
      refine le_trans ?_ hρQ
      rw [hσK]
      have h1 := one_le_ρ_ones hb2 hjb
      rw [← hP] at h1
      refine div_le_div₀ ?_ ?_ hden ?_
      · exact mul_nonneg (ρ_nonneg b P) hσ0.le
      · exact le_mul_of_one_le_left hσ0.le h1
      · nlinarith
    -- the product of slacks
    have hprod : ∏ q ∈ Finset.range r, (σ - ((q : ℝ) + 1) * x) =
        (∏ q ∈ Finset.range M'.length, (1 - K b (N :: P) - q * x)) * (σ - r * x) := by
      rw [hr, Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun q _ => ?_
        rw [hKQ, ← hσK]; ring
      · push_cast; ring
    have hfge : σ / (1 - (j : ℝ) ^ N * x) *
        ∏ q ∈ Finset.range r, (σ - ((q : ℝ) + 1) * x) ≤ f b (M' ++ (N :: P)) := by
      rw [hprod, f, mul_comm (1 - K b _), ← mul_assoc]
      refine mul_le_mul ?_ ?_ (by linarith) (ρ_nonneg b _)
      · refine le_trans (mul_le_mul_of_nonneg_right hQ ?_) hρl
        refine Finset.prod_nonneg fun q hq => ?_
        rw [Finset.mem_range] at hq
        have : (q : ℝ) + 1 ≤ M'.length := by exact_mod_cast hq
        rw [hKQ]
        nlinarith
      · rw [hKQ] at hKl; rw [← hσK, hrcast]; linarith
    have hy : ∏ q ∈ Finset.range r, (σ - ((q : ℝ) + 1) * x) =
        σ ^ r * ∏ q ∈ Finset.range r, (1 - ((q : ℝ) + 1) * (x / σ)) := by
      rw [← Finset.card_range r, ← Finset.prod_const, Finset.card_range,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      field_simp
    have htail := tail_prod r (x / σ) (by positivity) (by
      rw [← mul_div_assoc, div_le_one hσ0]; exact hrx)
    have hV : σ / (1 - (j : ℝ) ^ N * x) *
        (σ ^ r * (1 - (r : ℝ) * (r + 1) / 2 * (x / σ))) ≤ f b (M' ++ (N :: P)) := by
      refine le_trans ?_ hfge
      rw [hy]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have hsteps := steps_two_to_five j r s n (by omega) hrs
    simp only [← hbR] at hsteps
    have hBN : (0 : ℝ) < (b : ℝ) ^ (n + 2) := by positivity
    have hVeq : (s / (b : ℝ)) ^ (r + 1) *
        (((b : ℝ) ^ (n + 2) - r * (r + 1) * b / (2 * s)) /
          ((b : ℝ) ^ (n + 2) - (j : ℝ) ^ (n + 2))) =
        σ / (1 - (j : ℝ) ^ (n + 2) * x) *
        (σ ^ r * (1 - (r : ℝ) * (r + 1) / 2 * (x / σ))) := by
      have e1 : (b : ℝ) ^ (n + 2) - (j : ℝ) ^ (n + 2) =
          (b : ℝ) ^ (n + 2) * (1 - (j : ℝ) ^ (n + 2) * x) := by
        rw [hx]; field_simp
      have e2 : (b : ℝ) ^ (n + 2) - r * (r + 1) * b / (2 * s) =
          (b : ℝ) ^ (n + 2) * (1 - (r : ℝ) * (r + 1) / 2 * (x / σ)) := by
        rw [hx, hσ]; field_simp
      rw [e1, e2, mul_div_mul_left _ _ hBN.ne', ← hσ, pow_succ]
      ring
    rw [hVeq] at hsteps
    rcases hsteps with ⟨hj1, h⟩ | h
    · refine le_trans (indexMin_le _ ⟨j, hj1⟩ (by simp; omega)) ?_
      refine le_trans (le_of_eq ?_) (h.trans hV)
      simp only [PNat.mk_coe]
      rw [← hKP, hσK, hσ]
      congr 1
      omega
    · refine le_trans (indexMin_le _ ⟨j + 1, by omega⟩ (by simp; omega)) ?_
      refine le_trans (le_of_eq ?_) (h.trans hV)
      simp only [PNat.mk_coe]
      have e1 : (1 : ℝ) - ((j + 1 : ℕ) : ℝ) / b = (s - 1) / b := by
        rw [eq_div_iff hb0.ne', sub_mul, div_mul_cancel₀ _ hb0.ne']
        push_cast; linarith
      rw [e1]
      congr 1
      omega

theorem theoremA {b m : ℕ} (hm : 2 ≤ m) (hb : m ≤ b) :
    xi b m = printedMinimum b m :=
  le_antisymm (theoremA_upper hm hb) (theoremA_lower hm hb)

end ExactPrefixCodeProportionForLargeAlphabets
