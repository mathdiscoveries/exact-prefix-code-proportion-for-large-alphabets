/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactPrefixCodeProportionForLargeAlphabets.TheoremA
public import ExactPrefixCodeProportionForLargeAlphabets.Finite

set_option autoImplicit false

/-! Theorem B: `ξ_{2,5} = 1/160`. -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

theorem ρ_mul_ud {b : ℕ} (hb : 2 ≤ b) {l : List ℕ} (hp : Pos l) (hK : K b l ≤ 1) :
    ρ b l * ud b l = pr b l := by
  rw [ρ, div_mul_cancel₀ _ (ud_pos hb hp hK).ne']

/-- A lower bound on `ρ` from a value of `pr` and an upper bound on `ud`. -/
theorem le_ρ {b : ℕ} (hb : 2 ≤ b) {l : List ℕ} (hp : Pos l) (hK : K b l ≤ 1)
    {p u r : ℝ} (hpr : pr b l = p) (hud : ud b l ≤ u) (hr0 : 0 ≤ r)
    (hr : r * u ≤ p) : r ≤ ρ b l := by
  rw [ρ, le_div_iff₀ (ud_pos hb hp hK), hpr]
  exact (mul_le_mul_of_nonneg_left hud hr0).trans hr

theorem cN_mono {l : List ℕ} (hp : Pos l) (h1 : 1 ∈ l) (n : ℕ) :
    cN l n ≤ cN l (n + 1) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
  rw [cN, cN]
  refine Finset.card_le_card_of_injOn (List.cons i) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, mem_comps hp.get _ _ le_rfl] at hs ⊢
    simp only [List.map_cons, List.sum_cons, hi, hs]
    omega
  · intro s _ t _ h
    exact (List.cons.inj h).2

theorem cN_le_of_le {l : List ℕ} (hp : Pos l) (h1 : 1 ∈ l) {m n : ℕ} (h : m ≤ n) :
    cN l m ≤ cN l n :=
  monotone_nat_of_le_succ (fun k => cN_mono hp h1 k) h

theorem pos_of {l : List ℕ} (h : ∀ a ∈ l, 0 < a) : Pos l := h

-- Values of the small counts.
theorem c_1_3 : cN [1] 3 = 1 := by decide +kernel
theorem c_1_2 : cN [1] 2 = 1 := by decide +kernel
theorem c_2_2 : cN [2] 2 = 1 := by decide +kernel
theorem c_22_2 : cN [2, 2] 2 = 2 := by decide +kernel
theorem c_21_4 : cN [2, 1] 4 = 5 := by decide +kernel
theorem c_321_5 : cN [3, 2, 1] 5 = 13 := by decide +kernel
theorem c_421_4 : cN [4, 2, 1] 4 = 6 := by decide +kernel

theorem ud_1 : ud 2 [1] ≤ 2 := by
  have h := ud_cons_le' (b := 2) (N := 1) (l := []) (by intro a ha; simp at ha)
  rw [ud_nil] at h; norm_num at h; exact h

theorem ud_2 : ud 2 [2] ≤ 4 := by
  have h := ud_cons_le' (b := 2) (N := 2) (l := []) (by intro a ha; simp at ha)
  rw [ud_nil] at h; norm_num at h; exact h

theorem pos1 : Pos [1] := by intro a ha; simp at ha; omega
theorem pos2 : Pos [2] := by intro a ha; simp at ha; omega
theorem pos22 : Pos [2, 2] := by intro a ha; simp at ha; omega
theorem pos21 : Pos [2, 1] := by intro a ha; simp at ha; omega
theorem pos31 : Pos [3, 1] := by intro a ha; simp at ha; omega
theorem pos222 : Pos [2, 2, 2] := by intro a ha; simp at ha; omega
theorem pos321 : Pos [3, 2, 1] := by intro a ha; simp at ha; omega
theorem pos421 : Pos [4, 2, 1] := by intro a ha; simp at ha; omega
theorem pos4321 : Pos [4, 3, 2, 1] := by intro a ha; simp at ha; omega

theorem ud_21 : ud 2 [2, 1] ≤ 6 := by
  have h := ud_cons_le (b := 2) (N := 2) pos1
  rw [c_1_2] at h; have := ud_1; norm_num at h; linarith

theorem ud_31 : ud 2 [3, 1] ≤ 14 := by
  have h := ud_cons_le (b := 2) (N := 3) pos1
  rw [c_1_3] at h; have := ud_1; norm_num at h; linarith

theorem ud_22 : ud 2 [2, 2] ≤ 12 := by
  have h := ud_cons_le (b := 2) (N := 2) pos2
  rw [c_2_2] at h; have := ud_2; norm_num at h; linarith

theorem ud_222 : ud 2 [2, 2, 2] ≤ 24 := by
  have h := ud_cons_le (b := 2) (N := 2) pos22
  rw [c_22_2] at h; have := ud_22; norm_num at h; linarith

theorem ud_421 : ud 2 [4, 2, 1] ≤ 66 := by
  have h := ud_cons_le (b := 2) (N := 4) pos21
  rw [c_21_4] at h; have := ud_21; norm_num at h; linarith

/-- Kraft sums and prefix counts of the fixed cores. -/
theorem K_core : K 2 [1] = 1 / 2 ∧ K 2 [2] = 1 / 4 ∧ K 2 [2, 1] = 3 / 4 ∧
    K 2 [3, 1] = 5 / 8 ∧ K 2 [2, 2] = 1 / 2 ∧ K 2 [2, 2, 2] = 3 / 4 ∧
    K 2 [3, 2, 1] = 7 / 8 ∧ K 2 [4, 2, 1] = 13 / 16 ∧
    K 2 [4, 3, 2, 1] = 15 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [K_cons, K_nil]; norm_num)

theorem pr_core : pr 2 [1] = 2 ∧ pr 2 [2] = 4 ∧ pr 2 [2, 1] = 4 ∧
    pr 2 [3, 1] = 8 ∧ pr 2 [2, 2] = 12 ∧ pr 2 [2, 2, 2] = 24 ∧
    pr 2 [3, 2, 1] = 8 ∧ pr 2 [4, 2, 1] = 16 ∧ pr 2 [4, 3, 2, 1] = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (repeat rw [pr_cons (by norm_num) (by intro a ha; simp at ha <;> omega)]) <;>
    (simp only [pr_nil, K_cons, K_nil]; norm_num)

/-- The slack rule: `rest` further words, all at least `l`, after a core `Q`
with `ρ Q ≥ r` and slack `s`. -/
theorem slack_rule {Q : List ℕ} {N : ℕ} {M : List ℕ} {r s : ℝ}
    (hQN : ∀ a ∈ Q, a ≤ N) (hd : Desc (M ++ Q)) (hp : Pos (M ++ Q))
    (hM : ∀ a ∈ M, N ≤ a) (hK : K 2 (M ++ Q) ≤ 1) (hs : 1 - K 2 Q = s)
    (hr0 : 0 ≤ r) (hr : r ≤ ρ 2 Q) (hms : (M.length : ℝ) * ((2 : ℝ) ^ N)⁻¹ ≤ s) :
    r * ∏ q ∈ Finset.range (M.length + 1), (s - q * ((2 : ℝ) ^ N)⁻¹) ≤
      f 2 (M ++ Q) := by
  obtain ⟨h1, h2⟩ := peel (b := 2) le_rfl hQN M hd hp hM hK
    (by push_cast; rw [hs]; exact hms)
  push_cast at h1 h2
  rw [hs] at h2
  have hx : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
  have hprod : 0 ≤ ∏ q ∈ Finset.range M.length, (s - q * ((2 : ℝ) ^ N)⁻¹) := by
    refine Finset.prod_nonneg fun q hq => ?_
    rw [Finset.mem_range] at hq
    have : (q : ℝ) ≤ M.length := by exact_mod_cast hq.le
    nlinarith
  rw [Finset.prod_range_succ, ← mul_assoc, f, mul_comm (1 - K 2 _)]
  refine mul_le_mul ((mul_le_mul_of_nonneg_right hr hprod).trans h2) (by linarith)
    (by linarith) (ρ_nonneg 2 _)

/-- The rule "comp" for one further word (`rest = 1`). -/
theorem comp_rule {Q : List ℕ} {d m : ℕ} {r s : ℝ} (hQ : Pos Q) (h1 : 1 ∈ Q)
    (hQd : ∀ a ∈ Q, a ≤ d) (hd0 : 0 < d) (hmd : m ≤ d) (hK : K 2 (d :: Q) ≤ 1)
    (hs : 1 - K 2 Q = s) (hs0 : 0 < s) (hr : r ≤ ρ 2 Q) (hr0 : 0 ≤ r)
    (hc : 1 ≤ cN Q m * s) : r * s ^ 2 ≤ f 2 (d :: Q) := by
  obtain ⟨hden, hρ⟩ := ρ_cons_ge' (b := 2) le_rfl hQ hd0 hQd hK
  have hmono : (cN Q m : ℝ) ≤ cN Q d := by exact_mod_cast cN_le_of_le hQ h1 hmd
  set x : ℝ := (((2 : ℕ) : ℝ) ^ d)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hKd : K 2 (d :: Q) = K 2 Q + x := K_cons 2 d Q
  rw [hs] at hρ
  have hsx : 1 - K 2 (d :: Q) = s - x := by rw [hKd]; linarith
  have hsx0 : 0 ≤ s - x := by linarith
  rw [f, hsx]
  have h2 : r * s / (1 - cN Q d * x) ≤ ρ 2 (d :: Q) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr hs0.le) hden.le).trans hρ
  have h3 : r * s * s ≤ (s - x) * (r * s / (1 - cN Q d * x)) := by
    rw [← mul_div_assoc, le_div_iff₀ hden]
    have hcd : 1 ≤ (cN Q d : ℝ) * s := by nlinarith
    have hrs : 0 ≤ r * s := mul_nonneg hr0 hs0.le
    have : s * (1 - cN Q d * x) ≤ s - x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hrs]
  calc r * s ^ 2 = r * s * s := by ring
    _ ≤ _ := h3
    _ ≤ (s - x) * ρ 2 (d :: Q) := mul_le_mul_of_nonneg_left h2 hsx0

theorem inv_pow_le {n N : ℕ} (h : n ≤ N) : ((2 : ℝ) ^ N)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Lower half of Theorem B on one descending profile `(d,c,y,a)`. -/
theorem f_ge (d c y a : ℕ) (ha : 1 ≤ a) (hya : a ≤ y) (hcy : y ≤ c) (hdc : c ≤ d)
    (hK : K 2 [d, c, y, a] < 1) : 1 / 160 ≤ f 2 [d, c, y, a] := by
  have hd : Desc [d, c, y, a] := by
    simp [Desc]; omega
  have hp : Pos [d, c, y, a] := by intro x hx; simp at hx; omega
  obtain ⟨k1, k2, k21, k31, k22, k222, k321, k421, k4321⟩ := K_core
  obtain ⟨p1, p2, p21, p31, p22, p222, p321, p421, p4321⟩ := pr_core
  have hKsum : K 2 [d, c, y, a] = ((2 : ℝ) ^ a)⁻¹ + ((2 : ℝ) ^ y)⁻¹ +
      ((2 : ℝ) ^ c)⁻¹ + ((2 : ℝ) ^ d)⁻¹ := by
    simp only [K_cons, K_nil]; push_cast; ring
  have posd : (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ := by positivity
  have posc : (0 : ℝ) < ((2 : ℝ) ^ c)⁻¹ := by positivity
  rw [hKsum] at hK
  have hK1 : K 2 [d, c, y, a] ≤ 1 := by rw [hKsum]; exact hK.le
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | ha3
  · rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ 4 ≤ y) with rfl | rfl | rfl | hy
    · norm_num at hK; linarith
    · rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ 5 ≤ c) with rfl | rfl | rfl | hc
      · norm_num at hK; linarith
      · rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | hd5
        · norm_num at hK
        · -- row 4
          have h := le_ρ (r := 1 / 10) (by norm_num) pos4321 (by rw [k4321]; norm_num)
            p4321 ud_4321_le (by norm_num) (by norm_num)
          rw [f, k4321]; linarith
        · -- row 5
          have h := le_ρ (r := 2 / 5) (by norm_num) pos321 (by rw [k321]; norm_num)
            p321 ud_321.le (by norm_num) (by norm_num)
          have := comp_rule (m := 5) (s := 1 / 8) pos321 (by simp)
            (by intro x hx; simp at hx; omega) (by omega) hd5 hK1
            (by rw [k321]; norm_num) (by norm_num) h (by norm_num)
            (by rw [c_321_5]; norm_num)
          linarith
      · -- row 6
        have h := le_ρ (r := 8 / 33) (by norm_num) pos421 (by rw [k421]; norm_num)
          p421 ud_421 (by norm_num) (by norm_num)
        have := comp_rule (m := 4) (s := 3 / 16) pos421 (by simp)
          (by intro x hx; simp at hx; omega) (by omega) hdc hK1
          (by rw [k421]; norm_num) (by norm_num) h (by norm_num)
          (by rw [c_421_4]; norm_num)
        linarith
      · -- row 7
        have h := le_ρ (r := 2 / 3) (by norm_num) pos21 (by rw [k21]; norm_num)
          p21 ud_21 (by norm_num) (by norm_num)
        have := slack_rule (Q := [2, 1]) (N := 5) (M := [d, c]) (s := 1 / 4)
          (by intro x hx; simp at hx; omega) hd hp
          (by intro x hx; simp at hx; omega) hK1 (by rw [k21]; norm_num)
          (by norm_num) h (by norm_num)
        norm_num [Finset.prod_range_succ] at this
        linarith
    · -- row 8
      have h := le_ρ (r := 4 / 7) (by norm_num) pos31 (by rw [k31]; norm_num)
        p31 ud_31 (by norm_num) (by norm_num)
      have := slack_rule (Q := [3, 1]) (N := 3) (M := [d, c]) (s := 3 / 8)
        (by intro x hx; simp at hx; omega) hd hp
        (by intro x hx; simp at hx; omega) hK1 (by rw [k31]; norm_num)
        (by norm_num) h (by norm_num)
      norm_num [Finset.prod_range_succ] at this
      linarith
    · -- row 9
      have h := le_ρ (r := 1) (by norm_num) pos1 (by rw [k1]; norm_num)
        p1 ud_1 (by norm_num) (by norm_num)
      have := slack_rule (Q := [1]) (N := 4) (M := [d, c, y]) (s := 1 / 2)
        (by intro x hx; simp at hx; omega) hd hp
        (by intro x hx; simp at hx; omega) hK1 (by rw [k1]; norm_num)
        (by norm_num) h (by norm_num)
      norm_num [Finset.prod_range_succ] at this
      linarith
  · rcases (by omega : y = 2 ∨ 3 ≤ y) with rfl | hy
    · rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc
      · rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
        · norm_num at hK
        · -- row 11
          have h := le_ρ (r := 1) (by norm_num) pos222 (by rw [k222]; norm_num)
            p222 ud_222 (by norm_num) (by norm_num)
          have := slack_rule (Q := [2, 2, 2]) (N := 3) (M := [d]) (s := 1 / 4)
            (by intro x hx; simp at hx; omega) hd hp
            (by intro x hx; simp at hx; omega) hK1 (by rw [k222]; norm_num)
            (by norm_num) h (by norm_num)
          norm_num [Finset.prod_range_succ] at this
          linarith
      · -- row 12
        have h := le_ρ (r := 1) (by norm_num) pos22 (by rw [k22]; norm_num)
          p22 ud_22 (by norm_num) (by norm_num)
        have := slack_rule (Q := [2, 2]) (N := 3) (M := [d, c]) (s := 1 / 2)
          (by intro x hx; simp at hx; omega) hd hp
          (by intro x hx; simp at hx; omega) hK1 (by rw [k22]; norm_num)
          (by norm_num) h (by norm_num)
        norm_num [Finset.prod_range_succ] at this
        linarith
    · -- row 13
      have h := le_ρ (r := 1) (by norm_num) pos2 (by rw [k2]; norm_num)
        p2 ud_2 (by norm_num) (by norm_num)
      have := slack_rule (Q := [2]) (N := 3) (M := [d, c, y]) (s := 3 / 4)
        (by intro x hx; simp at hx; omega) hd hp
        (by intro x hx; simp at hx; omega) hK1 (by rw [k2]; norm_num)
        (by norm_num) h (by norm_num)
      norm_num [Finset.prod_range_succ] at this
      linarith
  · -- row 14
    have h : (1 : ℝ) ≤ ρ 2 [] := by rw [ρ, pr_nil, ud_nil]; norm_num
    have := slack_rule (Q := []) (N := 3) (M := [d, c, y, a]) (s := 1)
      (by intro x hx; simp at hx) (by simpa using hd) (by simpa using hp)
      (by intro x hx; simp at hx; omega) (by simpa using hK1)
      (by rw [K_nil]; norm_num) (by norm_num) h (by norm_num)
    norm_num [Finset.prod_range_succ] at this
    linarith

theorem theoremB : xi 2 5 = 1 / 160 := by
  apply le_antisymm
  · obtain ⟨-, -, -, -, -, -, k321, -, -⟩ := K_core
    obtain ⟨-, -, -, -, -, -, p321, -, -⟩ := pr_core
    have h := xi_add_le (b := 2) le_rfl 2 (l := [3, 2, 1]) (by norm_num) (by simp)
      pos321 (by rw [k321]; norm_num)
    rw [k321, ρ, p321, ud_321] at h
    norm_num at h ⊢
    exact h
  · refine le_xi_succ (b := 2) (m := 4) le_rfl fun l hl hp hd hK => ?_
    match l, hl with
    | [d, c, y, a], _ =>
      simp only [Desc, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hd
      have ha := hp a (by simp)
      exact f_ge d c y a ha (by omega) (by omega) (by omega) hK

end ExactPrefixCodeProportionForLargeAlphabets
