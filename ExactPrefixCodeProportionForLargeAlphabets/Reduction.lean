/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactPrefixCodeProportionForLargeAlphabets.Defs
public import ExactPrefixCodeProportionForLargeAlphabets.Lists

set_option autoImplicit false

/-! The frozen definitions in terms of the list counts; Theorems R and 1. -/

@[expose] public section

namespace ExactPrefixCodeProportionForLargeAlphabets

variable {b : ℕ}

/-- The lengths of a profile as a list. -/
def Profile.list (L : Profile) : List ℕ :=
  List.ofFn fun i => (L.length i : ℕ)

theorem Profile.list_length (L : Profile) : L.list.length = (L.size : ℕ) := by
  simp [Profile.list]

theorem Profile.pos (L : Profile) : Pos L.list := by
  intro a ha
  rw [Profile.list, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact (L.length i).pos

theorem get_ofFn_comp {n : ℕ} (g : Fin n → ℕ) (h : (List.ofFn g).length = n) :
    (List.ofFn g).get = g ∘ finCongr h := by
  funext i
  rw [List.get_eq_getElem, List.getElem_ofFn]
  rfl

theorem Profile.get_list (L : Profile) :
    L.list.get = (fun i => (L.length i : ℕ)) ∘ finCongr L.list_length :=
  get_ofFn_comp _ L.list_length

theorem ncard_udCodes (b : ℕ) (L : Profile) :
    ((udCodes b L).ncard : ℝ) = ud b L.list := by
  rw [ud, L.get_list, udN_comp]
  rfl

theorem ncard_prefixCodes (b : ℕ) (L : Profile) :
    ((prefixCodes b L).ncard : ℝ) = pr b L.list := by
  rw [pr, L.get_list, prN_comp]
  rfl

theorem kraft_eq (b : ℕ) (L : Profile) : kraft b L = K b L.list := by
  rw [K, L.get_list, kr, kraft]
  rw [← Equiv.sum_comp (finCongr L.list_length)]
  exact Finset.sum_congr rfl fun i _ => by simp [one_div]

theorem rho_eq (b : ℕ) (L : Profile) : rho b L = ρ b L.list := by
  rw [rho, ncard_udCodes, ncard_prefixCodes, ρ]

/-- A nonempty list of positive lengths as a profile. -/
def ofList (l : List ℕ) (h : Pos l) (hne : l ≠ []) : Profile where
  size := ⟨l.length, List.length_pos_of_ne_nil hne⟩
  length := fun i => ⟨l.get i, h.get i⟩

theorem ofList_list (l : List ℕ) (h : Pos l) (hne : l ≠ []) :
    (ofList l h hne).list = l := by
  exact List.ofFn_get l

/-- The set whose infimum is `xi`. -/
theorem xi_eq (b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    xi b m = sInf {x : ℝ | ∃ l : List ℕ, l.length = m ∧ Pos l ∧ K b l ≤ 1 ∧
      x = ρ b l} := by
  rw [xi]
  congr 1
  ext x
  constructor
  · rintro ⟨L, hL, hK, rfl⟩
    exact ⟨L.list, by rw [L.list_length, hL], L.pos,
      by rw [← kraft_eq]; exact hK, rho_eq b L⟩
  · rintro ⟨l, hl, hp, hK, rfl⟩
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨ofList l hp hne, hl, ?_, ?_⟩
    · rw [Admissible, kraft_eq, ofList_list]; exact hK
    · rw [rho_eq, ofList_list]

theorem rset_eq (b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    {x : ℝ | ∃ L : Profile, (L.size : ℕ) = m ∧ kraft b L < 1 ∧
        x = (1 - kraft b L) * rho b L} =
    {x : ℝ | ∃ l : List ℕ, l.length = m ∧ Pos l ∧ K b l < 1 ∧
      x = (1 - K b l) * ρ b l} := by
  ext x
  constructor
  · rintro ⟨L, hL, hK, rfl⟩
    exact ⟨L.list, by rw [L.list_length, hL], L.pos,
      by rw [← kraft_eq]; exact hK, by rw [kraft_eq, rho_eq]⟩
  · rintro ⟨l, hl, hp, hK, rfl⟩
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨ofList l hp hne, hl, ?_, ?_⟩
    · rw [kraft_eq, ofList_list]; exact hK
    · rw [kraft_eq, rho_eq, ofList_list]

theorem xi_le {l : List ℕ} (hne : l ≠ []) (hp : Pos l) (hK : K b l ≤ 1) :
    xi b l.length ≤ ρ b l := by
  rw [xi_eq b (List.length_pos_of_ne_nil hne)]
  refine csInf_le ⟨0, ?_⟩ ⟨l, rfl, hp, hK, rfl⟩
  rintro x ⟨l', _, _, _, rfl⟩
  exact ρ_nonneg b l'

theorem K_replicate_lt (hb : 2 ≤ b) (m : ℕ) : K b (List.replicate m (m + 1)) < 1 := by
  rw [K_replicate]
  have h : m < b ^ (m + 1) :=
    lt_trans (Nat.lt_succ_self m) (Nat.lt_pow_self (by omega))
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  exact_mod_cast h

theorem pos_replicate (m a : ℕ) (ha : 0 < a) : Pos (List.replicate m a) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact ha

theorem le_xi (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (h : ∀ l : List ℕ, l.length = m → Pos l → Desc l → K b l ≤ 1 → r ≤ ρ b l) :
    r ≤ xi b m := by
  rw [xi_eq b hm]
  refine le_csInf ⟨_, List.replicate m (m + 1), by simp,
    pos_replicate _ _ (by omega), (K_replicate_lt hb m).le, rfl⟩ ?_
  rintro x ⟨l, hl, hp, hK, rfl⟩
  obtain ⟨l', hperm, hd⟩ := exists_desc l
  rw [ρ_perm hperm]
  exact h l' (by rw [← hperm.length_eq, hl])
    (fun a ha => hp a (hperm.mem_iff.mpr ha)) hd (by rwa [← K_perm hperm])

/-- The value `f(L) = (1 - K) ρ`. -/
noncomputable def f (b : ℕ) (l : List ℕ) : ℝ := (1 - K b l) * ρ b l

theorem Pos.tail {a : ℕ} {l : List ℕ} (h : Pos (a :: l)) : Pos l :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Lower half of Theorem R, for descending lists. -/
theorem le_xi_succ (hb : 2 ≤ b) {m : ℕ} {r : ℝ}
    (h : ∀ l : List ℕ, l.length = m → Pos l → Desc l → K b l < 1 → r ≤ f b l) :
    r ≤ xi b (m + 1) := by
  refine le_xi hb (by omega) ?_
  intro l hl hp hd hK
  cases l with
  | nil => simp at hl
  | cons N l =>
    replace hd := List.pairwise_cons.mp hd
    have hK' := K_lt_one_of_cons hb hK
    refine (h l (by simpa using hl) hp.tail hd.2 hK').trans ?_
    rw [f, mul_comm]
    exact ρ_cons_ge hb hp.tail (hp N List.mem_cons_self) (fun a ha => hd.1 a ha) hK

theorem eventually_K_cons_lt (hb : 2 ≤ b) {l : List ℕ} (hK : K b l < 1) :
    ∀ᶠ N in Filter.atTop, K b (N :: l) < 1 := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have h0 : Filter.Tendsto (fun N : ℕ => ((b : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)
  filter_upwards [h0.eventually (gt_mem_nhds (show 0 < 1 - K b l by linarith))]
    with N hN
  rw [K_cons, ← inv_pow]; linarith

/-- **Theorem 1**, list form. -/
theorem xi_add_le (hb : 2 ≤ b) : ∀ (t : ℕ) {l : List ℕ}, 1 ≤ t → l ≠ [] → Pos l →
    K b l < 1 → xi b (l.length + t) ≤ (1 - K b l) ^ t * ρ b l := by
  intro t
  induction t with
  | zero => intro l h; omega
  | succ t ih =>
    intro l _ hne hp hK
    have h1K : 0 < 1 - K b l := by linarith
    have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
        xi b (l.length + (t + 1)) * (1 - ε) ≤ (1 - K b l) ^ (t + 1) * ρ b l := by
      intro ε hε hε1
      have h1ε : 0 < 1 - ε := by linarith
      obtain ⟨N, h1, h2, h3⟩ := ((eventually_ρ_cons_le hb hp hK hε hε1).and
        ((eventually_K_cons_lt hb hK).and (Filter.eventually_ge_atTop 1))).exists
      have hp' : Pos (N :: l) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hp a ha
      have hKle : K b l ≤ K b (N :: l) := by
        rw [K_cons]
        have : 0 ≤ ((b : ℝ) ^ N)⁻¹ := by positivity
        linarith
      have hx : xi b (l.length + (t + 1)) ≤ (1 - K b (N :: l)) ^ t * ρ b (N :: l) := by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · simpa using xi_le (b := b) (List.cons_ne_nil N l) hp' h2.le
        · have := ih ht (List.cons_ne_nil N l) hp' h2
          rwa [List.length_cons, add_assoc, add_comm 1 t] at this
      have hpw : (1 - K b (N :: l)) ^ t ≤ (1 - K b l) ^ t :=
        pow_le_pow_left₀ (by linarith) (by linarith) t
      have h4 : xi b (l.length + (t + 1)) ≤
          (1 - K b l) ^ t * (ρ b l * (1 - K b l) / (1 - ε)) :=
        hx.trans (mul_le_mul hpw h1 (ρ_nonneg b _) (by positivity))
      calc xi b (l.length + (t + 1)) * (1 - ε)
          ≤ (1 - K b l) ^ t * (ρ b l * (1 - K b l) / (1 - ε)) * (1 - ε) :=
            mul_le_mul_of_nonneg_right h4 h1ε.le
        _ = (1 - K b l) ^ (t + 1) * ρ b l := by
            rw [pow_succ]; field_simp
    have hlim : Filter.Tendsto (fun ε : ℝ => xi b (l.length + (t + 1)) * (1 - ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (xi b (l.length + (t + 1)))) := by
      have : Filter.Tendsto (fun ε : ℝ => xi b (l.length + (t + 1)) * (1 - ε))
          (nhds 0) (nhds (xi b (l.length + (t + 1)) * (1 - 0))) :=
        (Continuous.tendsto (by fun_prop) 0)
      rw [sub_zero, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact hbound ε hε.1 hε.2

theorem theoremR {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    xi b (m + 1) =
      sInf {x : ℝ | ∃ L : Profile, (L.size : ℕ) = m ∧ kraft b L < 1 ∧
        x = (1 - kraft b L) * rho b L} := by
  rw [rset_eq b hm]
  have hbdd : BddBelow {x : ℝ | ∃ l : List ℕ, l.length = m ∧ Pos l ∧ K b l < 1 ∧
      x = (1 - K b l) * ρ b l} := by
    refine ⟨0, ?_⟩
    rintro x ⟨l, _, _, hK, rfl⟩
    exact mul_nonneg (by linarith) (ρ_nonneg b l)
  apply le_antisymm
  · refine le_csInf ⟨_, List.replicate m (m + 1), by simp,
      pos_replicate _ _ (by omega), K_replicate_lt hb m, rfl⟩ ?_
    rintro x ⟨l, rfl, hp, hK, rfl⟩
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    simpa using xi_add_le hb 1 le_rfl hne hp hK
  · refine le_xi_succ hb fun l hl hp _ hK => ?_
    exact csInf_le hbdd ⟨l, hl, hp, hK, rfl⟩

theorem theoremOne {b t : ℕ} (hb : 2 ≤ b) (P : Profile) (hP : kraft b P < 1)
    (ht : 1 ≤ t) :
    xi b ((P.size : ℕ) + t) ≤ (1 - kraft b P) ^ t * rho b P := by
  have hne : P.list ≠ [] :=
    List.ne_nil_of_length_pos (by rw [P.list_length]; exact P.size.pos)
  rw [kraft_eq] at hP ⊢
  rw [rho_eq, ← P.list_length]
  exact xi_add_le hb t ht hne P.pos hP

end ExactPrefixCodeProportionForLargeAlphabets
