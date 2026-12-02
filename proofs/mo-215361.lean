import OMAStatements.S_mo_215361

/-!
# Disproof of MathOverflow 215361 (Two-Chunk Block Design)

We refute `OMA.S_mo_215361.main`: for any `β ∈ (0, 1)` and `C : ℕ`, any family
`S : Fin m → Finset (Fin d)` with `d ≤ C * ℓ` satisfying `HasTwoChunkDesign d m ℓ β`
must have `m < (⌊C / β⌋ + 1) ^ 2`, which contradicts `m = ℓ ^ 2` for large `ℓ`.

Proof idea: Let `U k = ⋃_{j < k} S j` be the prefix union of the first `k` blocks, and
let `M = ⌊C / β⌋ + 1` so `C < M * β`. On any window `[a, a + M)` of `M` consecutive
indices, if `|U (a + M)| < |U a| + β * ℓ`, then every `t ∈ [a, a + M)` must place its
cut strictly before `a` (else `A t ⊆ U (a + M) \ U a` forces `|U a| + β * ℓ ≤ |U (a + M)|`).
Consequently every `B t` (`t ∈ [a, a + M)`) is disjoint from all earlier `S j` in the
window, so the `M` sets `{B t : t ∈ [a, a + M)}` are pairwise disjoint subsets of `Fin d`
of size at least `β * ℓ`, yielding `M * β * ℓ ≤ d ≤ C * ℓ`, a contradiction. Thus `|U|`
increases by at least `β * ℓ` over every window of length `M`; stepping `M` times from
`0` to `M ^ 2 ≤ ℓ ^ 2` gives `M * β * ℓ ≤ |U (M ^ 2)| ≤ d ≤ C * ℓ`, a contradiction.
-/

namespace OMA.P_mo_215361

open OMA.S_mo_215361

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_215361.main) := by
  intro hmain
  rcases hmain with ⟨β, hβ0, _, C, L, hL⟩
  let M : ℕ := Nat.floor ((C : ℝ) / β) + 1
  have hCM : (C : ℝ) < (M : ℝ) * β := by
    have hlt : (C : ℝ) / β < (M : ℝ) := by
      simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((C : ℝ) / β)
    exact (div_lt_iff₀ hβ0).mp hlt
  let ℓ : ℕ := max L (max 1 M)
  have hℓL : L ≤ ℓ := le_max_left _ _
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans (le_max_right _ _)
  have hℓM : M ≤ ℓ := (le_max_right _ _).trans (le_max_right _ _)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hM2_le : M * M ≤ ℓ ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hℓM hℓM
  rcases hL ℓ hℓL with ⟨d, hd_le, S, _, hchunk⟩
  let m : ℕ := ℓ ^ 2
  have hd_leR : (d : ℝ) ≤ (C : ℝ) * (ℓ : ℝ) := by exact_mod_cast hd_le
  let A : Fin m → Finset (Fin d) := fun t => (hchunk t).choose
  let B : Fin m → Finset (Fin d) := fun t => (hchunk t).choose_spec.choose
  let c : Fin m → ℕ := fun t => (hchunk t).choose_spec.choose_spec.choose
  have hspec : ∀ t : Fin m,
      A t ⊆ S t ∧ B t ⊆ S t ∧ Disjoint (A t) (B t) ∧
      β * (ℓ : ℝ) ≤ ((A t).card : ℝ) ∧ β * (ℓ : ℝ) ≤ ((B t).card : ℝ) ∧ c t ≤ t.val ∧
      (∀ j : Fin m, j.val < c t → Disjoint (S j) (A t)) ∧
      (∀ j : Fin m, c t ≤ j.val → j < t → Disjoint (S j) (B t)) :=
    fun t => (hchunk t).choose_spec.choose_spec.choose_spec
  let U : ℕ → Finset (Fin d) := fun k =>
    (Finset.univ.filter (fun j : Fin m => j.val < k)).biUnion S
  have hU_mono : ∀ {a b : ℕ}, a ≤ b → U a ⊆ U b := by
    intro a b hab x hx
    simp only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨j, hj, hxj⟩
    exact ⟨j, lt_of_lt_of_le hj hab, hxj⟩
  have hU_card_le : ∀ k : ℕ, ((U k).card : ℝ) ≤ (C : ℝ) * (ℓ : ℝ) := by
    intro k
    have h1 : (U k).card ≤ d := by
      calc (U k).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
        _ = d := Finset.card_fin d
    have h1R : ((U k).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
    exact h1R.trans hd_leR
  have hstep : ∀ a : ℕ, a + M ≤ m →
      ((U a).card : ℝ) + β * (ℓ : ℝ) ≤ ((U (a + M)).card : ℝ) := by
    intro a haM
    by_contra hnot
    have hlt : ((U (a + M)).card : ℝ) < ((U a).card : ℝ) + β * (ℓ : ℝ) := lt_of_not_ge hnot
    have hc_lt : ∀ t : Fin m, a ≤ t.val → t.val < a + M → c t < a := by
      intro t hta htb
      by_contra hca
      have hca' : a ≤ c t := le_of_not_gt hca
      have hA_disj_Ua : Disjoint (U a) (A t) := by
        rw [Finset.disjoint_left]
        intro x hxU hxA
        simp only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxU
        rcases hxU with ⟨j, hja, hxj⟩
        exact Finset.disjoint_left.mp ((hspec t).2.2.2.2.2.2.1 j (lt_of_lt_of_le hja hca')) hxj hxA
      have hA_sub_UaM : A t ⊆ U (a + M) := by
        intro x hx
        simp only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t, htb, (hspec t).1 hx⟩
      have hle_nat : (U a).card + (A t).card ≤ (U (a + M)).card := by
        rw [← Finset.card_union_of_disjoint hA_disj_Ua]
        exact Finset.card_le_card (Finset.union_subset (hU_mono (Nat.le_add_right a M)) hA_sub_UaM)
      have hle_real : ((U a).card : ℝ) + ((A t).card : ℝ) ≤ ((U (a + M)).card : ℝ) := by
        exact_mod_cast hle_nat
      linarith [(hspec t).2.2.2.1]
    let I : Finset (Fin m) := Finset.univ.filter (fun t : Fin m => a ≤ t.val ∧ t.val < a + M)
    have hI_card : I.card = M := by
      have hbij : (Finset.univ : Finset (Fin M)).card = I.card := by
        refine Finset.card_bij (fun (i : Fin M) _ => (⟨a + i.val, by omega⟩ : Fin m)) ?_ ?_ ?_
        · intro i _
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro i₁ _ i₂ _ heq
          ext
          have := congrArg Fin.val heq
          dsimp at this
          omega
        · intro t ht
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨⟨t.val - a, by omega⟩, Finset.mem_univ _, ?_⟩
          ext
          dsimp
          omega
      rw [← hbij, Finset.card_fin]
    have hdisj : (I : Set (Fin m)).PairwiseDisjoint B := by
      intro t₁ ht₁ t₂ ht₂ hne
      simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      rcases lt_or_gt_of_ne hne with hlt12 | hlt21
      · have hct2 : c t₂ < a := hc_lt t₂ ht₂.1 ht₂.2
        have hdisjS : Disjoint (S t₁) (B t₂) :=
          (hspec t₂).2.2.2.2.2.2.2 t₁ (le_of_lt (lt_of_lt_of_le hct2 ht₁.1)) hlt12
        exact hdisjS.mono_left (hspec t₁).2.1
      · have hct1 : c t₁ < a := hc_lt t₁ ht₁.1 ht₁.2
        have hdisjS : Disjoint (S t₂) (B t₁) :=
          (hspec t₁).2.2.2.2.2.2.2 t₂ (le_of_lt (lt_of_lt_of_le hct1 ht₂.1)) hlt21
        exact (hdisjS.mono_left (hspec t₂).2.1).symm
    have hsum_card : (I.biUnion B).card = ∑ t ∈ I, (B t).card :=
      Finset.card_biUnion hdisj
    have hbi_le_d : (I.biUnion B).card ≤ d := by
      calc (I.biUnion B).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
        _ = d := Finset.card_fin d
    have hsum_ge : (I.card : ℝ) * (β * (ℓ : ℝ)) ≤ ∑ t ∈ I, ((B t).card : ℝ) := by
      calc (I.card : ℝ) * (β * (ℓ : ℝ))
          = ∑ _t ∈ I, (β * (ℓ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ I, ((B t).card : ℝ) := Finset.sum_le_sum (fun t _ => (hspec t).2.2.2.2.1)
    have hsum_eqR : (∑ t ∈ I, ((B t).card : ℝ)) = ((I.biUnion B).card : ℝ) := by
      exact_mod_cast hsum_card.symm
    have hbi_leR : ((I.biUnion B).card : ℝ) ≤ (C : ℝ) * (ℓ : ℝ) := by
      have : ((I.biUnion B).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbi_le_d
      exact this.trans hd_leR
    rw [hI_card] at hsum_ge
    nlinarith only [hsum_ge, hsum_eqR, hbi_leR, hCM, hℓ_pos]
  have hind : ∀ r : ℕ, r ≤ M → (r : ℝ) * (β * (ℓ : ℝ)) ≤ ((U (r * M)).card : ℝ) := by
    intro r
    induction r with
    | zero =>
        intro _
        simp
    | succ r ih =>
        intro hrM
        have hr_le : r ≤ M := Nat.le_of_succ_le hrM
        have hbound : r * M + M ≤ m := by
          have : (r + 1) * M ≤ M * M := Nat.mul_le_mul_right M hrM
          have : r * M + M ≤ M * M := by simpa [Nat.add_mul, Nat.one_mul] using this
          exact this.trans hM2_le
        have h1 := ih hr_le
        have h2 := hstep (r * M) hbound
        have hmul : (r + 1) * M = r * M + M := by ring
        rw [hmul, Nat.cast_add, Nat.cast_one]
        linarith
  have hfinal := hind M le_rfl
  have hupper := hU_card_le (M * M)
  nlinarith only [hfinal, hupper, hCM, hℓ_pos]

end OMA.P_mo_215361

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215361.main) :=
  OMA.P_mo_215361.disproof_main
