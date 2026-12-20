import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

namespace Hps18vMaskBoundAux

private def blockPerm {p q : ℕ} (πL : Equiv.Perm (Fin p)) (πR : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr πL πR).trans finSumFinEquiv)

private lemma blockPerm_castAdd {p q : ℕ} (πL : Equiv.Perm (Fin p)) (πR : Equiv.Perm (Fin q))
    (r : Fin p) : blockPerm πL πR (Fin.castAdd q r) = Fin.castAdd q (πL r) := by
  simp [blockPerm, finSumFinEquiv_apply_left]

private lemma blockPerm_natAdd {p q : ℕ} (πL : Equiv.Perm (Fin p)) (πR : Equiv.Perm (Fin q))
    (s : Fin q) : blockPerm πL πR (Fin.natAdd p s) = Fin.natAdd p (πR s) := by
  simp [blockPerm, finSumFinEquiv_apply_right]

private lemma blockPerm_mul_split {p q : ℕ} (πL : Equiv.Perm (Fin p)) (πR : Equiv.Perm (Fin q)) :
    blockPerm πL πR = blockPerm πL 1 * blockPerm 1 πR := by
  ext k
  refine Fin.addCases (fun r => ?_) (fun s => ?_) k
  · simp [blockPerm_castAdd]
  · simp [blockPerm_natAdd]

private lemma exists_canon_perm {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p) :
    ∃ τ : Equiv.Perm (Fin (p + q)),
      Finset.univ.image (fun r : Fin p => τ (Fin.castAdd q r)) = S := by
  classical
  have hSc : Sᶜ.card = q := by
    have h1 := Finset.card_compl S
    simp only [Fintype.card_fin] at h1
    omega
  let eL : Fin p ≃ {x : Fin (p + q) // x ∈ S} := (S.equivFinOfCardEq hS).symm
  let eR : Fin q ≃ {x : Fin (p + q) // x ∉ S} :=
    (Sᶜ.equivFinOfCardEq hSc).symm.trans
      (Equiv.subtypeEquivRight fun x => by simp)
  let τ : Equiv.Perm (Fin (p + q)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eL eR).trans (Equiv.Set.sumCompl (S : Set (Fin (p + q)))))
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [τ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl]
    exact (eL r).2
  · intro hy
    refine ⟨eL.symm ⟨y, hy⟩, ?_⟩
    simp only [τ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.apply_symm_apply]
    rfl

private lemma exists_blockPerm_of_imgL {p q : ℕ} (ρ : Equiv.Perm (Fin (p + q)))
    (himg : Finset.univ.image (fun r : Fin p => ρ (Fin.castAdd q r)) =
      Finset.univ.image (Fin.castAdd q)) :
    ∃ (πL : Equiv.Perm (Fin p)) (πR : Equiv.Perm (Fin q)), ρ = blockPerm πL πR := by
  have hL_lt : ∀ r : Fin p, (ρ (Fin.castAdd q r)).val < p := by
    intro r
    have hmem : ρ (Fin.castAdd q r) ∈ Finset.univ.image (Fin.castAdd q) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
    rw [← hr']
    exact r'.isLt
  have hR_ge : ∀ s : Fin q, p ≤ (ρ (Fin.natAdd p s)).val := by
    intro s
    by_contra hlt
    push Not at hlt
    let r' : Fin p := ⟨(ρ (Fin.natAdd p s)).val, hlt⟩
    have hmem : Fin.castAdd q r' ∈ Finset.univ.image (fun r : Fin p => ρ (Fin.castAdd q r)) := by
      rw [himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ r')
    rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
    have heq : ρ (Fin.castAdd q r) = ρ (Fin.natAdd p s) := by
      ext
      simpa [r'] using congrArg Fin.val hr
    have hcontra := ρ.injective heq
    have h1 := congrArg Fin.val hcontra
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  let fL : Fin p → Fin p := fun r => ⟨(ρ (Fin.castAdd q r)).val, hL_lt r⟩
  let fR : Fin q → Fin q := fun s => ⟨(ρ (Fin.natAdd p s)).val - p, by
    have := (ρ (Fin.natAdd p s)).isLt; have := hR_ge s; omega⟩
  have hfL_inj : Function.Injective fL := fun r₁ r₂ h => by
    have hval : (ρ (Fin.castAdd q r₁)).val = (ρ (Fin.castAdd q r₂)).val := by
      simpa [fL] using congrArg Fin.val h
    have hfin : Fin.castAdd q r₁ = Fin.castAdd q r₂ := ρ.injective (Fin.ext hval)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hfR_inj : Function.Injective fR := fun s₁ s₂ h => by
    have hval : (ρ (Fin.natAdd p s₁)).val - p = (ρ (Fin.natAdd p s₂)).val - p := by
      simpa [fR] using congrArg Fin.val h
    have h1 := hR_ge s₁
    have h2 := hR_ge s₂
    have hval' : (ρ (Fin.natAdd p s₁)).val = (ρ (Fin.natAdd p s₂)).val := by omega
    have hfin : Fin.natAdd p s₁ = Fin.natAdd p s₂ := ρ.injective (Fin.ext hval')
    have hv := congrArg Fin.val hfin
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  let πL : Equiv.Perm (Fin p) := Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL_inj)
  let πR : Equiv.Perm (Fin q) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR_inj)
  refine ⟨πL, πR, ?_⟩
  ext k
  refine Fin.addCases (fun r => ?_) (fun s => ?_) k
  · simp [blockPerm_castAdd, πL, fL]
  · have hge := hR_ge s
    simp only [blockPerm_natAdd, Fin.val_natAdd]
    change (ρ (Fin.natAdd p s)).val = p + ((ρ (Fin.natAdd p s)).val - p)
    omega

private lemma pad_sets {p q n : ℕ} (A B : Fin n → Finset ℕ)
    (hok : (∀ i, (A i).card ≤ p ∧ (B i).card ≤ q ∧ Disjoint (A i) (B i)) ∧
      ∀ i j, i < j → ¬ Disjoint (A i) (B j)) :
    ∃ A' B' : Fin n → Finset ℕ,
      (∀ i, (A' i).card = p ∧ (B' i).card = q ∧ Disjoint (A' i) (B' i)) ∧
      ∀ i j, i < j → ¬ Disjoint (A' i) (B' j) := by
  classical
  let base : ℕ := (Finset.univ.biUnion A ∪ Finset.univ.biUnion B).sup id + 1
  have hlt_baseA : ∀ i, ∀ x ∈ A i, x < base := fun i x hx => by
    have hmem : x ∈ Finset.univ.biUnion A ∪ Finset.univ.biUnion B :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    have hle : x ≤ (Finset.univ.biUnion A ∪ Finset.univ.biUnion B).sup id :=
      Finset.le_sup (f := id) hmem
    omega
  have hlt_baseB : ∀ i, ∀ x ∈ B i, x < base := fun i x hx => by
    have hmem : x ∈ Finset.univ.biUnion A ∪ Finset.univ.biUnion B :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    have hle : x ≤ (Finset.univ.biUnion A ∪ Finset.univ.biUnion B).sup id :=
      Finset.le_sup (f := id) hmem
    omega
  let freshA : Fin n → Finset ℕ := fun i =>
    (Finset.range (p - (A i).card)).image (fun t => base + (2 * i.val) * (p + q) + t)
  let freshB : Fin n → Finset ℕ := fun i =>
    (Finset.range (q - (B i).card)).image (fun t => base + (2 * i.val + 1) * (p + q) + t)
  let A' : Fin n → Finset ℕ := fun i => A i ∪ freshA i
  let B' : Fin n → Finset ℕ := fun i => B i ∪ freshB i
  refine ⟨A', B', ?_, ?_⟩
  · intro i
    have hi := hok.1 i
    have hdisj_AfA : Disjoint (A i) (freshA i) := by
      rw [Finset.disjoint_left]
      intro x hxA hxF
      rcases Finset.mem_image.mp hxF with ⟨t, _, rfl⟩
      have := hlt_baseA i _ hxA
      omega
    have hdisj_BfB : Disjoint (B i) (freshB i) := by
      rw [Finset.disjoint_left]
      intro x hxB hxF
      rcases Finset.mem_image.mp hxF with ⟨t, _, rfl⟩
      have := hlt_baseB i _ hxB
      omega
    have hdisj_AfB : Disjoint (A i) (freshB i) := by
      rw [Finset.disjoint_left]
      intro x hxA hxF
      rcases Finset.mem_image.mp hxF with ⟨t, _, rfl⟩
      have := hlt_baseA i _ hxA
      omega
    have hdisj_BfA : Disjoint (B i) (freshA i) := by
      rw [Finset.disjoint_left]
      intro x hxB hxF
      rcases Finset.mem_image.mp hxF with ⟨t, _, rfl⟩
      have := hlt_baseB i _ hxB
      omega
    have hdisj_fAfB : Disjoint (freshA i) (freshB i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨t₂, ht₂, hEq⟩
      have ht₁' : t₁ < p - (A i).card := Finset.mem_range.mp ht₁
      have ht₂' : t₂ < q - (B i).card := Finset.mem_range.mp ht₂
      have hmul : (2 * i.val + 1) * (p + q) = (2 * i.val) * (p + q) + (p + q) := by ring
      omega
    have hcard_fA : (freshA i).card = p - (A i).card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    have hcard_fB : (freshB i).card = q - (B i).card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj_AfA, hcard_fA]; omega
    · rw [Finset.card_union_of_disjoint hdisj_BfB, hcard_fB]; omega
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hi.2.2, hdisj_AfB⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_BfA.symm, hdisj_fAfB⟩⟩
  · intro i j hij hdisj'
    exact hok.2 i j hij (Disjoint.mono Finset.subset_union_left Finset.subset_union_left hdisj')

end Hps18vMaskBoundAux

open Hps18vMaskBoundAux in
theorem Conjectures.Goldbach.Hps18vMaskBound : (by
  classical
  exact
    ∀ p q : ℕ,
      let ok := fun (n : ℕ) (A B : Fin n → Finset ℕ) =>
        (∀ i, (A i).card ≤ p ∧ (B i).card ≤ q ∧ Disjoint (A i) (B i)) ∧
        ∀ i j, i < j → ¬ Disjoint (A i) (B j)
      let m := Nat.choose (p+q) p
      (∀ n A B, ok n A B → n ≤ m) ∧
        ∃ A B, ok m A B) := by
  classical
  intro p q ok m
  constructor
  · -- Part 1: Upper bound n ≤ Nat.choose (p + q) p
    intro n A B hok
    rcases pad_sets A B hok with ⟨A', B', hcard', hmeet'⟩
    -- Bijections a i : Fin p ≃ A' i and b i : Fin q ≃ B' i
    let a : Fin n → Fin p → ℕ := fun i r => ((A' i).equivFinOfCardEq (hcard' i).1).symm r
    let b : Fin n → Fin q → ℕ := fun i s => ((B' i).equivFinOfCardEq (hcard' i).2.1).symm s
    have ha_mem : ∀ i r, a i r ∈ A' i := fun i r =>
      (((A' i).equivFinOfCardEq (hcard' i).1).symm r).2
    have hb_mem : ∀ i s, b i s ∈ B' i := fun i s =>
      (((B' i).equivFinOfCardEq (hcard' i).2.1).symm s).2
    have ha_inj : ∀ i, Function.Injective (a i) := fun i r₁ r₂ h =>
      ((A' i).equivFinOfCardEq (hcard' i).1).symm.injective (Subtype.ext h)
    have hb_inj : ∀ i, Function.Injective (b i) := fun i s₁ s₂ h =>
      ((B' i).equivFinOfCardEq (hcard' i).2.1).symm.injective (Subtype.ext h)
    -- Vandermonde determinant matrix M i j
    let c : Fin n → Fin n → Fin (p + q) → ℚ := fun i j =>
      Fin.addCases (fun r : Fin p => (a i r : ℚ)) (fun s : Fin q => (b j s : ℚ))
    let M : Fin n → Fin n → ℚ := fun i j => (Matrix.vandermonde (c i j)).det
    -- Diagonal M i i ≠ 0
    have hM_diag : ∀ i : Fin n, M i i ≠ 0 := by
      intro i
      rw [show M i i = (Matrix.vandermonde (c i i)).det from rfl, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun k₁ _ => Finset.prod_ne_zero_iff.mpr fun k₂ hk₂ => ?_
      have hne : k₁ ≠ k₂ := ne_of_lt (Finset.mem_Ioi.mp hk₂)
      refine sub_ne_zero.mpr fun heq => hne ?_
      have hc_inj : Function.Injective (c i i) := by
        intro x y
        refine Fin.addCases (fun r₁ => ?_) (fun s₁ => ?_) x
        · refine Fin.addCases (fun r₂ => ?_) (fun s₂ => ?_) y
          · intro hxy
            simp only [c, Fin.addCases_left, Nat.cast_inj] at hxy
            rw [ha_inj i hxy]
          · intro hxy
            simp only [c, Fin.addCases_left, Fin.addCases_right, Nat.cast_inj] at hxy
            exact absurd (hxy ▸ ha_mem i r₁) (Finset.disjoint_right.mp (hcard' i).2.2 (hb_mem i s₂))
        · refine Fin.addCases (fun r₂ => ?_) (fun s₂ => ?_) y
          · intro hxy
            simp only [c, Fin.addCases_left, Fin.addCases_right, Nat.cast_inj] at hxy
            exact absurd (hxy.symm ▸ ha_mem i r₂) (Finset.disjoint_right.mp (hcard' i).2.2 (hb_mem i s₁))
          · intro hxy
            simp only [c, Fin.addCases_right, Nat.cast_inj] at hxy
            rw [hb_inj i hxy]
      exact (hc_inj heq).symm
    -- Upper triangle M i j = 0 for i < j
    have hM_upper : ∀ i j : Fin n, i < j → M i j = 0 := by
      intro i j hij
      have hnotdisj := hmeet' i j hij
      rw [Finset.not_disjoint_iff] at hnotdisj
      rcases hnotdisj with ⟨x, hxA, hxB⟩
      let r : Fin p := (A' i).equivFinOfCardEq (hcard' i).1 ⟨x, hxA⟩
      let s : Fin q := (B' j).equivFinOfCardEq (hcard' j).2.1 ⟨x, hxB⟩
      have har : a i r = x := by simp [a, r]
      have hbs : b j s = x := by simp [b, s]
      have hne : Fin.castAdd q r ≠ Fin.natAdd p s := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      refine Matrix.det_zero_of_row_eq hne ?_
      ext k
      simp only [Matrix.vandermonde, Matrix.of_apply, c, Fin.addCases_left, Fin.addCases_right,
        har, hbs]
    -- Leibniz factorization over Ω = powersetCard p univ
    let Ω : Finset (Finset (Fin (p + q))) := (Finset.univ : Finset (Fin (p + q))).powersetCard p
    have hΩ_card : Ω.card = m := by
      simp [Ω, m]
    have hcanon : ∀ S : {S // S ∈ Ω}, ∃ τ : Equiv.Perm (Fin (p + q)),
        Finset.univ.image (fun r : Fin p => τ (Fin.castAdd q r)) = S.val :=
      fun S => exists_canon_perm S.val (Finset.mem_powersetCard.mp S.2).2
    choose τ hτ using hcanon
    let sL : Equiv.Perm (Fin p) → ℚ := fun πL => (Equiv.Perm.sign (blockPerm πL (1 : Equiv.Perm (Fin q))) : ℚ)
    let sR : Equiv.Perm (Fin q) → ℚ := fun πR => (Equiv.Perm.sign (blockPerm (1 : Equiv.Perm (Fin p)) πR) : ℚ)
    let α : Fin n → {S // S ∈ Ω} → ℚ := fun i S =>
      (Equiv.Perm.sign (τ S) : ℚ) *
        ∑ πL : Equiv.Perm (Fin p), sL πL * ∏ r : Fin p, (a i r : ℚ) ^ (τ S (Fin.castAdd q (πL r))).val
    let β : {S // S ∈ Ω} → Fin n → ℚ := fun S j =>
      ∑ πR : Equiv.Perm (Fin q), sR πR * ∏ s : Fin q, (b j s : ℚ) ^ (τ S (Fin.natAdd p (πR s))).val
    have hM_factor : ∀ i j : Fin n, M i j = ∑ S : {S // S ∈ Ω}, α i S * β S j := by
      intro i j
      rw [show M i j = (Matrix.vandermonde (c i j)).det from rfl, ← Matrix.det_transpose,
          Matrix.det_apply]
      let imgL : Equiv.Perm (Fin (p + q)) → {S // S ∈ Ω} := fun σ =>
        ⟨Finset.univ.image (fun r : Fin p => σ (Fin.castAdd q r)), by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
            have := congrArg Fin.val (σ.injective h)
            exact Fin.ext (by simpa using this)), Finset.card_fin]⟩
      have hmaps : Set.MapsTo imgL ↑(Finset.univ : Finset (Equiv.Perm (Fin (p + q))))
          ↑(Finset.univ : Finset {S // S ∈ Ω}) := fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hαβ : α i S * β S j =
          ∑ π : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
            (Equiv.Perm.sign (τ S * blockPerm π.1 π.2) : ℚ) *
              (∏ r : Fin p, (a i r : ℚ) ^ (τ S (Fin.castAdd q (π.1 r))).val) *
              (∏ s : Fin q, (b j s : ℚ) ^ (τ S (Fin.natAdd p (π.2 s))).val) := by
        dsimp only [α, β]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun πL _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun πR _ => ?_
        have hsgn : (Equiv.Perm.sign (τ S * blockPerm πL πR) : ℚ) =
            (Equiv.Perm.sign (τ S) : ℚ) * sL πL * sR πR := by
          rw [blockPerm_mul_split πL πR, map_mul, map_mul]
          push_cast [sL, sR]
          ring
        rw [hsgn]
        ring
      rw [hαβ]
      symm
      refine Finset.sum_bij (fun π _ => τ S * blockPerm π.1 π.2) ?_ ?_ ?_ ?_
      · intro π _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        change Finset.univ.image (fun r : Fin p => τ S (blockPerm π.1 π.2 (Fin.castAdd q r))) = S.val
        rw [← hτ S]
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, blockPerm_castAdd]
        exact ⟨fun ⟨r, hr⟩ => ⟨π.1 r, hr⟩, fun ⟨r, hr⟩ => ⟨π.1.symm r, by simpa using hr⟩⟩
      · intro π₁ _ π₂ _ heq
        have hblk : blockPerm π₁.1 π₁.2 = blockPerm π₂.1 π₂.2 := mul_left_cancel heq
        apply Prod.ext
        · ext r
          have h := congrArg (fun σ => (σ (Fin.castAdd q r)).val) hblk
          simpa [blockPerm_castAdd] using h
        · ext s
          have h := congrArg (fun σ => (σ (Fin.natAdd p s)).val) hblk
          simp only [blockPerm_natAdd, Fin.val_natAdd] at h
          omega
      · intro σ hσ
        have himgσ : Finset.univ.image (fun r : Fin p => σ (Fin.castAdd q r)) = S.val :=
          congrArg Subtype.val (Finset.mem_filter.mp hσ).2
        let ρ : Equiv.Perm (Fin (p + q)) := (τ S)⁻¹ * σ
        have himgρ : Finset.univ.image (fun r : Fin p => ρ (Fin.castAdd q r)) =
            Finset.univ.image (Fin.castAdd q) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, ρ, Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨r, rfl⟩
            have hmem : σ (Fin.castAdd q r) ∈ S.val := by
              rw [← himgσ]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
            rw [← hτ S] at hmem
            rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
            refine ⟨r', ?_⟩
            rw [← hr']
            simp
          · rintro ⟨r', rfl⟩
            have hmem : τ S (Fin.castAdd q r') ∈ S.val := by
              rw [← hτ S]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ r')
            rw [← himgσ] at hmem
            rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
            refine ⟨r, ?_⟩
            rw [hr]
            simp
        rcases exists_blockPerm_of_imgL ρ himgρ with ⟨πL, πR, hρ⟩
        refine ⟨(πL, πR), Finset.mem_univ _, ?_⟩
        rw [← hρ]
        simp [ρ]
      · intro π _
        have hprod : ∏ k : Fin (p + q), (Matrix.vandermonde (c i j)).transpose ((τ S * blockPerm π.1 π.2) k) k =
            (∏ r : Fin p, (a i r : ℚ) ^ (τ S (Fin.castAdd q (π.1 r))).val) *
            (∏ s : Fin q, (b j s : ℚ) ^ (τ S (Fin.natAdd p (π.2 s))).val) := by
          rw [Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun r _ => ?_
            simp [Matrix.transpose_apply, Matrix.vandermonde, c, blockPerm_castAdd]
          · refine Finset.prod_congr rfl fun s _ => ?_
            simp [Matrix.transpose_apply, Matrix.vandermonde, c, blockPerm_natAdd]
        rw [hprod, Units.smul_def, zsmul_eq_mul, mul_assoc]
    -- Linear independence of α : Fin n → ({S // S ∈ Ω} → ℚ)
    have hlin : LinearIndependent ℚ α := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hnot
      push Not at hnot
      let nz : Finset (Fin n) := Finset.univ.filter (fun i => g i ≠ 0)
      have hnz_ne : nz.Nonempty := by
        rcases hnot with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let j : Fin n := nz.max' hnz_ne
      have hj_ne : g j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
      have hpair : ∑ i : Fin n, g i * M i j = 0 := by
        have h1 : ∑ S : {S // S ∈ Ω}, (∑ i : Fin n, g i * α i S) * β S j = 0 := by
          refine Finset.sum_eq_zero fun S _ => ?_
          have hS := congrFun hg S
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hS
          rw [hS, zero_mul]
        calc ∑ i : Fin n, g i * M i j
            = ∑ i : Fin n, g i * ∑ S : {S // S ∈ Ω}, α i S * β S j :=
                Finset.sum_congr rfl fun i _ => by rw [hM_factor i j]
          _ = ∑ i : Fin n, ∑ S : {S // S ∈ Ω}, (g i * α i S) * β S j :=
                Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ S : {S // S ∈ Ω}, ∑ i : Fin n, (g i * α i S) * β S j := Finset.sum_comm
          _ = ∑ S : {S // S ∈ Ω}, (∑ i : Fin n, g i * α i S) * β S j :=
                Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
          _ = 0 := h1
      have hsingle : ∑ i : Fin n, g i * M i j = g j * M j j := by
        rw [Finset.sum_eq_single j]
        · intro i _ hij
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [hM_upper i j hlt, mul_zero]
          · have hgi0 : g i = 0 := by
              by_contra hgi
              have hle : i ≤ j := Finset.le_max' nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
              exact not_lt_of_ge hle hgt
            rw [hgi0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsingle] at hpair
      rcases mul_eq_zero.mp hpair with h1 | h2
      · exact hj_ne h1
      · exact hM_diag j h2
    have hcard_le : Fintype.card (Fin n) ≤ Module.finrank ℚ ({S // S ∈ Ω} → ℚ) :=
      hlin.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe, hΩ_card] at hcard_le
    exact hcard_le
  · -- Part 2: Sharpness construction for m = Nat.choose (p + q) p
    let U : Finset (Finset ℕ) := (Finset.range (p + q)).powersetCard p
    have hUcard : U.card = m := by simp [U, m]
    let e : Fin m ≃ {S : Finset ℕ // S ∈ U} := (U.equivFinOfCardEq hUcard).symm
    let A : Fin m → Finset ℕ := fun i => (e i).val
    let B : Fin m → Finset ℕ := fun i => Finset.range (p + q) \ (e i).val
    refine ⟨A, B, ?_, ?_⟩
    · intro i
      have hi := Finset.mem_powersetCard.mp (e i).2
      refine ⟨le_of_eq hi.2, ?_, Finset.disjoint_sdiff⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hi.1, Finset.card_range, hi.2]
      omega
    · intro i j hij hdisj
      have hi := Finset.mem_powersetCard.mp (e i).2
      have hj := Finset.mem_powersetCard.mp (e j).2
      have hsub : A i ⊆ A j := by
        intro x hxAi
        have hxU : x ∈ Finset.range (p + q) := hi.1 hxAi
        by_contra hxNotAj
        exact Finset.disjoint_left.mp hdisj hxAi (Finset.mem_sdiff.mpr ⟨hxU, hxNotAj⟩)
      have heq : A i = A j := Finset.eq_of_subset_of_card_le hsub (by rw [hi.2, hj.2])
      exact ne_of_lt hij (e.injective (Subtype.ext heq))
