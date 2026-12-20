import Mathlib

theorem Conjectures.Goldbach.Hpz30aSignedSupport : (by
  classical
  exact
    ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
      (∑ F ∈ E.powerset.filter (fun F => F.image Prod.fst = X ∧ F.image Prod.snd = Y),
         (-1 : ℤ)^F.card) =
        (-1 : ℤ)^(X.card + Y.card) *
        ∑ S ∈ X.powerset.filter (fun S => ∀ y ∈ Y, ∃ x ∈ S, (x,y) ∈ E),
          (-1 : ℤ)^S.card) := by
  classical
  intro X Y E
  have hpow : ∀ {α : Type} [DecidableEq α] (A : Finset α),
      (∑ B ∈ A.powerset, (-1 : ℤ) ^ B.card) = if A = ∅ then 1 else 0 := by
    intro α _ A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s has _ =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          have h0 : ∑ B ∈ s.powerset, ((-1 : ℤ) ^ B.card + (-1 : ℤ) ^ (insert a B).card) = 0 := by
            apply Finset.sum_eq_zero
            intro B hB
            have haB : a ∉ B := fun h => has (Finset.mem_powerset.mp hB h)
            rw [Finset.card_insert_of_notMem haB, pow_succ]
            ring
          rw [h0, if_neg (Finset.insert_ne_empty a s)]
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha₁ : a ∉ B₁ := fun h => has (Finset.mem_powerset.mp hB₁ h)
          have ha₂ : a ∉ B₂ := fun h => has (Finset.mem_powerset.mp hB₂ h)
          have h1 := congrArg (fun S => S.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
      · rw [Finset.disjoint_left]
        intro B hB₁ hB₂
        rcases Finset.mem_image.mp hB₂ with ⟨B', _, rfl⟩
        exact has (Finset.mem_powerset.mp hB₁ (Finset.mem_insert_self a B'))
  have hIE : ∀ (A B : Finset ℕ), B ⊆ A →
      (∑ S ∈ A.powerset, if B ⊆ S then (-1 : ℤ) ^ (A.card + S.card) else 0) =
      if B = A then 1 else 0 := by
    intro A B hBA
    rw [← Finset.sum_filter]
    have hbij : (∑ S ∈ A.powerset.filter (fun S => B ⊆ S), (-1 : ℤ) ^ (A.card + S.card)) =
        ∑ T ∈ (A \ B).powerset, (-1 : ℤ) ^ T.card := by
      refine Finset.sum_bij (fun S _ => A \ S) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun hxB => hx.2 (hS.2 hxB)⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : S₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
        have h2 : S₂ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro T hT
        have hTAB : T ⊆ A \ B := Finset.mem_powerset.mp hT
        have hTA : T ⊆ A := Finset.Subset.trans hTAB Finset.sdiff_subset
        refine ⟨A \ T, ?_, Finset.sdiff_sdiff_eq_self hTA⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset, fun x hxB => Finset.mem_sdiff.mpr ⟨hBA hxB, fun hxT => (Finset.mem_sdiff.mp (hTAB hxT)).2 hxB⟩⟩
      · intro S hS
        have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hcard : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSA
        have heq_exp : A.card + S.card = (A \ S).card + 2 * S.card := by omega
        rw [heq_exp, pow_add, pow_mul]
        norm_num
    rw [hbij, hpow (A \ B)]
    by_cases h : B = A
    · have h0 : A \ B = ∅ := by rw [h, Finset.sdiff_self]
      rw [if_pos h0, if_pos h]
    · have h0 : A \ B ≠ ∅ := by
        intro hemp
        exact h (Finset.Subset.antisymm hBA (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp only [h, h0, ↓reduceIte]
  let E' : Finset (ℕ × ℕ) := E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)
  have hL_eq : (∑ F ∈ E.powerset.filter (fun F => F.image Prod.fst = X ∧ F.image Prod.snd = Y), (-1 : ℤ) ^ F.card) =
      ∑ F ∈ E'.powerset, if F.image Prod.fst = X ∧ F.image Prod.snd = Y then (-1 : ℤ) ^ F.card else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext F
    simp only [E', Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hFE, hFX, hFY⟩
      refine ⟨fun e heF => Finset.mem_filter.mpr ⟨hFE heF, ?_, ?_⟩, hFX, hFY⟩
      · rw [← hFX]; exact Finset.mem_image.mpr ⟨e, heF, rfl⟩
      · rw [← hFY]; exact Finset.mem_image.mpr ⟨e, heF, rfl⟩
    · rintro ⟨hFE', hFX, hFY⟩
      exact ⟨fun e heF => (Finset.mem_filter.mp (hFE' heF)).1, hFX, hFY⟩
  rw [hL_eq]
  have hterm : ∀ F ∈ E'.powerset,
      (if F.image Prod.fst = X ∧ F.image Prod.snd = Y then (-1 : ℤ) ^ F.card else 0) =
      ∑ S ∈ X.powerset, ∑ T ∈ Y.powerset,
        (-1 : ℤ) ^ (X.card + S.card) * (-1 : ℤ) ^ (Y.card + T.card) *
        (if F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T then (-1 : ℤ) ^ F.card else 0) := by
    intro F hF
    have hFE' : F ⊆ E' := Finset.mem_powerset.mp hF
    have hFX : F.image Prod.fst ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, heF, rfl⟩
      exact (Finset.mem_filter.mp (hFE' heF)).2.1
    have hFY : F.image Prod.snd ⊆ Y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, heF, rfl⟩
      exact (Finset.mem_filter.mp (hFE' heF)).2.2
    have h1 := hIE X (F.image Prod.fst) hFX
    have h2 := hIE Y (F.image Prod.snd) hFY
    have hprod : (if F.image Prod.fst = X ∧ F.image Prod.snd = Y then (-1 : ℤ) ^ F.card else 0) =
        (if F.image Prod.fst = X then (1 : ℤ) else 0) *
        (if F.image Prod.snd = Y then (1 : ℤ) else 0) * (-1 : ℤ) ^ F.card := by
      by_cases hX : F.image Prod.fst = X <;> by_cases hY : F.image Prod.snd = Y <;>
        simp only [hX, hY, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul, mul_zero]
    rw [hprod, ← h1, ← h2, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hFS : F.image Prod.fst ⊆ S <;> by_cases hFT : F.image Prod.snd ⊆ T <;>
      simp only [hFS, hFT, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hswap2 : ∀ S ∈ X.powerset,
      (∑ F ∈ E'.powerset, ∑ T ∈ Y.powerset,
        (-1 : ℤ) ^ (X.card + S.card) * (-1 : ℤ) ^ (Y.card + T.card) *
        (if F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T then (-1 : ℤ) ^ F.card else 0)) =
      ∑ T ∈ Y.powerset, (-1 : ℤ) ^ (X.card + S.card) * (-1 : ℤ) ^ (Y.card + T.card) *
        (∑ F ∈ E'.powerset, if F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T then (-1 : ℤ) ^ F.card else 0) := by
    intro S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap2]
  have hinner : ∀ S ∈ X.powerset, ∀ T ∈ Y.powerset,
      (∑ F ∈ E'.powerset, if F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T then (-1 : ℤ) ^ F.card else 0) =
      if (∀ y ∈ T, ¬ ∃ x ∈ S, (x, y) ∈ E) then 1 else 0 := by
    intro S hS T hT
    have hSX : S ⊆ X := Finset.mem_powerset.mp hS
    have hTY : T ⊆ Y := Finset.mem_powerset.mp hT
    let EST : Finset (ℕ × ℕ) := E'.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)
    have hfilt : E'.powerset.filter (fun F => F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T) = EST.powerset := by
      ext F
      simp only [EST, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hFE', hFS, hFT⟩ e heF
        exact Finset.mem_filter.mpr ⟨hFE' heF, hFS (Finset.mem_image.mpr ⟨e, heF, rfl⟩),
          hFT (Finset.mem_image.mpr ⟨e, heF, rfl⟩)⟩
      · intro hFEST
        refine ⟨fun e heF => (Finset.mem_filter.mp (hFEST heF)).1, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨e, heF, rfl⟩
          exact (Finset.mem_filter.mp (hFEST heF)).2.1
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨e, heF, rfl⟩
          exact (Finset.mem_filter.mp (hFEST heF)).2.2
    rw [← Finset.sum_filter, hfilt, hpow EST]
    have hemp_iff : EST = ∅ ↔ ∀ y ∈ T, ¬ ∃ x ∈ S, (x, y) ∈ E := by
      constructor
      · intro hemp y hyT ⟨x, hxS, hxyE⟩
        have hmem : (x, y) ∈ EST :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxyE, hSX hxS, hTY hyT⟩, hxS, hyT⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      · intro hno
        ext ⟨x, y⟩
        simp only [EST, E', Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hxyE, _, _⟩, hxS, hyT⟩
        exact hno y hyT ⟨x, hxS, hxyE⟩
    by_cases h : EST = ∅
    · have h' := hemp_iff.mp h
      rw [if_pos h, if_pos h']
    · have h' : ¬ ∀ y ∈ T, ¬ ∃ x ∈ S, (x, y) ∈ E := fun hc => h (hemp_iff.mpr hc)
      simp only [h, h', ↓reduceIte]
  have hS_step : ∀ S ∈ X.powerset,
      (∑ T ∈ Y.powerset, (-1 : ℤ) ^ (X.card + S.card) * (-1 : ℤ) ^ (Y.card + T.card) *
        (∑ F ∈ E'.powerset, if F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T then (-1 : ℤ) ^ F.card else 0)) =
      (-1 : ℤ) ^ (X.card + Y.card) *
      (if (∀ y ∈ Y, ∃ x ∈ S, (x, y) ∈ E) then (-1 : ℤ) ^ S.card else 0) := by
    intro S hS
    have h1 : (∑ T ∈ Y.powerset, (-1 : ℤ) ^ (X.card + S.card) * (-1 : ℤ) ^ (Y.card + T.card) *
        (∑ F ∈ E'.powerset, if F.image Prod.fst ⊆ S ∧ F.image Prod.snd ⊆ T then (-1 : ℤ) ^ F.card else 0)) =
        (-1 : ℤ) ^ (X.card + Y.card) * (-1 : ℤ) ^ S.card *
        ∑ T ∈ Y.powerset, if (∀ y ∈ T, ¬ ∃ x ∈ S, (x, y) ∈ E) then (-1 : ℤ) ^ T.card else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [hinner S hS T hT]
      split_ifs
      · rw [pow_add, pow_add, pow_add]
        ring
      · ring
    rw [h1]
    let Y0 : Finset ℕ := Y.filter (fun y => ¬ ∃ x ∈ S, (x, y) ∈ E)
    have hY0_filt : Y.powerset.filter (fun T => ∀ y ∈ T, ¬ ∃ x ∈ S, (x, y) ∈ E) = Y0.powerset := by
      ext T
      simp only [Y0, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTY, hno⟩ y hyT
        exact Finset.mem_filter.mpr ⟨hTY hyT, hno y hyT⟩
      · intro hTY0
        exact ⟨fun y hyT => (Finset.mem_filter.mp (hTY0 hyT)).1,
          fun y hyT => (Finset.mem_filter.mp (hTY0 hyT)).2⟩
    rw [← Finset.sum_filter, hY0_filt, hpow Y0]
    have hY0_iff : Y0 = ∅ ↔ ∀ y ∈ Y, ∃ x ∈ S, (x, y) ∈ E := by
      constructor
      · intro hemp y hyY
        by_contra hno
        have hmem : y ∈ Y0 := Finset.mem_filter.mpr ⟨hyY, hno⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty y hmem
      · intro hcov
        ext y
        simp only [Y0, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hyY, hno⟩
        exact hno (hcov y hyY)
    by_cases h : Y0 = ∅
    · have h' := hY0_iff.mp h
      rw [if_pos h, if_pos h', mul_one]
    · have h' : ¬ ∀ y ∈ Y, ∃ x ∈ S, (x, y) ∈ E := fun hc => h (hY0_iff.mpr hc)
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hS_step, ← Finset.mul_sum, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : ∀ y ∈ Y, ∃ x ∈ S, (x, y) ∈ E
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
