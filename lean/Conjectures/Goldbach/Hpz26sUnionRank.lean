import Mathlib

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ V ∈ D.powerset, (-1 : ℚ) ^ V.card = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint D.powerset (D.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro V hV hV'
      rw [Finset.mem_image] at hV'
      rcases hV' with ⟨W, _, rfl⟩
      rw [Finset.mem_powerset] at hV
      exact ha (hV (Finset.mem_insert_self a W))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (D.powerset : Set (Finset α)) := by
      intro V₁ hV₁ V₂ hV₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hV₁ hV₂
      have h1 : a ∉ V₁ := fun h => ha (hV₁ h)
      have h2 : a ∉ V₂ := fun h => ha (hV₂ h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_image hinj]
    have hneg : ∑ V ∈ D.powerset, (-1 : ℚ) ^ (insert a V).card =
        - ∑ V ∈ D.powerset, (-1 : ℚ) ^ V.card := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro V hV
      rw [Finset.mem_powerset] at hV
      have haV : a ∉ V := fun h => ha (hV h)
      rw [Finset.card_insert_of_notMem haV, pow_succ]
      ring
    have hne : insert a D ≠ ∅ := Finset.insert_ne_empty a D
    rw [hneg, add_neg_cancel]
    simp only [hne, ↓reduceIte]

private def zetaMat (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ :=
  fun S X => if X ⊆ S then 1 else 0

private def mobiusMat (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ :=
  fun S X => if X ⊆ S then (-1 : ℚ) ^ (S \ X).card else 0

private lemma mobius_mul_zeta (n : ℕ) : mobiusMat n * zetaMat n = 1 := by
  ext S X
  simp only [Matrix.mul_apply, zetaMat, mobiusMat, Matrix.one_apply]
  by_cases hXS : X ⊆ S
  · have hsum : (∑ U : Finset (Fin n),
        (if U ⊆ S then (-1 : ℚ) ^ (S \ U).card else 0) * (if X ⊆ U then (1 : ℚ) else 0)) =
        ∑ U ∈ Finset.univ.filter (fun U => X ⊆ U ∧ U ⊆ S), (-1 : ℚ) ^ (S \ U).card := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro U _
      by_cases h1 : U ⊆ S <;> by_cases h2 : X ⊆ U <;> simp [h1, h2]
    rw [hsum]
    have hbij : (∑ U ∈ Finset.univ.filter (fun U => X ⊆ U ∧ U ⊆ S), (-1 : ℚ) ^ (S \ U).card) =
        ∑ V ∈ (S \ X).powerset, (-1 : ℚ) ^ V.card := by
      apply Finset.sum_bij (fun U _ => S \ U)
      · intro U hU
        rw [Finset.mem_filter] at hU
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hU.2.1
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [Finset.mem_filter] at hU₁ hU₂
        have h1 : S \ (S \ U₁) = U₁ := Finset.sdiff_sdiff_eq_self hU₁.2.2
        have h2 : S \ (S \ U₂) = U₂ := Finset.sdiff_sdiff_eq_self hU₂.2.2
        rw [← h1, ← h2, heq]
      · intro V hV
        rw [Finset.mem_powerset] at hV
        refine ⟨S \ V, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, Finset.sdiff_subset⟩
          intro a haX
          refine Finset.mem_sdiff.mpr ⟨hXS haX, fun haV => (Finset.mem_sdiff.mp (hV haV)).2 haX⟩
        · exact Finset.sdiff_sdiff_eq_self (hV.trans Finset.sdiff_subset)
      · intro U _
        rfl
    rw [hbij, sum_powerset_neg_one_pow]
    by_cases hSX : S = X
    · subst hSX
      simp
    · have hne : S \ X ≠ ∅ := by
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hSX (Finset.Subset.antisymm hemp hXS)
      simp [hSX, hne]
  · have hne : S ≠ X := fun h => hXS (h ▸ Finset.Subset.refl X)
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro U _
    by_cases h1 : U ⊆ S
    · have h2 : ¬ X ⊆ U := fun h => hXS (h.trans h1)
      simp [h1, h2]
    · simp [h1]

theorem Conjectures.Goldbach.Hpz26sUnionRank : (by
  classical
  exact
    ∀ (p q : ℕ) (C K : Matrix (Finset (Fin p)) (Finset (Fin q)) ℚ),
      (∀ (S : Finset (Fin p)) (T : Finset (Fin q)), K S T = ∑ X ∈ S.powerset, ∑ Y ∈ T.powerset, C X Y) →
      K.rank = C.rank) := by
  intro p q C K hK
  have hpow : ∀ {n : ℕ} (S : Finset (Fin n)), S.powerset = Finset.univ.filter (fun X => X ⊆ S) := by
    intro n S; ext X; simp
  have hKeq : K = zetaMat p * C * (zetaMat q).transpose := by
    ext S T
    rw [hK S T]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, zetaMat]
    trans (∑ X : Finset (Fin p), if X ⊆ S then ∑ Y : Finset (Fin q), if Y ⊆ T then C X Y else 0 else 0)
    · rw [← Finset.sum_filter, ← hpow S]
      apply Finset.sum_congr rfl
      intro X _
      rw [← Finset.sum_filter, ← hpow T]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      by_cases hXS : X ⊆ S
      · simp only [hXS, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl
        intro Y _
        by_cases hYT : Y ⊆ T <;> simp [hYT]
      · simp [hXS]
  have hMpZp : mobiusMat p * zetaMat p = 1 := mobius_mul_zeta p
  have hMqZq : mobiusMat q * zetaMat q = 1 := mobius_mul_zeta q
  have hCeq : C = mobiusMat p * K * (mobiusMat q).transpose := by
    rw [hKeq]
    calc C = (1 : Matrix (Finset (Fin p)) (Finset (Fin p)) ℚ) * C *
              (1 : Matrix (Finset (Fin q)) (Finset (Fin q)) ℚ).transpose := by simp
      _ = (mobiusMat p * zetaMat p) * C * (mobiusMat q * zetaMat q).transpose := by rw [hMpZp, hMqZq]
      _ = mobiusMat p * (zetaMat p * C * (zetaMat q).transpose) * (mobiusMat q).transpose := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
  apply le_antisymm
  · rw [hKeq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hCeq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
