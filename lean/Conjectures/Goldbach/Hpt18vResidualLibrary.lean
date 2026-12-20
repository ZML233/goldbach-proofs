import Mathlib

private theorem costSpan {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : ℕ → ℕ) (f : ℕ → V) (I : Finset ℕ) :
    ∃ P ⊆ I, LinearIndepOn ℚ f (P : Set ℕ) ∧
      ∀ i ∈ I, f i ∈ Submodule.span ℚ (f '' {j | j ∈ P ∧ c j ≤ c i}) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨x, hx, hm⟩ := I.exists_max_image c hI
      obtain ⟨P, hP, hi, hs⟩ :=
        ih (I.erase x) (Finset.erase_ssubset hx)
      have hPI : P ⊆ I := hP.trans (Finset.erase_subset x I)
      by_cases h : f x ∈ Submodule.span ℚ (f '' (P : Set ℕ))
      · refine ⟨P, hPI, hi, ?_⟩
        intro i hI'
        by_cases e : i = x
        · subst i
          have hu : (P : Set ℕ) ⊆ {j | j ∈ P ∧ c j ≤ c x} :=
            fun j hj => ⟨hj, hm j (hPI hj)⟩
          exact Submodule.span_mono (Set.image_mono hu) h
        · exact hs i (Finset.mem_erase.mpr ⟨e, hI'⟩)
      · refine ⟨insert x P, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hx hPI
        · rw [Finset.coe_insert]
          exact hi.insert h
        · intro i hI'
          by_cases e : i = x
          · subst i
            exact Submodule.subset_span ⟨x, ⟨Finset.mem_insert_self _ _, le_rfl⟩, rfl⟩
          · apply Submodule.span_mono (Set.image_mono ?_)
              (hs i (Finset.mem_erase.mpr ⟨e, hI'⟩))
            exact fun j hj => ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst I
      exact ⟨∅, Finset.empty_subset _, by simp,
        fun i hi => (Finset.notMem_empty i hi).elim⟩


theorem Conjectures.Goldbach.Hpt18vResidualLibrary : (by
  classical
  exact
    ∀ (I X : Finset ℕ) (F : ℕ → Finset (Finset ℕ)) (c : ℕ → ℕ) (d q : ℕ),
      d ≤ q → q ≤ X.card →
      let ok := fun (i : ℕ) (U : Finset ℕ) => ∀ e ∈ F i, ¬ e ⊆ U
      let v := fun (i : ℕ) (U : Finset ℕ) => if ok i U then (1 : ℚ) else 0
      (∀ i ∈ I, ∃ w : Finset ℕ → ℚ, ∀ U ∈ X.powersetCard q,
        (∑ A ∈ U.powersetCard d, w A) = v i U) →
      ∃ P ⊆ I, P.card ≤ Nat.choose X.card d ∧
        (∀ U ∈ X.powersetCard q, ∀ b : ℕ,
          ((∃ i ∈ I, c i ≤ b ∧ ok i U) ↔ (∃ i ∈ P, c i ≤ b ∧ ok i U))) ∧
        ∀ a : ℕ → ℚ, (∀ U ∈ X.powersetCard q, (∑ i ∈ P, a i * v i U) = 0) →
          ∀ i ∈ P, a i = 0) := by
  classical
  intro I X F c d q hd hq
  dsimp only
  intro hw
  let V := ↥(X.powersetCard q)
  let W := ↥(X.powersetCard d)
  let v : ℕ → V → ℚ := fun i U => if ∀ e ∈ F i, ¬ e ⊆ (U : Finset ℕ) then 1 else 0
  let incl : (U : V) → ↥((U : Finset ℕ).powersetCard d) → W :=
    fun U A => ⟨A, Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp A.property).1.trans
        (Finset.mem_powersetCard.mp U.property).1, (Finset.mem_powersetCard.mp A.property).2⟩⟩
  let L : (W → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun f U => ∑ A ∈ ((U : Finset ℕ).powersetCard d).attach, f (incl U A)
      map_add' := by
        intro f g
        ext U
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro k f
        ext U
        simp [Finset.mul_sum, smul_eq_mul] }
  obtain ⟨P, hP, hi, hspan⟩ := costSpan c v I
  have hsrc : ∀ i : ↥P, ∃ w : W → ℚ, L w = v i := by
    intro i
    obtain ⟨w, hw'⟩ := hw i (hP i.property)
    refine ⟨fun A => w A, funext fun U => ?_⟩
    change (∑ A ∈ ((U : Finset ℕ).powersetCard d).attach, w (A : Finset ℕ)) = v i U
    rw [Finset.sum_attach]
    exact hw' U U.property
  choose g hg using hsrc
  have hIg : LinearIndependent ℚ g := by
    apply LinearIndependent.of_comp L
    have hh : L ∘ g = fun i : ↥P => v i := funext hg
    rw [hh]
    exact hi
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · simpa [W, Finset.card_powersetCard] using hIg.fintype_card_le_finrank
  · intro U hU b
    let U' : V := ⟨U, hU⟩
    constructor
    · rintro ⟨i, hii, hib, hok⟩
      by_contra hno
      let ev : (V → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj U'
      have hk : Submodule.span ℚ (v '' {j | j ∈ P ∧ c j ≤ c i}) ≤ ev.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, ⟨hj, hc⟩, rfl⟩
        have hz : ¬ ∀ e ∈ F j, ¬ e ⊆ U := fun hy => hno ⟨j, hj, hc.trans hib, hy⟩
        change v j U' = 0
        simp [v, U', hz]
      have hz := hk (hspan i hii)
      change v i U' = 0 at hz
      have h1 : v i U' = 1 := if_pos hok
      rw [h1] at hz
      norm_num at hz
    · rintro ⟨i, hii, hi₁, hi₂⟩
      exact ⟨i, hP hii, hi₁, hi₂⟩
  · intro a ha
    apply (linearIndepOn_iff'.mp hi) P a (Set.Subset.rfl)
    ext U
    simpa [Pi.smul_apply, smul_eq_mul, v] using ha U U.property

