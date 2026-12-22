import Mathlib

theorem Conjectures.Bsd.ClosureEisensteinRootIso : (by classical exact ∀ {A C₀ : Type*} [CommRing A] [CommRing C₀] [Nontrivial A] {ι : A →+* C₀} {y : C₀} {f : Polynomial A}, (∀ S : Subring C₀, (∀ a : A, ι a ∈ S) → y ∈ S → ∀ z : C₀, z ∈ S) → Function.Injective ι → Prime f → Polynomial.Monic f → Polynomial.eval₂ ι y f = 0 → ∃ e : AdjoinRoot f ≃+* C₀, (∀ a : A, e (AdjoinRoot.of f a) = ι a) ∧ e (AdjoinRoot.root f) = y) := by
  classical
  intro A C₀ _ _ _ ι y f hgen hinj hf hmon hroot
  let q : AdjoinRoot f →+* C₀ := AdjoinRoot.lift ι y hroot
  have hsurj : Function.Surjective q := by
    intro z
    exact hgen q.range (fun a => ⟨AdjoinRoot.of f a, AdjoinRoot.lift_of hroot⟩)
      ⟨AdjoinRoot.root f, AdjoinRoot.lift_root hroot⟩ z
  haveI : IsDomain (AdjoinRoot f) := AdjoinRoot.isDomain_of_prime hf
  haveI : Module.Finite A (AdjoinRoot f) := (AdjoinRoot.powerBasis' hmon).finite
  have hinj_q : Function.Injective q := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply Ideal.eq_bot_of_under_eq_bot (R := A)
    rw [Ideal.under_def, AdjoinRoot.algebraMap_eq, RingHom.comap_ker, AdjoinRoot.lift_comp_of]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  exact ⟨RingEquiv.ofBijective q ⟨hinj_q, hsurj⟩,
    fun a => AdjoinRoot.lift_of hroot, AdjoinRoot.lift_root hroot⟩
