import Mathlib

open scoped TensorProduct

theorem Conjectures.Bsd.ClosureAffinesolTensorEquiv : (by classical exact ∀ {R S L A : Type*} [CommRing R] [CommRing S] [CommRing L] [CommRing A] [Algebra R S] [Algebra R A] (σ : S →+* L), Nonempty ({x : TensorProduct R S A →+* L // ∀ s : S, x (algebraMap S (TensorProduct R S A) s) = σ s} ≃ {f : A →+* L // ∀ r : R, f (algebraMap R A r) = σ (algebraMap R S r)})) := by
  classical
  intro R S L A _ _ _ _ _ _ σ
  letI : Algebra S L := σ.toAlgebra
  letI : Algebra R L := (σ.comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨{
    toFun := fun x =>
      ⟨x.val.comp (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom,
        fun r => by
          change x.val (1 ⊗ₜ[R] algebraMap R A r) = σ (algebraMap R S r)
          have h1 : (1 : S) ⊗ₜ[R] algebraMap R A r = algebraMap S (S ⊗[R] A) (algebraMap R S r) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              ← Algebra.algebraMap_eq_smul_one]
            rfl
          rw [h1, x.property]⟩
    invFun := fun f =>
      let fAlg : A →ₐ[R] L := { f.val with commutes' := f.property }
      let extAlg : S ⊗[R] A →ₐ[S] L :=
        Algebra.TensorProduct.lift (Algebra.ofId S L) fAlg (fun _ _ => Commute.all _ _)
      ⟨extAlg.toRingHom, fun s => extAlg.commutes s⟩
    left_inv := fun x => by
      apply Subtype.ext
      apply RingHom.ext
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul s a =>
        change σ s * x.val ((1 : S) ⊗ₜ[R] a) = x.val (s ⊗ₜ[R] a)
        rw [← x.property s, ← map_mul]
        congr 1
        change (s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] a) = s ⊗ₜ[R] a
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add u w ihu ihw =>
        rw [map_add, map_add, ihu, ihw]
    right_inv := fun f => by
      apply Subtype.ext
      apply RingHom.ext
      intro a
      change σ 1 * f.val a = f.val a
      rw [map_one, one_mul]
  }⟩
