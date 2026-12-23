import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Ring.Equiv
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Equiv.Sum
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.WithBot
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M026
import Conjectures.Erdos.MerelMaximalWeil.M027
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M038
import Conjectures.Erdos.MerelMaximalWeil.M039
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042

section Src_DotTwoAffineFrobeniusGroupLikeDraft

open scoped BigOperators TensorProduct
open Algebra.TensorProduct Coalgebra WithConv

namespace DotTwoMerel
noncomputable section
universe u

theorem reducedAffine_eq_of_rationalPoint_eq
    (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] {a b : A}
    (h : ∀ x : A →ₐ[k] k, x a = x b) : a = b := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  apply sub_eq_zero.mp
  apply Ideal.mem_bot.mp
  rw [← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  intro m hm
  let : m.IsMaximal := hm.2
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let : Algebra.IsIntegral k (A ⧸ m) := inferInstance
  let e : k ≃ₐ[k] (A ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let x : A →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ k m (a - b) = 0
  apply e.symm.injective
  rw [map_zero]
  change x (a - b) = 0
  rw [map_sub, h x, sub_self]

private theorem groupLike_of_rationalPoint_mul
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k (H ⊗[k] H)] [IsReduced (H ⊗[k] H)] (a : H)
    (h1 : (1 : WithConv (H →ₐ[k] k)) a = 1)
    (hm : ∀ x y : WithConv (H →ₐ[k] k), (x * y) a = x a * y a) :
    IsGroupLikeElem k a := by
  refine ⟨?_, ?_⟩
  · simpa only [AlgHom.convOne_apply, Algebra.algebraMap_self_apply] using h1
  · apply reducedAffine_eq_of_rationalPoint_eq k
    intro q
    let x : H →ₐ[k] k := q.comp includeLeft
    let y : H →ₐ[k] k := q.comp includeRight
    have hq : q = lift x y (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'
      intro h j
      rw [lift_tmul]
      change q (h ⊗ₜ[k] j) = q (h ⊗ₜ[k] 1) * q (1 ⊗ₜ[k] j)
      rw [← map_mul, tmul_mul_tmul, mul_one, one_mul]
    have he := hm (toConv x) (toConv y)
    rw [AlgHom.convMul_apply] at he
    rw [hq, lift_tmul]
    exact he

def affineGroupPowerPullback (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] (m : ℕ) : H →ₐc[k] H :=
  ((toConv (BialgHom.id k H)) ^ m).ofConv

theorem rationalPoint_affineGroupPowerPullback
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
    (x : WithConv (H →ₐ[k] k)) (m : ℕ) (a : H) :
    x (affineGroupPowerPullback k H m a) = (x ^ m) a := by
  let post : WithConv (H →ₐ[k] H) →* WithConv (H →ₐ[k] k) :=
    { toFun := fun f => toConv (x.ofConv.comp f.ofConv)
      map_one' := by
        apply WithConv.ext
        apply AlgHom.ext
        intro b
        change x ((1 : WithConv (H →ₐ[k] H)) b) = (1 : WithConv (H →ₐ[k] k)) b
        rw [AlgHom.convOne_apply, AlgHom.convOne_apply]
        exact x.ofConv.commutes _
      map_mul' := fun f g => WithConv.ext (AlgHom.comp_convMul_distrib x.ofConv f g) }
  have hp := post.map_pow (toConv (AlgHom.id k H)) m
  have hpost : post (toConv (AlgHom.id k H)) = x := by
    apply WithConv.ext
    apply AlgHom.ext
    intro b
    rfl
  rw [hpost] at hp
  calc
    x (affineGroupPowerPullback k H m a) =
        post (toConv ((toConv (BialgHom.id k H)) ^ m).ofConv.toAlgHom) a := rfl
    _ = (x ^ m) a := by
      rw [BialgHom.toAlgHom_convPow]
      exact congrArg (fun y : WithConv (H →ₐ[k] k) => y a) hp

private def blockMatrix {k I : Type u} [Field k] {n : ℕ} [Fintype I]
    (e : I → Matrix (Fin n) (Fin n) k) (c : I → k) : Matrix (Fin n) (Fin n) k :=
  ∑ i, c i • e i

private theorem blockMatrix_mul_idem {k I : Type u} [Field k] {n : ℕ} [Fintype I]
    (e : I → Matrix (Fin n) (Fin n) k) (he : CompleteOrthogonalIdempotents e)
    (c : I → k) (i : I) : blockMatrix e c * e i = c i • e i := by
  classical
  rw [blockMatrix, Finset.sum_mul]
  simp only [smul_mul_assoc, he.mul_eq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem blockMatrix_mul {k I : Type u} [Field k] {n : ℕ} [Fintype I]
    (e : I → Matrix (Fin n) (Fin n) k) (he : CompleteOrthogonalIdempotents e)
    (c d : I → k) :
    blockMatrix e c * blockMatrix e d = blockMatrix e (fun i => c i * d i) := by
  change blockMatrix e c * (∑ i, d i • e i) = ∑ i, (c i * d i) • e i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, blockMatrix_mul_idem e he, smul_smul, mul_comm (d i) (c i)]

private theorem blockMatrix_injective {k I : Type u} [Field k] {n : ℕ} [Fintype I]
    (e : I → Matrix (Fin n) (Fin n) k) (he : CompleteOrthogonalIdempotents e)
    (hne : ∀ i, e i ≠ 0) : Function.Injective (blockMatrix e) := by
  intro c d hcd
  funext i
  apply smul_left_injective k (hne i)
  have h := congrArg (fun M => M * e i) hcd
  simpa only [blockMatrix_mul_idem e he] using h

theorem affineGroupPowerPullback_groupLike_coefficients
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [Algebra.FiniteType k H] [IsReduced H]
    [Algebra.FiniteType k (H ⊗[k] H)] [IsReduced (H ⊗[k] H)]
    (p : ℕ) [CharP k p] [Fact p.Prime] (n : ℕ) [Nonempty (Fin n)]
    (a : Matrix (Fin n) (Fin n) H)
    (rho : WithConv (H →ₐ[k] k) →* (Matrix (Fin n) (Fin n) k)ˣ)
    (hrho : ∀ x i j, (rho x).val i j = x (a i j)) :
    ∃ (I : Type u) (_ : Fintype I) (m : ℕ) (e : I → Matrix (Fin n) (Fin n) k)
       (chi : I → GroupLike k H),
      ∀ i j, affineGroupPowerPullback k H (p ^ m) (a i j) =
        ∑ t, e t i j • (chi t).val := by
  classical
  let P := WithConv (H →ₐ[k] k)
  obtain ⟨I, hI, m, e, he, hne, hpow⟩ :=
    exists_matrix_frobenius_blocks_of_commutative_representation k p n rho
  let : Fintype I := hI
  choose c _ hc using hpow
  have hb (x : P) : (rho (x ^ (p ^ m))).val = blockMatrix e (c x) := hc x
  have hinj := blockMatrix_injective e he hne
  have h1 : c 1 = (fun _ => 1) := by
    apply hinj
    rw [← hb, one_pow, map_one]
    change (1 : Matrix (Fin n) (Fin n) k) = blockMatrix e _
    simpa only [blockMatrix, one_smul] using he.complete.symm
  have hm (x y : P) : c (x * y) = fun i => c x i * c y i := by
    apply hinj
    rw [← blockMatrix_mul e he, ← hb, ← hb, ← hb, mul_pow, map_mul]
    rfl
  have hex (t : I) : ∃ i j, e t i j ≠ 0 := by
    by_contra! h
    exact hne t (Matrix.ext h)
  choose r s hrs using hex
  let f := affineGroupPowerPullback k H (p ^ m)
  let chi (t : I) : H :=
    (e t (r t) (s t))⁻¹ • ∑ l, e t l (s t) • f (a (r t) l)
  have hχ (x : P) (t : I) : x (chi t) = c x t := by
    have hentry (i j : Fin n) : x (f (a i j)) = (rho (x ^ (p ^ m))).val i j :=
      (rationalPoint_affineGroupPowerPullback k H x _ _).trans (hrho _ _ _).symm
    calc
      x (chi t) = (e t (r t) (s t))⁻¹ *
          (((rho (x ^ (p ^ m))).val * e t) (r t) (s t)) := by
        change x.ofConv (chi t) = _
        simp only [chi, map_smul, map_sum, hentry, smul_eq_mul, Matrix.mul_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        exact mul_comm _ _
      _ = c x t := by
        rw [hb, blockMatrix_mul_idem e he, Matrix.smul_apply, smul_eq_mul]
        calc
          _ = c x t * ((e t (r t) (s t))⁻¹ * e t (r t) (s t)) := by ac_rfl
          _ = _ := by simp [hrs]
  have hgl (t : I) : IsGroupLikeElem k (chi t) := by
    refine groupLike_of_rationalPoint_mul k H _ ((hχ 1 t).trans ?_) ?_
    · rw [h1]
    · intro x y
      rw [hχ, hχ, hχ, hm]
  refine ⟨I, inferInstance, m, e, fun t => ⟨chi t, hgl t⟩, ?_⟩
  intro i j
  apply reducedAffine_eq_of_rationalPoint_eq k
  intro x
  have hx := congrArg (fun M : Matrix (Fin n) (Fin n) k => M i j) (hb (toConv x))
  simp only [blockMatrix, Matrix.sum_apply, Matrix.smul_apply] at hx
  change (toConv x) (affineGroupPowerPullback k H (p ^ m) (a i j)) =
    x (∑ t, e t i j • chi t)
  rw [rationalPoint_affineGroupPowerPullback k H (toConv x), ← hrho, hx, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul]
  change c (toConv x) t * e t i j = e t i j * (toConv x) (chi t)
  rw [hχ, mul_comm]

theorem exists_affineCoefficientPointRepresentation
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
    {n : ℕ} (a : Matrix (Fin n) (Fin n) H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0) :
    ∃ rho : WithConv (H →ₐ[k] k) →* (Matrix (Fin n) (Fin n) k)ˣ,
      ∀ x i j, (rho x).val i j = x (a i j) := by
  let ha : IsUnit a := (a.isUnit_iff_isUnit_det).mpr
    (coalgebraCoefficient_det_isUnit a hΔ hε)
  let F (x : WithConv (H →ₐ[k] k)) : (Matrix (Fin n) (Fin n) k)ˣ :=
    Units.map x.ofConv.toRingHom.mapMatrix.toMonoidHom ha.unit
  have hF (x : WithConv (H →ₐ[k] k)) (i j : Fin n) : (F x).val i j = x (a i j) := by
    change x ((ha.unit).val i j) = x (a i j)
    rw [IsUnit.unit_spec]
  have h1 : F 1 = 1 := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (F 1).val i j = (1 : Matrix (Fin n) (Fin n) k) i j
    rw [hF, AlgHom.convOne_apply, hε, Matrix.one_apply]
    simp
  have hm (x y : WithConv (H →ₐ[k] k)) : F (x * y) = F x * F y := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (F (x * y)).val i j = ((F x).val * (F y).val) i j
    simp only [hF, Matrix.mul_apply, AlgHom.convMul_apply, hΔ, map_sum, lift_tmul]
  exact ⟨{ toFun := F, map_one' := h1, map_mul' := hm }, hF⟩

private theorem groupLikeGroupAlgebra_to_Affine_injective
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Function.Injective (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)) := by
  let F := MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)
  have hF (z : MonoidAlgebra k (GroupLike k H)) :
      F z = z.coeff.sum (fun a b => b • a.val) := by
    change MonoidAlgebra.lift k H _ (GroupLike.valMonoidHom k H) z = _
    exact MonoidAlgebra.lift_apply _ _
  intro x y hxy
  apply MonoidAlgebra.coeff_injective
  apply (linearIndep_groupLikeVal (R := k) (A := H))
  simpa only [Finsupp.linearCombination_apply, ← hF] using hxy

theorem affineGroupPowerPullback_factors_through_characters
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [Algebra.FiniteType k H] [IsReduced H]
    [Algebra.FiniteType k (H ⊗[k] H)] [IsReduced (H ⊗[k] H)]
    (p : ℕ) [CharP k p] [Fact p.Prime] {n : ℕ} [Nonempty (Fin n)]
    (a : Matrix (Fin n) (Fin n) H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0)
    (hgen : Algebra.adjoin k (Set.range (Function.uncurry a)) = ⊤) :
    ∃ (m : ℕ) (q : H →ₐc[k] MonoidAlgebra k (GroupLike k H)),
      (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)).comp q =
        affineGroupPowerPullback k H (p ^ m) := by
  classical
  obtain ⟨rho, hrho⟩ := exists_affineCoefficientPointRepresentation k H a hΔ hε
  obtain ⟨I, hI, m, e, chi, hc⟩ :=
    affineGroupPowerPullback_groupLike_coefficients k H p n a rho hrho
  let : Fintype I := hI
  let A := MonoidAlgebra k (GroupLike k H)
  let i : A →ₐc[k] H := MonoidAlgebra.liftGroupLikeBialgHom
  let F := affineGroupPowerPullback k H (p ^ m)
  have hi : Function.Injective i := groupLikeGroupAlgebra_to_Affine_injective k H
  have hs (t : I) (x : k) : i (MonoidAlgebra.single (chi t) x) = x • (chi t).val := by
    change MonoidAlgebra.lift k H _ (GroupLike.valMonoidHom k H)
      (MonoidAlgebra.single (chi t) x) = _
    exact MonoidAlgebra.lift_single _ _ _
  have hle : (⊤ : Subalgebra k H) ≤ i.toAlgHom.range.comap F.toAlgHom := by
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro _ ⟨⟨j,l⟩, rfl⟩
    refine ⟨∑ t, MonoidAlgebra.single (chi t) (e t j l), ?_⟩
    change i (∑ t, MonoidAlgebra.single (chi t) (e t j l)) =
      affineGroupPowerPullback k H (p ^ m) (a j l)
    rw [map_sum, hc]
    exact Finset.sum_congr rfl (fun t _ => hs t _)
  let eI := AlgEquiv.ofInjective i.toAlgHom hi
  let q₀ : H →ₐ[k] i.toAlgHom.range := F.toAlgHom.codRestrict i.toAlgHom.range
    (fun z => hle (Algebra.mem_top (x := z)))
  let q : H →ₐ[k] A := eI.symm.toAlgHom.comp q₀
  have hq (z : H) : i (q z) = F z :=
    congrArg Subtype.val (eI.apply_symm_apply (q₀ z))
  have hqi : i.toAlgHom.comp q = F.toAlgHom := AlgHom.ext hq
  have hqε : (Bialgebra.counitAlgHom k A).comp q = Bialgebra.counitAlgHom k H := by
    apply AlgHom.ext
    intro z
    change Coalgebra.counit (R := k) (q z) = Coalgebra.counit (R := k) z
    rw [← CoalgHomClass.counit_comp_apply i, hq, CoalgHomClass.counit_comp_apply F]
  have hqΔ : (Algebra.TensorProduct.map q q).comp (Bialgebra.comulAlgHom k H) =
      (Bialgebra.comulAlgHom k A).comp q := by
    have hti : Function.Injective (Algebra.TensorProduct.map i.toAlgHom i.toAlgHom) :=
      TensorProduct.map_injective_of_flat_flat
        i.toAlgHom.toLinearMap i.toAlgHom.toLinearMap hi hi
    apply AlgHom.ext
    intro z
    apply hti
    change ((Algebra.TensorProduct.map i.toAlgHom i.toAlgHom).comp
      (Algebra.TensorProduct.map q q)) (Coalgebra.comul (R := k) z) =
      (Algebra.TensorProduct.map i.toAlgHom i.toAlgHom) (Coalgebra.comul (R := k) (q z))
    rw [← Algebra.TensorProduct.map_comp, hqi]
    calc
      _ = Coalgebra.comul (R := k) (F z) :=
        AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom F) z
      _ = _ := by
        rw [← hq z]
        exact (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom i) (q z)).symm
  refine ⟨m, BialgHom.ofAlgHom q hqε hqΔ, ?_⟩
  exact BialgHom.ext hq

theorem affineCharacterFactor_through_splitTorusAlgebra
    (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Module.Free ℤ (Additive (GroupLike k H))]
    [Module.Finite ℤ (Additive (GroupLike k H))]
    (F : H →ₐc[k] H) (q : H →ₐc[k] MonoidAlgebra k (GroupLike k H))
    (hq : (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)).comp q = F) :
    ∃ (r : ℕ) (j : AddMonoidAlgebra k (Fin r → ℤ) →ₐc[k] H)
       (q' : H →ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)), j.comp q' = F := by
  let M := Additive (GroupLike k H)
  let r := Module.finrank ℤ M
  let b : Module.Basis (Fin r) ℤ M := Module.finBasis ℤ M
  let e : MonoidAlgebra k (GroupLike k H) ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ) :=
    (MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k H)).trans
      (AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv)
  refine ⟨r, (MonoidAlgebra.liftGroupLikeBialgHom).comp e.symm.toBialgHom,
    e.toBialgHom.comp q, ?_⟩
  apply BialgHom.ext
  intro z
  change MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H) (e.symm (e (q z))) = F z
  rw [e.symm_apply_apply]
  exact congrArg (fun f : H →ₐc[k] H => f z) hq

end
end DotTwoMerel

end Src_DotTwoAffineFrobeniusGroupLikeDraft

section Src_DotTwoCofiniteSplitDraft

open Filter Topology Asymptotics NumberField IsDedekindDomain
open scoped ENNReal

namespace DotTwoFrobeniusDensity

private theorem log_sub_one_tendsto_bot :
    Tendsto (fun s : ℝ => Real.log (s - 1)) (𝓝[>] 1) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Set.mem_Ioi, sub_pos] using hs

private theorem log_sub_one_not_bigO :
    ¬ ((fun s : ℝ => Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ))) := by
  intro h
  rw [isBigO_one_iff] at h
  obtain ⟨C, hC⟩ := h
  simp only [eventually_map] at hC
  have hC' := log_sub_one_tendsto_bot.eventually (eventually_lt_atBot (-C - 1))
  obtain ⟨s, hs₁, hs₂⟩ := (hC.and hC').exists
  rw [Real.norm_eq_abs] at hs₁
  linarith [(abs_le.mp hs₁).1]

private theorem degree_eq_one_of_primeSum_comparison (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] (D : ℕ)
    (hD : (fun s : ℝ => (primeSum L s).toReal - (D : ℝ) * (primeSum K s).toReal)
      =O[𝓝[>] 1] (fun _ => (1 : ℝ))) : D = 1 := by
  by_contra hd
  have hdR : (D : ℝ) ≠ 1 := by exact_mod_cast hd
  have hc : (1 : ℝ) - D ≠ 0 := sub_ne_zero.mpr hdR.symm
  have h := ((primeSum_toReal_add_log_isBigO L).sub
    ((primeSum_toReal_add_log_isBigO K).const_mul_left (D : ℝ))).sub hD
  have hcO : (fun s : ℝ => ((1 : ℝ) - D) * Real.log (s - 1))
      =O[𝓝[>] 1] (fun _ => (1 : ℝ)) :=
    h.congr' (Eventually.of_forall fun s => by dsimp; ring) EventuallyEq.rfl
  have hlog : (fun s : ℝ => Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) :=
    (hcO.const_mul_left ((1 : ℝ) - D)⁻¹).congr'
      (Eventually.of_forall fun s => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
      EventuallyEq.rfl
  exact log_sub_one_not_bigO hlog

private theorem restricted_tsum_fibres {A B : Type*} [DecidableEq A] (p : B → A)
    (S : Finset A) (D : ℕ) (u : A → ℝ≥0∞) (v : B → ℝ≥0∞)
    (e : ∀ a ∉ S, {b : B // p b = a} ≃ Fin D)
    (hv : ∀ b, p b ∉ S → v b = u (p b)) :
    (∑' b, if p b ∈ S then 0 else v b) = (D : ℝ≥0∞) * ∑' a, if a ∈ S then 0 else u a := by
  let w : B → ℝ≥0∞ := fun b => if p b ∈ S then 0 else v b
  change (∑' b, w b) = _
  rw [← (Equiv.sigmaFiberEquiv p).tsum_eq w, tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  change (∑' b : {b : B // p b = a}, w b.1) = _
  by_cases ha : a ∈ S
  · have hz (b : {b : B // p b = a}) : w b.1 = 0 := by simp [w, b.2, ha]
    simp [hz, ha]
  · have hh (b : {b : B // p b = a}) : w b.1 = u a := by
      have hb : p b.1 ∉ S := by rw [b.2]; exact ha
      rw [show w b.1 = v b.1 by simp [w, hb], hv b.1 hb, b.2]
    rw [tsum_congr hh, ENNReal.tsum_const, ENat.card_congr (e a ha)]
    simp [ha, ENat.card_eq_coe_natCard]

private theorem sum_add_tsum_cut {A : Type*} [DecidableEq A]
    (S : Finset A) (u : A → ℝ≥0∞) :
    (∑ a ∈ S, u a) + (∑' a, if a ∈ S then 0 else u a) = ∑' a, u a := by
  rw [← sum_add_tsum_compl S u]
  congr 1
  rw [tsum_subtype]
  exact tsum_congr fun a => by by_cases ha : a ∈ S <;> simp [ha]

private theorem primeSum_bigO_of_matching_fibres (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L]
    (p : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K))
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset (HeightOneSpectrum (𝓞 L)))
    (D : ℕ) (hT : ∀ b, b ∈ T ↔ p b ∈ S)
    (e : ∀ a ∉ S, {b // p b = a} ≃ Fin D)
    (hN : ∀ b, p b ∉ S → b.asIdeal.absNorm = (p b).asIdeal.absNorm) :
    (fun s : ℝ => (primeSum L s).toReal - (D : ℝ) * (primeSum K s).toReal)
      =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
  classical
  refine IsBigO.of_bound ((T.card : ℝ) + (D : ℝ) * S.card) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  let u : HeightOneSpectrum (𝓞 K) → ℝ≥0∞ := fun a => normRpow K s a.asIdeal
  let v : HeightOneSpectrum (𝓞 L) → ℝ≥0∞ := fun b => normRpow L s b.asIdeal
  let bK : ℝ≥0∞ := ∑ a ∈ S, u a
  let bL : ℝ≥0∞ := ∑ b ∈ T, v b
  let gK : ℝ≥0∞ := ∑' a, if a ∈ S then 0 else u a
  let gL : ℝ≥0∞ := ∑' b, if b ∈ T then 0 else v b
  have hK : primeSum K s = bK + gK := (sum_add_tsum_cut S u).symm
  have hL : primeSum L s = bL + gL := (sum_add_tsum_cut T v).symm
  have hG : gL = (D : ℝ≥0∞) * gK := by
    change (∑' b, if b ∈ T then 0 else v b) = _
    simp_rw [hT]
    exact restricted_tsum_fibres p S D u v e (fun b hb => by
      dsimp only [u, v, normRpow]; rw [hN b hb])
  have hbK : bK ≤ (S.card : ℝ≥0∞) := by
    calc bK ≤ ∑ _a ∈ S, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun a _ => normRpow_le_one a.ne_bot (by linarith : 0 ≤ s)
      _ = _ := by simp
  have hbL : bL ≤ (T.card : ℝ≥0∞) := by
    calc bL ≤ ∑ _b ∈ T, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun b _ => normRpow_le_one b.ne_bot (by linarith : 0 ≤ s)
      _ = _ := by simp
  have hgK : gK ≠ ∞ := ne_top_of_le_ne_top (primeSum_ne_top (idealSum_ne_top K hs)) (by
    exact tsum_le_tsum fun a => by split <;> simp [u])
  have hgL : gL ≠ ∞ := ne_top_of_le_ne_top (primeSum_ne_top (idealSum_ne_top L hs)) (by
    exact tsum_le_tsum fun b => by split <;> simp [v])
  have hKr := congrArg ENNReal.toReal hK
  have hLr := congrArg ENNReal.toReal hL
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hbK) hgK] at hKr
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hbL) hgL,
    hG, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hLr
  have hdiff : (primeSum L s).toReal - (D : ℝ) * (primeSum K s).toReal =
      bL.toReal - (D : ℝ) * bK.toReal := by rw [hLr, hKr]; ring
  change ‖(primeSum L s).toReal - (D : ℝ) * (primeSum K s).toReal‖ ≤ _ * ‖(1 : ℝ)‖
  rw [hdiff, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  have hk : bK.toReal ≤ (S.card : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hbK
  have hl : bL.toReal ≤ (T.card : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hbL
  have hdk := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) D)
  have hd0 : (0 : ℝ) ≤ (D : ℝ) * bK.toReal := by positivity
  have hs0 : (0 : ℝ) ≤ (D : ℝ) * S.card := by positivity
  have ht0 : (0 : ℝ) ≤ T.card := by positivity
  have hL0 : (0 : ℝ) ≤ bL.toReal := ENNReal.toReal_nonneg
  constructor <;> linarith

private noncomputable def prime_under_equiv (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (a : HeightOneSpectrum (𝓞 K)) :
    {b : HeightOneSpectrum (𝓞 L) // b.under (𝓞 K) = a} ≃ a.asIdeal.primesOver (𝓞 L) := by
  letI : a.asIdeal.IsMaximal := a.isMaximal
  refine (Equiv.subtypeEquivRight (fun b => ?_)).trans
    (HeightOneSpectrum.equivPrimesOver (𝓞 L) a.ne_bot)
  rw [← Ideal.liesOver_iff_dvd_map b.isPrime.ne_top]
  exact ⟨fun h => ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩,
    fun h => HeightOneSpectrum.ext h.over.symm⟩

theorem finrank_eq_one_of_cofinite_split (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hC : ∀ a ∉ S, (a.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L)
    (hR : ∀ b : HeightOneSpectrum (𝓞 L), b.under (𝓞 K) ∉ S → b.asIdeal.inertiaDeg (𝓞 K) = 1) :
    Module.finrank K L = 1 := by
  classical
  let p : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K) := HeightOneSpectrum.under (𝓞 K)
  let e₀ (a : HeightOneSpectrum (𝓞 K)) : {b // p b = a} ≃ a.asIdeal.primesOver (𝓞 L) :=
    prime_under_equiv K L a
  have hf (a : HeightOneSpectrum (𝓞 K)) : {b | p b = a}.Finite := by
    letI : a.asIdeal.IsMaximal := a.isMaximal
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (e₀ a).symm)
  let T := S.biUnion fun a => (hf a).toFinset
  have hT (b : HeightOneSpectrum (𝓞 L)) : b ∈ T ↔ p b ∈ S := by
    change b ∈ S.biUnion (fun a => (hf a).toFinset) ↔ _
    rw [Finset.mem_biUnion]
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun ⟨a, ha, hb⟩ => hb.symm ▸ ha, fun hb => ⟨p b, hb, rfl⟩⟩
  let e (a : HeightOneSpectrum (𝓞 K)) (ha : a ∉ S) : {b // p b = a} ≃ Fin (Module.finrank K L) := by
    letI : Finite {b // p b = a} := Set.finite_coe_iff.mpr (hf a)
    letI : Fintype {b // p b = a} := Fintype.ofFinite _
    refine Fintype.equivFinOfCardEq ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (e₀ a), Nat.card_coe_set_eq]
    exact hC a ha
  have hN (b : HeightOneSpectrum (𝓞 L)) (hb : p b ∉ S) :
      b.asIdeal.absNorm = (p b).asIdeal.absNorm := by
    letI : b.asIdeal.IsPrime := b.isPrime
    letI : b.asIdeal.LiesOver (p b).asIdeal := ⟨rfl⟩
    have hn := Ideal.absNorm_pow_inertiaDeg (p := (p b).asIdeal) (q := b.asIdeal)
    rw [hR b hb, pow_one] at hn
    exact hn.symm
  exact degree_eq_one_of_primeSum_comparison K L (Module.finrank K L)
    (primeSum_bigO_of_matching_fibres K L p S T (Module.finrank K L) hT e hN)

end DotTwoFrobeniusDensity

end Src_DotTwoCofiniteSplitDraft

section Src_DotTwoMultiplicationMapFinitePortDraft

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_isFinite_of_isFinite_endKerStr

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace P2mIsogFin

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}


def IsHom (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
    (NeronModelInfra.schemeHomOverComp (L.mul t x y) β) = L.mul t ((NeronModelInfra.schemeHomOverComp x β)) ((NeronModelInfra.schemeHomOverComp y β))

section Points

variable (L : RelativeGroupLaw K f)

theorem pull_comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) (β : SchemeHomOver f f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ ((NeronModelInfra.schemeHomOverComp x β)) =
      (NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ x) β) :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem one_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of K)))).1 := by
  have h := L.one_natural (𝟙 (Spec (CommRingCat.of K))) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm

theorem pull_one {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.one t) = L.one t' :=
  L.one_natural t t' ψ hψ

theorem pull_inv {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let := L.pointGroup t'
  have h1 : L.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = L.one t' := by
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, pull_one]
  change (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x)) *
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = 1 at h1
  exact eq_inv_of_mul_eq_one_left h1

variable {L}
variable {β : SchemeHomOver f f} (hβ : IsHom L β)
include hβ

theorem hom_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) :
    (NeronModelInfra.schemeHomOverComp (L.one t) β) = L.one t := by
  let := L.pointGroup t
  have h : (NeronModelInfra.schemeHomOverComp (L.one t) β) = L.mul t ((NeronModelInfra.schemeHomOverComp (L.one t) β)) ((NeronModelInfra.schemeHomOverComp (L.one t) β)) := by
    conv_lhs => rw [← L.one_mul t (L.one t)]
    exact hβ t _ _
  change (NeronModelInfra.schemeHomOverComp (L.one t) β) = ((NeronModelInfra.schemeHomOverComp (L.one t) β)) * ((NeronModelInfra.schemeHomOverComp (L.one t) β)) at h
  exact (mul_eq_left.mp h.symm)

theorem hom_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f) :
    (NeronModelInfra.schemeHomOverComp (L.inv t x) β) = L.inv t ((NeronModelInfra.schemeHomOverComp x β)) := by
  let := L.pointGroup t
  have h1 : L.mul t ((NeronModelInfra.schemeHomOverComp (L.inv t x) β)) ((NeronModelInfra.schemeHomOverComp x β)) = L.one t := by
    rw [← hβ, L.inv_mul_cancel, hom_one hβ]
  change ((NeronModelInfra.schemeHomOverComp (L.inv t x) β)) * ((NeronModelInfra.schemeHomOverComp x β)) = 1 at h1
  exact eq_inv_of_mul_eq_one_left h1

end Points

section Translate

variable (L : RelativeGroupLaw K f) {β : SchemeHomOver f f} (hβ : IsHom L β)
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (ξ : SchemeHomOver t f)

abbrev P₀ : Scheme.{u} := pullback (L.endKerStr β) t

abbrev P₁ : Scheme.{u} := pullback β.1 (ξ.1 ≫ β.1)

abbrev t₀ : P₀ L t (β := β) ⟶ Spec (CommRingCat.of K) := pullback.snd (L.endKerStr β) t ≫ t

abbrev t₁ : P₁ t ξ (β := β) ⟶ Spec (CommRingCat.of K) := pullback.snd β.1 (ξ.1 ≫ β.1) ≫ t

def k₀ : SchemeHomOver (t₀ L t (β := β)) f :=
  ⟨pullback.fst (L.endKerStr β) t ≫ L.endKerι β, by
    rw [Category.assoc, RelativeGroupLaw.endKerι_comp_base, pullback.condition]⟩

def x₀ : SchemeHomOver (t₀ L t (β := β)) f :=
  ⟨pullback.snd (L.endKerStr β) t ≫ ξ.1, by rw [Category.assoc, ξ.2]⟩

def q₁ : SchemeHomOver (t₁ t ξ (β := β)) f :=
  ⟨pullback.fst β.1 (ξ.1 ≫ β.1), by
    have h : pullback.fst β.1 (ξ.1 ≫ β.1) ≫ f = pullback.fst β.1 (ξ.1 ≫ β.1) ≫ (β.1 ≫ f) := by
      rw [β.2]
    rw [h, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, β.2, ξ.2]⟩

def x₁ : SchemeHomOver (t₁ t ξ (β := β)) f :=
  ⟨pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1, by rw [Category.assoc, ξ.2]⟩

theorem k₀_comp : (NeronModelInfra.schemeHomOverComp (k₀ L t (β := β)) β) = L.one (t₀ L t (β := β)) := by
  apply Subtype.ext
  change (pullback.fst (L.endKerStr β) t ≫ L.endKerι β) ≫ β.1 = (L.one _).1
  rw [one_coe L (t₀ L t)]
  change _ = (pullback.snd (L.endKerStr β) t ≫ t) ≫ _
  rw [Category.assoc, RelativeGroupLaw.endKerι_comp, ← Category.assoc, pullback.condition,
    Category.assoc]

theorem q₁_comp : (NeronModelInfra.schemeHomOverComp (q₁ t ξ (β := β)) β) = (NeronModelInfra.schemeHomOverComp (x₁ t ξ (β := β)) β) := by
  apply Subtype.ext
  change pullback.fst β.1 (ξ.1 ≫ β.1) ≫ β.1 = (pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1) ≫ β.1
  rw [pullback.condition, Category.assoc]
include hβ

def Φ : P₀ L t (β := β) ⟶ P₁ t ξ (β := β) :=
  pullback.lift (L.mul _ (k₀ L t) (x₀ L t ξ)).1 (pullback.snd (L.endKerStr β) t) (by
    have h : (NeronModelInfra.schemeHomOverComp (L.mul _ (k₀ L t (β := β)) (x₀ L t ξ)) β) = (NeronModelInfra.schemeHomOverComp (x₀ L t ξ) β) := by
      rw [hβ, k₀_comp, L.one_mul]
    have h' := congrArg Subtype.val h
    change (L.mul _ (k₀ L t (β := β)) (x₀ L t ξ)).1 ≫ β.1 =
      (pullback.snd (L.endKerStr β) t ≫ ξ.1) ≫ β.1 at h'
    rw [h', Category.assoc])
@[simp]
theorem Φ_fst : Φ L hβ t ξ ≫ pullback.fst β.1 (ξ.1 ≫ β.1) = (L.mul _ (k₀ L t) (x₀ L t ξ)).1 :=
  pullback.lift_fst _ _ _

@[simp]
theorem Φ_fst_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    Φ L hβ t ξ ≫ pullback.fst β.1 (ξ.1 ≫ β.1) ≫ hᵣ = (L.mul _ (k₀ L t) (x₀ L t ξ)).1 ≫ hᵣ := by
  rw [← Category.assoc, Φ_fst] <;> simp only [Category.assoc]

@[simp]
theorem Φ_snd : Φ L hβ t ξ ≫ pullback.snd β.1 (ξ.1 ≫ β.1) = pullback.snd (L.endKerStr β) t :=
  pullback.lift_snd _ _ _

@[simp]
theorem Φ_snd_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    Φ L hβ t ξ ≫ pullback.snd β.1 (ξ.1 ≫ β.1) ≫ hᵣ = pullback.snd (L.endKerStr β) t ≫ hᵣ := by
  rw [← Category.assoc, Φ_snd] <;> simp only [Category.assoc]

def c : P₁ t ξ (β := β) ⟶ L.endKer β :=
  pullback.lift (L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ))).1 (t₁ t ξ (β := β)) (by
    have h : (NeronModelInfra.schemeHomOverComp (L.mul _ (q₁ t ξ (β := β)) (L.inv _ (x₁ t ξ))) β) = L.one _ := by
      rw [hβ, hom_inv hβ, q₁_comp]
      let := L.pointGroup (t₁ t ξ (β := β))
      change ((NeronModelInfra.schemeHomOverComp (x₁ t ξ (β := β)) β)) * ((NeronModelInfra.schemeHomOverComp (x₁ t ξ (β := β)) β))⁻¹ = 1
      exact mul_inv_cancel _
    have h' := congrArg Subtype.val h
    change (L.mul _ (q₁ t ξ (β := β)) (L.inv _ (x₁ t ξ))).1 ≫ β.1 = (L.one _).1 at h'
    rw [h', one_coe L])
@[simp]
theorem c_fst : c L hβ t ξ ≫ L.endKerι β = (L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ))).1 :=
  pullback.lift_fst _ _ _

@[simp]
theorem c_fst_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    c L hβ t ξ ≫ L.endKerι β ≫ hᵣ = (L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ))).1 ≫ hᵣ := by
  rw [← Category.assoc, c_fst] <;> simp only [Category.assoc]

@[simp]
theorem c_snd : c L hβ t ξ ≫ L.endKerStr β = t₁ t ξ (β := β) :=
  pullback.lift_snd _ _ _

@[simp]
theorem c_snd_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    c L hβ t ξ ≫ L.endKerStr β ≫ hᵣ = t₁ t ξ (β := β) ≫ hᵣ := by
  rw [← Category.assoc, c_snd] <;> simp only [Category.assoc]

def Ψ : P₁ t ξ (β := β) ⟶ P₀ L t (β := β) :=
  pullback.lift (c L hβ t ξ) (pullback.snd β.1 (ξ.1 ≫ β.1)) (by rw [c_snd])
@[simp]
theorem Ψ_fst : Ψ L hβ t ξ ≫ pullback.fst (L.endKerStr β) t = c L hβ t ξ :=
  pullback.lift_fst _ _ _

@[simp]
theorem Ψ_fst_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    Ψ L hβ t ξ ≫ pullback.fst (L.endKerStr β) t ≫ hᵣ = c L hβ t ξ ≫ hᵣ := by
  rw [← Category.assoc, Ψ_fst] <;> simp only [Category.assoc]

@[simp]
theorem Ψ_snd : Ψ L hβ t ξ ≫ pullback.snd (L.endKerStr β) t = pullback.snd β.1 (ξ.1 ≫ β.1) :=
  pullback.lift_snd _ _ _

@[simp]
theorem Ψ_snd_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    Ψ L hβ t ξ ≫ pullback.snd (L.endKerStr β) t ≫ hᵣ = pullback.snd β.1 (ξ.1 ≫ β.1) ≫ hᵣ := by
  rw [← Category.assoc, Ψ_snd] <;> simp only [Category.assoc]

theorem Ψ_t₀ : Ψ L hβ t ξ ≫ t₀ L t (β := β) = t₁ t ξ (β := β) := by
  rw [← Category.assoc, Ψ_snd]

theorem Ψ_pull_k₀ :
    GoodReductionJacobian.schemeHomOverComp (Ψ L hβ t ξ) (Ψ_t₀ L hβ t ξ) (k₀ L t) =
      L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ)) := by
  apply Subtype.ext
  change Ψ L hβ t ξ ≫ (pullback.fst (L.endKerStr β) t ≫ L.endKerι β) = _
  rw [← Category.assoc, Ψ_fst, c_fst]

theorem Ψ_pull_x₀ :
    GoodReductionJacobian.schemeHomOverComp (Ψ L hβ t ξ) (Ψ_t₀ L hβ t ξ) (x₀ L t ξ) = x₁ t ξ := by
  apply Subtype.ext
  change Ψ L hβ t ξ ≫ (pullback.snd (L.endKerStr β) t ≫ ξ.1) = pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1
  rw [← Category.assoc, Ψ_snd]

theorem Ψ_Φ : Ψ L hβ t ξ ≫ Φ L hβ t ξ = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Φ_fst, Category.id_comp]
    have h := L.mul_natural _ _ (Ψ L hβ t ξ) (Ψ_t₀ L hβ t ξ) (k₀ L t) (x₀ L t ξ)
    have h' := congrArg Subtype.val h
    change Ψ L hβ t ξ ≫ (L.mul _ (k₀ L t) (x₀ L t ξ)).1 = _ at h'
    rw [h', Ψ_pull_k₀, Ψ_pull_x₀]
    let := L.pointGroup (t₁ t ξ (β := β))
    change ((q₁ t ξ (β := β)) * (x₁ t ξ (β := β))⁻¹ * (x₁ t ξ (β := β))).1 = _
    rw [inv_mul_cancel_right]
    rfl
  · rw [Category.assoc, Φ_snd, Ψ_snd, Category.id_comp]

theorem Φ_surjective : Function.Surjective (Φ L hβ t ξ) := by
  intro z
  refine ⟨Ψ L hβ t ξ z, ?_⟩
  rw [← Scheme.Hom.comp_apply, Ψ_Φ]
  rfl

theorem preimage_subset_range :
    β.1 ⁻¹' Set.range (ξ.1 ≫ β.1) =
      Set.range (Φ L hβ t ξ ≫ pullback.fst β.1 (ξ.1 ≫ β.1)) := by
  rw [← Scheme.Pullback.range_fst β.1 (ξ.1 ≫ β.1)]
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := Φ_surjective L hβ t ξ z
    exact ⟨w, by rw [Scheme.Hom.comp_apply]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨Φ L hβ t ξ w, by rw [Scheme.Hom.comp_apply]⟩
omit hβ in
theorem finite_P₀ [IsFinite (L.endKerStr β)] [Finite T] : Finite (P₀ L t (β := β)) := by
  have h : (Set.univ : Set (P₀ L t (β := β))).Finite := by
    have h1 : (Set.univ : Set (P₀ L t (β := β))) =
        (pullback.snd (L.endKerStr β) t) ⁻¹' Set.univ := by rw [Set.preimage_univ]
    rw [h1]
    exact Set.finite_univ.preimage' fun b _ =>
      (pullback.snd (L.endKerStr β) t).finite_preimage_singleton b
  exact Set.finite_univ_iff.mp h

theorem finite_preimage [IsFinite (L.endKerStr β)] [Finite T] :
    (β.1 ⁻¹' Set.range (ξ.1 ≫ β.1)).Finite := by
  have := finite_P₀ L t (β := β)
  rw [preimage_subset_range L hβ t ξ]
  exact Set.finite_range _

end Translate

variable (L : RelativeGroupLaw K f) {β : SchemeHomOver f f} (hβ : IsHom L β)
include hβ

private theorem finite_preimage_singleton [IsFinite (L.endKerStr β)] (y : A) :
    (β.1 ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ Set.range β.1
  · obtain ⟨x, rfl⟩ := hy
    let ξ : SchemeHomOver (A.fromSpecResidueField x ≫ f) f := ⟨A.fromSpecResidueField x, rfl⟩
    have h := finite_preimage L hβ (A.fromSpecResidueField x ≫ f) ξ
    have hr : Set.range (ξ.1 ≫ β.1) = {β.1 x} := by
      change Set.range (A.fromSpecResidueField x ≫ β.1) = _
      ext a
      constructor
      · rintro ⟨s, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        rfl
      · rintro rfl
        let s : Spec (A.residueField x) := IsLocalRing.closedPoint (A.residueField x)
        refine ⟨s, ?_⟩
        exact (Scheme.Hom.comp_apply (A.fromSpecResidueField x) β.1 s).trans
          (congrArg (fun z : A => β.1 z) (Scheme.fromSpecResidueField_apply x s))
    rwa [hr] at h
  · have h : β.1 ⁻¹' {y} = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hy ⟨a, rfl⟩
    rw [h]
    exact Set.finite_empty

theorem locallyQuasiFinite [LocallyOfFiniteType f] [IsFinite (L.endKerStr β)] :
    LocallyQuasiFinite β.1 := by
  have : LocallyOfFiniteType β.1 := by
    have : LocallyOfFiniteType (β.1 ≫ f) := by rw [β.2]; infer_instance
    exact locallyOfFiniteType_of_comp β.1 f
  exact LocallyQuasiFinite.of_finite_preimage_singleton β.1 (finite_preimage_singleton L hβ)

theorem isFinite [IsProper f] [IsFinite (L.endKerStr β)] : IsFinite β.1 := by
  have : IsProper β.1 := by
    have : IsProper (β.1 ≫ f) := by rw [β.2]; infer_instance
    exact IsProper.of_comp β.1 f
  have := locallyQuasiFinite L hβ
  exact IsFinite.of_isProper_of_locallyQuasiFinite β.1

end P2mIsogFin

end
end RelativeGroupLaw_isFinite_of_isFinite_endKerStr
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
end ProofImplementation

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian in
theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (L : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    [IsFinite (L.endKerStr β)] :
    IsFinite β.1 :=
  AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_isFinite_of_isFinite_endKerStr.P2mIsogFin.isFinite L (fun t x y => hβ t x y)

end Src_DotTwoMultiplicationMapFinitePortDraft

section Src_DotTwoNeronPort065

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense

universe u

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

open GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian
namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DESC


section Setup

variable {R : Type u} [CommRing R]
  {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
  (t : T ⟶ Spec (CommRingCat.of R))
  (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f)
  (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)

def Zop : (pullback t t).Opens := W ⊓ (pullback.snd t t) ⁻¹ᵁ V

theorem Zop_le_W : Zop t V W ≤ W := inf_le_left

theorem Zop_le_snd : Zop t V W ≤ (pullback.snd t t) ⁻¹ᵁ V := inf_le_right

def pZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ T := (Zop t V W).ι ≫ pullback.fst t t

theorem pZ_def : pZ t V W = (Zop t V W).ι ≫ pullback.fst t t := rfl

def aZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ (W : Scheme.{u}) :=
  (pullback t t).homOfLE (Zop_le_W t V W)

theorem aZ_ι : aZ t V W ≫ W.ι = (Zop t V W).ι := Scheme.homOfLE_ι _ _

def cZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  (pullback.snd t t).resLE V (Zop t V W) (Zop_le_snd t V W)

theorem cZ_ι : cZ t V W ≫ V.ι = (Zop t V W).ι ≫ pullback.snd t t := Scheme.Hom.resLE_comp_ι _ _

theorem aZ_fst : aZ t V W ≫ W.ι ≫ pullback.fst t t = pZ t V W := by
  rw [← Category.assoc, aZ_ι, pZ]

theorem aZ_snd : aZ t V W ≫ W.ι ≫ pullback.snd t t = cZ t V W ≫ V.ι := by
  rw [← Category.assoc, aZ_ι, cZ_ι]

abbrev tZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of R) :=
  aZ t V W ≫ W.ι ≫ pullback.fst t t ≫ t

theorem tZ_eq : tZ t V W = pZ t V W ≫ t := by
  rw [tZ, ← aZ_fst, Category.assoc, Category.assoc]

def dZ : SchemeHomOver (tZ t V W) f := ⟨aZ t V W ≫ d.1, by rw [Category.assoc, d.2]⟩

def vZ : SchemeHomOver (tZ t V W) f :=
  ⟨cZ t V W ≫ v.1, by
    rw [Category.assoc, v.2, ← Category.assoc, ← aZ_snd, Category.assoc, Category.assoc, ←
      pullback.condition]⟩

def rZ : SchemeHomOver (tZ t V W) f := G.mul (tZ t V W) (dZ t V W d) (vZ t V v W)

theorem rZ_base : (rZ G t V v W d).1 ≫ f = pZ t V W ≫ t := by
  rw [(rZ G t V v W d).2, tZ_eq]

theorem comp_rZ_eq_of_fst
    (hd : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1,
            by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)
    {S : Scheme.{u}} (s : S ⟶ ↑(Zop t V W)) (b : S ⟶ ↑V) (hb : s ≫ pZ t V W = b ≫ V.ι) :
    s ≫ (rZ G t V v W d).1 = b ≫ v.1 := by
  have hψ : s ≫ tZ t V W = (s ≫ aZ t V W) ≫ W.ι ≫ pullback.fst t t ≫ t := (Category.assoc _ _
    _).symm
  have hnat := G.mul_natural (tZ t V W) ((s ≫ aZ t V W) ≫ W.ι ≫ pullback.fst t t ≫ t) s hψ
    (dZ t V W d) (vZ t V v W)
  have hb' : (s ≫ aZ t V W) ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι := by
    rw [Category.assoc, aZ_fst, hb]
  have hc' : (s ≫ aZ t V W) ≫ W.ι ≫ pullback.snd t t = (s ≫ cZ t V W) ≫ V.ι := by
    rw [Category.assoc, aZ_snd, Category.assoc]
  have key := hd S (s ≫ aZ t V W) b (s ≫ cZ t V W) hb' hc'
  have e1 : schemeHomOverComp s hψ (dZ t V W d) =
      ⟨(s ≫ aZ t V W) ≫ d.1, by rw [Category.assoc, d.2]⟩ := by
    apply Subtype.ext
    change s ≫ (aZ t V W ≫ d.1) = (s ≫ aZ t V W) ≫ d.1
    rw [Category.assoc]
  have e2 : schemeHomOverComp s hψ (vZ t V v W) =
      ⟨(s ≫ cZ t V W) ≫ v.1, by
        have h__af := (congrArg (fun k => s ≫ k) (vZ t V v W).2)
        simp only [Category.assoc] at h__af ⊢
        exact h__af⟩ := by
    apply Subtype.ext
    change s ≫ (cZ t V W ≫ v.1) = (s ≫ cZ t V W) ≫ v.1
    rw [Category.assoc]
  have h1 : s ≫ (rZ G t V v W d).1 = (schemeHomOverComp s hψ (rZ G t V v W d)).1 :=
    (schemeHomOverComp_coe s hψ _).symm
  rw [h1, rZ, hnat, e1, e2, key]

end Setup

section FieldBase

open Topology

theorem exists_mem_specializes_of_dense (k : Type u) [Field k] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t] (V : T.Opens) (hV : Dense (V : Set T)) (x : T) :
    ∃ ξ : T, ξ ∈ V ∧ ξ ⤳ x := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have hZ : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hZc : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨hZo, -⟩ := AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (X := T)
    (fun p => (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field t p).1) x
  let ξ := hZ.genericPoint
  have hξ : IsGenericPoint ξ (irreducibleComponent x) := hZ.isGenericPoint_genericPoint hZc
  obtain ⟨y, hyZ, hyV⟩ := hV.inter_open_nonempty _ hZo ⟨x, mem_irreducibleComponent⟩
  refine ⟨ξ, ?_, hξ.specializes mem_irreducibleComponent⟩
  exact (hξ.specializes hyZ).mem_open V.2 hyV

end FieldBase

section Main

variable (k : Type u) [Field k]
  {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
  (t : T ⟶ Spec (CommRingCat.of k))
  (V : T.Opens)
  (W : (pullback t t).Opens)

scoped instance pZ_smooth [Smooth t] : Smooth (pZ t V W) := by
  rw [pZ_def]; infer_instance

theorem pZ_surjective [Smooth t]
    (hV : Dense (V : Set T))
    (hW : ∀ x : T, (pullback.diagonal t).base x ∈ W) :
    Function.Surjective (pZ t V W).base := by
  intro x
  obtain ⟨ξ, hξV, hξt, hξx⟩ : ∃ ξ : T, ξ ∈ V ∧ t.base ξ = t.base x ∧ ξ ⤳ x := by
    obtain ⟨ξ, hξV, hξx⟩ := exists_mem_specializes_of_dense k t V hV x
    exact ⟨ξ, hξV, Subsingleton.elim _ _, hξx⟩
  set s₀ := t.base x with hs₀
  let ιs := t.fiberι s₀
  let πs := t.fiberToSpecResidueField s₀
  let jx : Spec (T.residueField x) ⟶ Spec ((Spec (CommRingCat.of k)).residueField s₀) :=
    Spec.map (t.residueFieldMap x)
  have : Flat jx := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (t.residueFieldMap x).hom.Flat
    unfold RingHom.Flat
    let := (t.residueFieldMap x).hom.toAlgebra
    infer_instance
  have hnat : T.fromSpecResidueField x ≫ t = jx ≫ (Spec (CommRingCat.of k)).fromSpecResidueField s₀
    :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t x).symm
  let l : Spec (T.residueField x) ⟶ t.fiber s₀ := pullback.lift (T.fromSpecResidueField x) jx hnat
  have hl : l ≫ ιs = T.fromSpecResidueField x := pullback.lift_fst _ _ _
  have hl' : l ≫ πs = jx := pullback.lift_snd _ _ _
  let F := pullback πs jx
  let pr : F ⟶ t.fiber s₀ := pullback.fst πs jx
  have hm : (pullback.snd πs jx ≫ T.fromSpecResidueField x) ≫ t = (pr ≫ ιs) ≫ t := by
    rw [Category.assoc, hnat, ← pullback.condition_assoc, Category.assoc]
    exact (congrArg (fun k => pr ≫ k) (pullback.condition (f := t)
      (g := (Spec (CommRingCat.of k)).fromSpecResidueField s₀))).symm
  let m : F ⟶ pullback t t := pullback.lift (pullback.snd πs jx ≫ T.fromSpecResidueField x) (pr ≫
    ιs) hm
  have hm1 : m ≫ pullback.fst t t = pullback.snd πs jx ≫ T.fromSpecResidueField x :=
    pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd t t = pr ≫ ιs := pullback.lift_snd _ _ _
  let σ : Spec (T.residueField x) ⟶ F := pullback.lift l (𝟙 _) (by rw [hl', Category.id_comp])
  have hσm : σ ≫ m = T.fromSpecResidueField x ≫ pullback.diagonal t := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm1, ← Category.assoc, pullback.lift_snd, Category.id_comp,
        Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, hm2, ← Category.assoc, pullback.lift_fst, hl, Category.assoc,
        pullback.diagonal_snd, Category.comp_id]
  have hσpr : σ ≫ pr ≫ ιs = T.fromSpecResidueField x := by
    rw [← Category.assoc, pullback.lift_fst, hl]
  let pt : Spec (T.residueField x) := IsLocalRing.closedPoint (T.residueField x)
  have hpt : (T.fromSpecResidueField x).base pt = x := Scheme.fromSpecResidueField_apply x pt
  let φ₀ : F := σ.base pt
  have hφ₀W : m.base φ₀ ∈ W := by
    have : m.base φ₀ = (pullback.diagonal t).base x := by
      rw [← hpt, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσm]
    rw [this]; exact hW x
  have hy₀ : ιs.base (pr.base φ₀) = x := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσpr, hpt]
  obtain ⟨yξ, hyξ⟩ : ξ ∈ Set.range ιs.base := by
    rw [Scheme.Hom.range_fiberι]; exact hξt
  have hspec : yξ ⤳ pr.base φ₀ := by
    rw [← (IsPreimmersion.isEmbedding ιs).isInducing.specializes_iff, hyξ, hy₀]
    exact hξx
  obtain ⟨φ₁, hφ₁, hprφ₁⟩ := Flat.generalizingMap pr hspec
  have hwW : m.base φ₁ ∈ W := (hφ₁.map (Scheme.Hom.continuous m)).mem_open W.2 hφ₀W
  have hwsnd : (pullback.snd t t).base (m.base φ₁) = ξ := by
    rw [← Scheme.Hom.comp_apply, hm2, Scheme.Hom.comp_apply, hprφ₁, hyξ]
  have hwfst : (pullback.fst t t).base (m.base φ₁) = x := by
    rw [← Scheme.Hom.comp_apply, hm1, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have hwZ : m.base φ₁ ∈ Zop t V W := by
    rw [Zop, TopologicalSpace.Opens.mem_inf]
    exact ⟨hwW, by rw [Scheme.Hom.mem_preimage, hwsnd]; exact hξV⟩
  refine ⟨⟨m.base φ₁, hwZ⟩, ?_⟩
  erw [pZ_def, Scheme.Hom.comp_apply]
  exact hwfst

theorem isReduced_kernelPair [Smooth t] :
    IsReduced (pullback (pZ t V W) (pZ t V W)) := by
  have : Smooth (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W ≫ t) := inferInstance
  exact AlgebraicGeometry.isReduced_of_smooth_of_field
    (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W ≫ t)

theorem dense_kernelPair_fstV [Smooth t]
    (hV : Dense (V : Set T)) :
    Dense (((pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W) ⁻¹ᵁ V : (pullback (pZ t V W) (pZ t V
      W)).Opens) :
      Set ↥(pullback (pZ t V W) (pZ t V W))) := by
  have hopen : IsOpenMap (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W).base :=
    Scheme.Hom.isOpenMap (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W)
  exact hV.preimage hopen

end Main

theorem main
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by
  set p := pZ t V W with hp
  set r := rZ G t V v W d with hr
  have hsurj : Function.Surjective p.base := pZ_surjective k t V W hV hd.1
  have : Surjective p := ⟨hsurj⟩
  let K := pullback p p
  have hcompat : pullback.fst p p ≫ r.1 = pullback.snd p p ≫ r.1 := by
    have : IsReduced K := isReduced_kernelPair k t V W
    let KV : K.Opens := (pullback.fst p p ≫ p) ⁻¹ᵁ V
    have : IsDominant KV.ι := by
      rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
      exact dense_kernelPair_fstV k t V W hV
    have hfg : (pullback.fst p p ≫ r.1) ≫ f = (pullback.snd p p ≫ r.1) ≫ f := by
      rw [Category.assoc, Category.assoc, hr, rZ_base, ← hp, pullback.condition_assoc]
    refine ext_of_isDominant_of_isSeparated f hfg KV.ι ?_
    let b : (KV : Scheme.{u}) ⟶ (V : Scheme.{u}) := (pullback.fst p p ≫ p).resLE V KV le_rfl
    have hb : b ≫ V.ι = KV.ι ≫ pullback.fst p p ≫ p := Scheme.Hom.resLE_comp_ι _ _
    have h1 : (KV.ι ≫ pullback.fst p p) ≫ r.1 = b ≫ v.1 :=
      comp_rZ_eq_of_fst G t V v W d hd.2 _ b (by rw [hb, Category.assoc])
    have h2 : (KV.ι ≫ pullback.snd p p) ≫ r.1 = b ≫ v.1 :=
      comp_rZ_eq_of_fst G t V v W d hd.2 _ b (by rw [hb, Category.assoc, ← pullback.condition])
    rw [← Category.assoc, ← Category.assoc, h1, h2]
  have hmem : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology.{u} T := by
    have h := (Scheme.Hom.cover.{u, 0} (P := @Flat ⊓ @LocallyOfFinitePresentation) p
      ⟨inferInstance, inferInstance⟩).mem_grothendieckTopology
    dsimp only [Scheme.Hom.cover, Precoverage.ZeroHypercover.singleton,
      PreZeroHypercover.singleton] at h
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit] at h
    exact h
  have hSA : Presieve.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj A) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hSB : Presieve.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj (Spec (CommRingCat.of k))) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hsheafA : Presieve.IsSheafFor (yoneda.obj A) (Presieve.singleton p) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hSA _ hmem
  have hsheafB : Presieve.IsSheafFor (yoneda.obj (Spec (CommRingCat.of k))) (Presieve.singleton p)
    := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hSB _ hmem
  rw [Presieve.isSheafFor_singleton] at hsheafA hsheafB
  have hcompat' : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ ↑(Zop t V W)), p₁ ≫ p = p₂ ≫ p →
      (yoneda.obj A).map p₁.op r.1 = (yoneda.obj A).map p₂.op r.1 := by
    intro Z p₁ p₂ h12
    change p₁ ≫ r.1 = p₂ ≫ r.1
    rw [← pullback.lift_fst p₁ p₂ h12, Category.assoc, hcompat, ← Category.assoc, pullback.lift_snd]
  obtain ⟨φ₁, hφ₁, huniq⟩ := hsheafA r.1 hcompat'
  change p ≫ φ₁ = r.1 at hφ₁
  have hover : φ₁ ≫ f = t := by
    have hcB : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ ↑(Zop t V W)), p₁ ≫ p = p₂ ≫ p →
        (yoneda.obj (Spec (CommRingCat.of k))).map p₁.op (p ≫ t) =
          (yoneda.obj (Spec (CommRingCat.of k))).map p₂.op (p ≫ t) := by
      intro Z p₁ p₂ h12
      change p₁ ≫ p ≫ t = p₂ ≫ p ≫ t
      rw [← Category.assoc, h12, Category.assoc]
    obtain ⟨ψ, hψ, hψuniq⟩ := hsheafB (p ≫ t) hcB
    have e1 : φ₁ ≫ f = ψ := hψuniq (φ₁ ≫ f) (by
      change p ≫ φ₁ ≫ f = p ≫ t
      rw [← Category.assoc, hφ₁, hr, rZ_base])
    have e2 : t = ψ := hψuniq t rfl
    rw [e1, ← e2]
  refine ⟨⟨φ₁, hover⟩, ?_⟩
  let e : (V : Scheme.{u}) ⟶ pullback t t := pullback.lift V.ι V.ι rfl
  have he : e = V.ι ≫ pullback.diagonal t := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have herange : Set.range e.base ⊆ Set.range (Zop t V W).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change e.base y ∈ Zop t V W
    rw [Zop, TopologicalSpace.Opens.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [he, Scheme.Hom.comp_apply]; exact hd.1 _
    · rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, pullback.lift_snd]; exact y.2
  let δ : (V : Scheme.{u}) ⟶ ↑(Zop t V W) := IsOpenImmersion.lift (Zop t V W).ι e herange
  have hδ : δ ≫ (Zop t V W).ι = e := IsOpenImmersion.lift_fac _ _ _
  have hδp : δ ≫ p = 𝟙 _ ≫ V.ι := by
    rw [hp, pZ_def, ← Category.assoc, hδ, pullback.lift_fst, Category.id_comp]
  have hrec := comp_rZ_eq_of_fst G t V v W d hd.2 δ (𝟙 _) hδp
  rw [Category.id_comp] at hrec
  have hδp' : δ ≫ p = V.ι := by rw [hδp, Category.id_comp]
  change V.ι ≫ φ₁ = v.1
  calc V.ι ≫ φ₁ = (δ ≫ p) ≫ φ₁ := by rw [hδp']
    _ = δ ≫ r.1 := by rw [Category.assoc, hφ₁]
    _ = v.1 := hrec

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC

end

end RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

open scoped AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense in
open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC in
theorem exists_extension_of_diagonal_difference_extension_of_dense
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 :=
  main k G t V hV v W d hd
end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation

end Src_DotTwoNeronPort065

section Src_DotTwoNeronPort078

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsLocalRing_IsCohenMacaulayOfDim_ringKrullDim_quotient_add_height

universe u

open IsLocalRing Pointwise

namespace CMDimFormula

theorem ringKrullDim_quotient_add_height_le {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ringKrullDim (R ⧸ p) + p.height ≤ ringKrullDim R := by
  let P : PrimeSpectrum R := ⟨p, ‹_›⟩
  have h1 : ringKrullDim (R ⧸ p) = Order.coheight P := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    have : PrimeSpectrum.zeroLocus (p : Set R) = Set.Ici P := by
      ext q
      simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, SetLike.coe_subset_coe]
      rfl
    rw [this]
  have h2 : p.height = Order.height P := PrimeSpectrum.height_eq_orderHeight P
  have : Nonempty (PrimeSpectrum R) := ⟨P⟩
  rw [h1, h2, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, ←
    WithBot.coe_add,
    WithBot.coe_le_coe, add_comm]
  exact le_iSup (fun a => Order.height a + Order.coheight a) P

theorem depth_eq_of_linearEquiv {R : Type u} [CommRing R] [IsLocalRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.depth R M = Module.depth R N := by
  simp only [Module.depth, e.isWeaklyRegular_congr]

theorem enat_eq_of_add_one_eq {a : ℕ∞} {d : ℕ} (h : a + 1 = (d + 1 : ℕ)) : a = d := by
  have h' : a + 1 = (d : ℕ∞) + 1 := by rw [h]; push_cast; rfl
  exact WithTop.add_right_cancel WithTop.one_ne_top h'

theorem withBot_eq_of_add_one_eq {a : WithBot ℕ∞} {d : ℕ} (h : a + 1 = ((d + 1 : ℕ) : WithBot ℕ∞))
  : a = d := by
  induction a with
  | bot =>
    exfalso
    rw [WithBot.bot_add] at h
    exact WithBot.bot_ne_coe h
  | coe a =>
    have : a + 1 = ((d + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
    rw [enat_eq_of_add_one_eq this]
    rfl

theorem le_ringKrullDim_quotient_add (n : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
      (_h : IsCohenMacaulayOfDim R d) (p : Ideal R) [p.IsPrime], p.height = n →
      (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) + n := by
  induction n with
  | zero =>
    intro R _ _ _ d h p _ hp
    have hmin : p ∈ minimalPrimes R := Ideal.height_eq_zero_iff.mp (by exact_mod_cast hp)
    have hass : p ∈ associatedPrimes R R := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      rwa [Module.annihilator_eq_bot.mpr inferInstance]
    have h1 := Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes R hass
    rw [h.2] at h1
    simpa using h1
  | succ n ih =>
    intro R _ _ _ d h p _ hp
    have hAss0 : ∀ q ∈ associatedPrimes R R, q.height = 0 := by
      intro q hq
      have : q.IsPrime := hq.1
      have h1 := Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes R hq
      have h2 := ringKrullDim_quotient_add_height_le q
      rw [h.2] at h1
      rw [h.1] at h2
      induction hrq : ringKrullDim (R ⧸ q) with
      | bot =>
          rw [hrq] at h1
          exact (WithBot.not_coe_le_bot (d : ℕ∞) h1).elim
      | coe m =>
        rw [hrq] at h1 h2
        have h1' : (d : ℕ∞) ≤ m := by exact_mod_cast h1
        have h2' : m + q.height ≤ d := by exact_mod_cast h2
        have hm : m ≠ ⊤ := by
          intro hm
          rw [hm, top_add] at h2'
          exact ENat.natCast_ne_top d (top_le_iff.mp h2')
        obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hm
        have hk : q.height ≠ ⊤ := by
          intro hh
          rw [hh, add_top] at h2'
          exact ENat.natCast_ne_top d (top_le_iff.mp h2')
        obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hk
        rw [← hj] at h2' ⊢
        norm_cast at h1' h2' ⊢
        omega
    have hp_not : ∀ q ∈ associatedPrimes R R, ¬ p ≤ q := by
      intro q hq hpq
      have := Ideal.height_mono hpq
      rw [hAss0 q hq, hp] at this
      have hnat : n + 1 ≤ 0 := by exact_mod_cast this
      omega
    have hfin := associatedPrimes.finite R R
    obtain ⟨x, hxp, hxreg⟩ : ∃ x ∈ p, IsSMulRegular R x := by
      by_contra hcon
      push Not at hcon
      have hsub : (p : Set R) ⊆ ⋃ q ∈ associatedPrimes R R, (q : Set R) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]
        intro r hr
        exact hcon r hr
      have hsub' : (p : Set R) ⊆ ⋃ q ∈ associatedPrimes R R, ((id q : Ideal R) : Set R) := hsub
      obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime_finite hfin (f := id) p p
        (fun q hq _ _ => (hq.1 : (id q).IsPrime))).mp hsub'
      exact hp_not q hq hpq
    have hxm : x ∈ maximalIdeal R := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) hxp
    set J : Ideal R := Ideal.span {x} with hJ
    have hJp : J ≤ p := by rw [hJ, Ideal.span_singleton_le_iff_mem]; exact hxp
    have hJtop : J ≠ ⊤ := fun hh => Ideal.IsPrime.ne_top ‹_› (top_le_iff.mp (hh ▸ hJp))
    have : Nontrivial (R ⧸ J) :=
      ⟨⟨0, 1, fun h01 => hJtop (Ideal.Quotient.zero_eq_one_iff.mp h01)⟩⟩
    have : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective
    have hd : 1 ≤ d := by
      have := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
      rw [h.1, hp] at this
      have : ((n + 1 : ℕ) : ℕ∞) ≤ d := by exact_mod_cast this
      norm_cast at this
      omega
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hdim' : ringKrullDim (R ⧸ J) = d' := by
      have := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hxm
      rw [h.1] at this
      exact withBot_eq_of_add_one_eq this
    have hsmul : (x • ⊤ : Submodule R R) = J := by
      rw [hJ, ← Submodule.set_smul_top_eq_span, Submodule.singleton_set_smul]
    have hdepth' : Module.depth (R ⧸ J) (R ⧸ J) = d' := by
      rw [Module.depth_quotient_eq_depth J (R ⧸ J)]
      have e : QuotSMulTop x R ≃ₗ[R] R ⧸ J := Submodule.quotEquivOfEq _ _ hsmul
      rw [← depth_eq_of_linearEquiv e]
      have := Module.depth_quotSMulTop_succ_eq R hxm hxreg
      rw [h.2] at this
      exact enat_eq_of_add_one_eq this
    have h' : IsCohenMacaulayOfDim (R ⧸ J) d' := ⟨hdim', hdepth'⟩
    have hxmin : ∀ q ∈ minimalPrimes R, q ≤ p → x ∉ q := by
      intro q hq _ hxq
      have hqass : q ∈ associatedPrimes R R := by
        apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
        rwa [Module.annihilator_eq_bot.mpr inferInstance]
      have : x ∈ ⋃ q ∈ associatedPrimes R R, (q : Set R) := Set.mem_biUnion hqass hxq
      rw [biUnion_associatedPrimes_eq_compl_regular] at this
      exact this hxreg
    have hht : (p.map (Ideal.Quotient.mk J)).height = n := by
      have := Ideal.height_map_quotientMk_span_singleton_add_one p hxp hxmin
      rw [hp] at this
      exact enat_eq_of_add_one_eq this
    have : (p.map (Ideal.Quotient.mk J)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hJp)
    have IH := ih h' (p.map (Ideal.Quotient.mk J)) hht
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJp)] at IH
    calc ((d' + 1 : ℕ) : WithBot ℕ∞) = (d' : WithBot ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (ringKrullDim (R ⧸ p) + n) + 1 := add_le_add IH le_rfl
      _ = ringKrullDim (R ⧸ p) + ((n + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rw [add_assoc]

end CMDimFormula

end IsLocalRing_IsCohenMacaulayOfDim_ringKrullDim_quotient_add_height
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsLocalRing_IsCohenMacaulayOfDim_ringKrullDim_quotient_add_height
universe u
open IsLocalRing Pointwise
open CMDimFormula in
theorem IsLocalRing.IsCohenMacaulayOfDim.ringKrullDim_quotient_add_height
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (h : IsCohenMacaulayOfDim R d) (p : Ideal R) [p.IsPrime] :
    ringKrullDim (R ⧸ p) + p.height = d := by
  have hfin : p.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  apply le_antisymm
  · rw [← h.1]
    exact ringKrullDim_quotient_add_height_le p
  · have := le_ringKrullDim_quotient_add n h p hn.symm
    rw [← hn]
    exact_mod_cast this
end
end ProofImplementation

end Src_DotTwoNeronPort078

section Src_DotTwoNeronPort085

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_RationalMap_exists_specializes_ringKrullDim_le_one_of_not_mem_domain

universe u

open CategoryTheory AlgebraicGeometry Topology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace FltWs29
namespace C4

theorem ringKrullDim_stalk_eq_height {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (a : U) :
    ringKrullDim (X.presheaf.stalk (a : X)) = (hU.primeIdealOf a).asIdeal.height := by
  have := hU.isLocalization_stalk a
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf a).asIdeal (X.presheaf.stalk
    (a : X))

theorem ringKrullDim_stalk_le_of_specializes {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (a b : U) (h : (a : X) ⤳ (b : X)) :
    ringKrullDim (X.presheaf.stalk (a : X)) ≤ ringKrullDim (X.presheaf.stalk (b : X)) := by
  rw [ringKrullDim_stalk_eq_height hU a, ringKrullDim_stalk_eq_height hU b]
  have hab : hU.primeIdealOf a ≤ hU.primeIdealOf b := by
    rw [PrimeSpectrum.le_iff_specializes]
    exact (Topology.IsInducing.subtypeVal.specializes_iff.mp h).map hU.isoSpec.hom.continuous
  exact_mod_cast Ideal.height_mono ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hab)

theorem ringKrullDim_stalk_opens {X : Scheme.{u}} (U : X.Opens) (y : U) :
    ringKrullDim ((U : Scheme.{u}).presheaf.stalk y) = ringKrullDim (X.presheaf.stalk (y : X)) :=
  ringKrullDim_eq_of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv

theorem main
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) [IsAffine Y]
    (u : X ⤏ Y) (x : X) (hx : x ∉ u.domain) :
    ∃ z : X, z ∉ u.domain ∧ z ⤳ x ∧ ringKrullDim (X.presheaf.stalk z) ≤ 1 := by
  classical
  obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⊤ : X.Opens) from trivial)
  have hU' : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU'⟩
  set E' : Set (PrimeSpectrum Γ(X, U)) := ⇑hU'.fromSpec ⁻¹' ((u.domain : Set X)ᶜ) with hE'
  have hE'cl : IsClosed E' := (u.domain.isOpen.isClosed_compl).preimage hU'.fromSpec.continuous
  set I : Ideal Γ(X, U) := PrimeSpectrum.vanishingIdeal E' with hIdef
  have hE'eq : PrimeSpectrum.zeroLocus (I : Set Γ(X, U)) = E' := by
    rw [hIdef, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hE'cl.closure_eq]
  have memE' : ∀ w : PrimeSpectrum Γ(X, U), w ∈ E' ↔ I ≤ w.asIdeal := fun w => by
    rw [← hE'eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  set p : PrimeSpectrum Γ(X, U) := hU'.primeIdealOf ⟨x, hxU⟩ with hpdef
  have hfp : hU'.fromSpec p = x := hU'.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hpE' : p ∈ E' := by
    change hU'.fromSpec p ∈ (u.domain : Set X)ᶜ
    rw [hfp]; exact hx
  obtain ⟨q, hqmin, hqp⟩ := Ideal.exists_minimalPrimes_le ((memE' p).mp hpE')
  have hqprime : q.IsPrime := hqmin.1.1
  have hIq : I ≤ q := hqmin.1.2
  set qpt : PrimeSpectrum Γ(X, U) := ⟨q, hqprime⟩ with hqpt
  have hzE' : qpt ∈ E' := (memE' qpt).mpr hIq
  have hz_dom : hU'.fromSpec qpt ∉ u.domain := hzE'
  have hzx : hU'.fromSpec qpt ⤳ x := by
    have h1 : qpt ⤳ p := (PrimeSpectrum.le_iff_specializes qpt p).mp hqp
    have h2 := h1.map hU'.fromSpec.continuous
    rwa [hfp] at h2
  have hfU : ∀ w : PrimeSpectrum Γ(X, U), hU'.fromSpec w ∈ U := fun w => by
    have : hU'.fromSpec w ∈ Set.range ⇑hU'.fromSpec := ⟨w, rfl⟩
    rwa [hU'.range_fromSpec] at this
  refine ⟨hU'.fromSpec qpt, hz_dom, hzx, ?_⟩
  by_contra hdim
  set S : Set (Ideal Γ(X, U)) := I.minimalPrimes \ {q} with hS
  have hSfin : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(X, U) I).subset
    Set.sdiff_subset
  set C : Set (PrimeSpectrum Γ(X, U)) := ⋃ q' ∈ S, PrimeSpectrum.zeroLocus (q' : Set Γ(X, U)) with
    hCdef
  have hC : IsClosed C := hSfin.isClosed_biUnion fun q' _ => PrimeSpectrum.isClosed_zeroLocus _
  set N' : (Spec Γ(X, U)).Opens := ⟨Cᶜ, hC.isOpen_compl⟩ with hN'
  have hqN' : qpt ∈ N' := by
    change qpt ∉ C
    intro hmem
    obtain ⟨q', hq'S, hq'⟩ := Set.mem_iUnion₂.mp hmem
    have hle : q' ≤ q := SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hq')
    have : q' = q := le_antisymm hle (hqmin.2 ⟨hq'S.1.1.1, hq'S.1.1.2⟩ hle)
    exact hq'S.2 this
  have key : ∀ w ∈ N', w ∈ E' → q ≤ w.asIdeal := by
    intro w hwN hwE
    have : w.asIdeal.IsPrime := w.isPrime
    obtain ⟨q'', hq''min, hq''w⟩ := Ideal.exists_minimalPrimes_le ((memE' w).mp hwE)
    by_cases h : q'' = q
    · exact h ▸ hq''w
    · exact absurd (Set.mem_iUnion₂.mpr ⟨q'', ⟨hq''min, h⟩, (PrimeSpectrum.mem_zeroLocus _ _).mpr
        hq''w⟩) hwN
  set N : X.Opens := hU'.fromSpec ''ᵁ N' with hNdef
  have hzN : hU'.fromSpec qpt ∈ N := ⟨qpt, hqN', rfl⟩
  have hNdim : ∀ w : X, w ∈ N → w ∉ u.domain → ¬ ringKrullDim (X.presheaf.stalk w) ≤ 1 := by
    rintro _ ⟨w', hw'N, rfl⟩ hw_dom hle
    have hqw : q ≤ w'.asIdeal := key w' hw'N hw_dom
    have hsp : hU'.fromSpec qpt ⤳ hU'.fromSpec w' :=
      ((PrimeSpectrum.le_iff_specializes qpt w').mp hqw).map hU'.fromSpec.continuous
    exact hdim ((ringKrullDim_stalk_le_of_specializes hU' ⟨_, hfU qpt⟩ ⟨_, hfU w'⟩ hsp).trans hle)
  have hT : ∀ y : (N : Scheme.{u}), IsDomain ((N : Scheme.{u}).presheaf.stalk y) ∧
      IsIntegrallyClosed ((N : Scheme.{u}).presheaf.stalk y) := fun y => by
    have := hX y.1
    exact ⟨(N.stalkIso y).commRingCatIsoToRingEquiv.toMulEquiv.isDomain,
      IsIntegrallyClosed.of_equiv (N.stalkIso y).commRingCatIsoToRingEquiv.symm⟩
  set V : (N : Scheme.{u}).Opens := N.ι ⁻¹ᵁ u.domain with hVdef
  have hV : ∀ y : (N : Scheme.{u}), ringKrullDim ((N : Scheme.{u}).presheaf.stalk y) ≤ 1 → y ∈ V :=
    by
    intro y hy
    by_contra hyV
    exact hNdim y.1 y.2 hyV ((ringKrullDim_stalk_opens N y).ge.trans hy)
  have hrange : Set.range ⇑(V.ι ≫ N.ι) ⊆ Set.range ⇑u.domain.ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact t.2
  set ι' := IsOpenImmersion.lift u.domain.ι (V.ι ≫ N.ι) hrange with hι'def
  have hι' : ι' ≫ u.domain.ι = V.ι ≫ N.ι := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ, -⟩ :=
    AlgebraicGeometry.existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
    hT V hV (ι' ≫ u.toPartialMap.hom)
  have hNdense : Dense (N : Set X) := N.isOpen.dense ⟨_, hzN⟩
  set g : X.PartialMap Y := ⟨N, hNdense, φ⟩ with hgdef
  have hequiv : g.equiv u.toPartialMap := by
    have hWdense : Dense ((N ⊓ u.domain : X.Opens) : Set X) :=
      hNdense.inter_of_isOpen_left u.dense_domain N.isOpen
    refine ⟨N ⊓ u.domain, hWdense, inf_le_left, inf_le_right, ?_⟩
    change X.homOfLE (inf_le_left : N ⊓ u.domain ≤ N) ≫ φ =
      X.homOfLE (inf_le_right : N ⊓ u.domain ≤ u.domain) ≫ u.toPartialMap.hom
    have hrangeW : Set.range ⇑(X.homOfLE (inf_le_left : N ⊓ u.domain ≤ N)) ⊆ Set.range ⇑V.ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (X.homOfLE _ ≫ N.ι) t ∈ u.domain
      rw [Scheme.homOfLE_ι]
      exact t.2.2
    set l := IsOpenImmersion.lift V.ι (X.homOfLE (inf_le_left : N ⊓ u.domain ≤ N)) hrangeW with
      hldef
    have hl : l ≫ V.ι = X.homOfLE _ := IsOpenImmersion.lift_fac _ _ _
    change X.homOfLE _ ≫ φ = X.homOfLE _ ≫ u.toPartialMap.hom
    erw [← hl, Category.assoc, hφ, ← Category.assoc]
    congr 1
    erw [← cancel_mono u.domain.ι, Category.assoc, hι', ← Category.assoc, hl, Scheme.homOfLE_ι]
    exact (X.homOfLE_ι _).symm
  have hgu : g.toRationalMap = u := by
    rw [Scheme.PartialMap.toRationalMap_eq_iff.mpr hequiv,
      Scheme.RationalMap.toRationalMap_toPartialMap]
  have hzdom : hU'.fromSpec qpt ∈ g.toRationalMap.domain := g.le_domain_toRationalMap hzN
  rw [hgu] at hzdom
  exact hz_dom hzdom

end FltWs29.C4

end Scheme_RationalMap_exists_specializes_ringKrullDim_le_one_of_not_mem_domain
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open AlgebraicCurves.Geometry.Schemes.Proofs in
open Scheme_RationalMap_exists_specializes_ringKrullDim_le_one_of_not_mem_domain in
theorem exists_specializes_ringKrullDim_le_one_of_not_mem_domain
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) [IsAffine Y]
    (u : X ⤏ Y) (x : X) (hx : x ∉ u.domain) :
    ∃ z : X, z ∉ u.domain ∧ z ⤳ x ∧ ringKrullDim (X.presheaf.stalk z) ≤ 1 :=
  FltWs29.C4.main hX u x hx
end AlgebraicGeometry.Scheme.RationalMap
end ProofImplementation

end Src_DotTwoNeronPort085

section Src_DotTwoNeronPort141

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_exists_quotient_of_finiteLocallyFree_equivalenceRelation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Q1SCH

open AlgebraicGeometry.Scheme in
theorem exists_invariant_affine_cover
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (haff : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X → X.Opens, (∀ x, IsAffineOpen (W x)) ∧ (∀ x, x ∈ W x) ∧ (∀ x, s ⁻¹ᵁ W x = t ⁻¹ᵁ W x) :=
      by
  choose U hU hxU using haff
  have hneighborhood (x : X) :
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W := by
    obtain ⟨W, hW, hxW, _, hinv⟩ :=
      exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
        s t hequiv (Set.finite_singleton x) (hU x) (by
          intro y hy r hr
          have h : y = x := Set.mem_singleton_iff.mp hy
          subst y
          exact hxU x r hr)
    exact ⟨W, hW, hxW (Set.mem_singleton x), hinv⟩
  choose W hW hxW hinv using hneighborhood
  exact ⟨W, hW, hxW, hinv⟩

section restrict

variable {X R : Scheme.{u}} (s t : R ⟶ X) (W : X.Opens) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W)

noncomputable def sW : (s ⁻¹ᵁ W).toScheme ⟶ W.toScheme := s ∣_ W

noncomputable def tW : (s ⁻¹ᵁ W).toScheme ⟶ W.toScheme := (R.isoOfEq hinv).hom ≫ (t ∣_ W)

theorem sW_ι : sW s W ≫ W.ι = (s ⁻¹ᵁ W).ι ≫ s := morphismRestrict_ι s W

theorem tW_ι : tW s t W hinv ≫ W.ι = (s ⁻¹ᵁ W).ι ≫ t := by
  rw [tW, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]

theorem isPullback_sW : IsPullback (s ⁻¹ᵁ W).ι (sW s W) s W.ι :=
  (isPullback_morphismRestrict s W).flip

theorem isPullback_tW : IsPullback (s ⁻¹ᵁ W).ι (tW s t W hinv) t W.ι := by
  refine (isPullback_morphismRestrict t W).flip.of_iso (R.isoOfEq hinv).symm (Iso.refl _) (Iso.refl
    _)
    (Iso.refl _) ?_ ?_
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Scheme.isoOfEq_inv_ι]
  · simp only [tW, Iso.refl_hom, Iso.symm_hom, Category.comp_id, Iso.inv_hom_id_assoc]

scoped instance [IsFinite s] : IsFinite (sW s W) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_sW s W) inferInstance
scoped instance [Flat s] : Flat (sW s W) :=
  MorphismProperty.of_isPullback (P := @Flat) (isPullback_sW s W) inferInstance
scoped instance [LocallyOfFinitePresentation s] : LocallyOfFinitePresentation (sW s W) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (isPullback_sW s W)
    inferInstance
theorem tW_finite [IsFinite t] : IsFinite (tW s t W hinv) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_tW s t W hinv) inferInstance
theorem tW_flat [Flat t] : Flat (tW s t W hinv) :=
  MorphismProperty.of_isPullback (P := @Flat) (isPullback_tW s t W hinv) inferInstance
theorem tW_lfp [LocallyOfFinitePresentation t] : LocallyOfFinitePresentation (tW s t W hinv) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (isPullback_tW s t W hinv)
    inferInstance

theorem mono_restrict
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    {T : Scheme.{u}} (a b : T ⟶ (s ⁻¹ᵁ W).toScheme) (h₁ : a ≫ sW s W = b ≫ sW s W)
    (h₂ : a ≫ tW s t W hinv = b ≫ tW s t W hinv) : a = b := by
  rw [← cancel_mono (s ⁻¹ᵁ W).ι]
  apply hmono
  · have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [Category.assoc, Category.assoc, ← sW_ι, hra1]
  · have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [Category.assoc, Category.assoc, ← tW_ι s t W hinv, hra2]

theorem rel_restrict_iff {T : Scheme.{u}} (x y : T ⟶ W.toScheme) :
    (∃ φ : T ⟶ (s ⁻¹ᵁ W).toScheme, φ ≫ sW s W = x ∧ φ ≫ tW s t W hinv = y) ↔
      ∃ ψ : T ⟶ R, ψ ≫ s = x ≫ W.ι ∧ ψ ≫ t = y ≫ W.ι := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ ≫ (s ⁻¹ᵁ W).ι, by rw [Category.assoc, Category.assoc, sW_ι],
      by rw [Category.assoc, Category.assoc, tW_ι]⟩
  · rintro ⟨ψ, h₁, h₂⟩
    have hrange : Set.range ψ.base ⊆ Set.range (s ⁻¹ᵁ W).ι.base := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      change s (ψ p) ∈ W
      rw [← Scheme.Hom.comp_apply, h₁, Scheme.Hom.comp_apply]
      exact (x p).2
    refine ⟨IsOpenImmersion.lift (s ⁻¹ᵁ W).ι ψ hrange, ?_, ?_⟩
    · rw [← cancel_mono W.ι, Category.assoc, sW_ι, ← Category.assoc, IsOpenImmersion.lift_fac, h₁]
    · rw [← cancel_mono W.ι, Category.assoc, tW_ι, ← Category.assoc, IsOpenImmersion.lift_fac, h₂]

theorem equivalence_restrict
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (T : Scheme.{u}) :
    Equivalence fun x y : T ⟶ W.toScheme =>
      ∃ φ : T ⟶ (s ⁻¹ᵁ W).toScheme, φ ≫ sW s W = x ∧ φ ≫ tW s t W hinv = y := by
  have E := hequiv T
  exact
    { refl := fun x => (rel_restrict_iff s t W hinv x x).2 (E.refl _)
      symm := fun h => (rel_restrict_iff s t W hinv _ _).2 (E.symm ((rel_restrict_iff s t W hinv _
        _).1 h))
      trans := fun h h' => (rel_restrict_iff s t W hinv _ _).2
        (E.trans ((rel_restrict_iff s t W hinv _ _).1 h) ((rel_restrict_iff s t W hinv _ _).1 h')) }

end restrict

theorem main {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (haff : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ r : R, s r = x → t r ∈ U) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  obtain ⟨W, hW, hxW, hinv⟩ := exists_invariant_affine_cover s t hequiv haff
  have loc : ∀ x : X, ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (p : (W x).toScheme ⟶ Y)
      (w : sW s (W x) ≫ p = tW s t (W x) (hinv x) ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback (sW s (W x)) (tW s t (W x) (hinv x)) p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) :=
    fun x => by
      have : IsAffine (W x).toScheme := hW x
      have := tW_finite s t (W x) (hinv x)
      have := tW_flat s t (W x) (hinv x)
      have := tW_lfp s t (W x) (hinv x)
      exact
        AlgebraicGeometry.Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
        (sW s (W x)) (tW s t (W x) (hinv x))
        (fun a b h₁ h₂ => mono_restrict s t (W x) (hinv x) hmono a b h₁ h₂)
        (equivalence_restrict s t (W x) (hinv x) hequiv)
  refine AlgebraicGeometry.Scheme.exists_quotient_of_forall_exists_quotient_restrict s t W hxW hinv
    fun x => ?_
  obtain ⟨Y, _, p, w, h₁, h₂, h₃, h₄, h₅, -⟩ := loc x
  exact ⟨Y, p, w, h₁, h₂, h₃, h₄, h₅⟩

end Q1SCH

end Scheme_exists_quotient_of_finiteLocallyFree_equivalenceRelation
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end ProofImplementation

section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Schemes
open AlgebraicCurves.Geometry.Schemes.Proofs
open AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_exists_quotient_of_finiteLocallyFree_equivalenceRelation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
theorem AlgebraicGeometry.Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (haff : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ r : R, s r = x → t r ∈ U) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) :=
  Q1SCH.main s t hmono hequiv haff

end

end Src_DotTwoNeronPort141

section Src_DotTwoNeronPort245

section ProofImplementation

open ProjSpaceCech
open ProjSpaceCech.GradedModule
open scoped ProjSpaceCech.GradedModule
open ProjSpaceCech.GradedModule.Presentation
open scoped ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation
namespace AlgebraicCurves.Cohomology.Cech.Proofs
namespace ProjSpaceCech_GradedModule_Presentation_finite_H_of_ses

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech

section SES

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}
variable (σ : GradedModule.Presentation D)


namespace GradedModule
end GradedModule
theorem GradedModule.piC_surjective (i : ℕ) : Function.Surjective ((GradedModule.Hom.cochainMap σ.hom) i) := by
  intro f; classical
  have hk : ∀ s, ∃ g, GradedModule.Hom.secMap σ.hom (Idx.img n s) g = f s := by
    intro s; obtain ⟨x⟩ := f s
    obtain ⟨m', hm', hπ⟩ := σ.surj _ x.num x.hnum
    exact ⟨GradedModule.sec.mk _ _ ⟨x.denExp, x.hden, m', hm'⟩,
      (GradedModule.sec_mk_eq _ _).mpr ⟨0, fun _ _ => rfl, by simp [hπ]⟩⟩
  choose g hg using hk; exact ⟨g, funext hg⟩

theorem GradedModule.iotaC_injective (i : ℕ) : Function.Injective ((GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i) := by
  have hinj : ∀ I, Function.Injective
      (GradedModule.Hom.secMap (GradedModule.Presentation.kerIncl σ) I) := by
    intro I z₁ z₂
    obtain ⟨x⟩ := z₁; obtain ⟨y⟩ := z₂
    intro h
    obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq σ.F I).mp h
    exact (GradedModule.sec_mk_eq σ.ker I).mpr ⟨c, hc, heq⟩
  intro f g hfg; funext s
  exact hinj _ (congrFun hfg s)

theorem GradedModule.altC_exact (i : ℕ) :
    LinearMap.ker ((GradedModule.Hom.cochainMap σ.hom) i) = LinearMap.range ((GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i) := by
  refine le_antisymm ?_ ?_
  · intro f hf; classical
    have hfs : ∀ s, ∃ g, GradedModule.Hom.secMap (GradedModule.Presentation.kerIncl σ) _ g = f s
      := by
      intro s
      obtain ⟨x, hx⟩ := Quotient.exists_rep (f s)
      have hfs0 : GradedModule.Hom.secMap σ.hom _ (f s) = 0 :=
        congrFun (LinearMap.mem_ker.mp hf) s
      rw [← hx] at hfs0
      obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq D _).mp hfs0
      simp only [map_zero, add_zero] at heq
      have hK : GradedModule.monMul σ.F c x.num ∈ σ.K := by
        rw [LinearMap.mem_ker, GradedModule.Hom.map_monMul]; exact heq
      have hgr : GradedModule.monMul σ.F c x.num
          ∈ σ.F.grade (∑ j, ((c + x.denExp) j : ℤ)) := by
        have h := GradedModule.monMul_mem_grade σ.F c _ x.num x.hnum
        have hsum : (∑ j, (x.denExp j : ℤ)) + (∑ j, (c j : ℤ))
            = ∑ j, ((c + x.denExp) j : ℤ) := by
          simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]; ring
        rwa [hsum] at h
      refine ⟨GradedModule.sec.mk σ.ker _
        ⟨c + x.denExp, GradedModule.Frac.supp_add _ hc x.hden,
          GradedModule.monMul σ.F c x.num, ⟨hgr, hK⟩⟩, ?_⟩
      rw [← hx]
      refine (GradedModule.sec_mk_eq σ.F _).mpr ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul σ.F (0 + x.denExp) (GradedModule.monMul σ.F c x.num)
        = GradedModule.monMul σ.F (0 + (c + x.denExp)) x.num
      rw [zero_add, zero_add, ← GradedModule.monMul_add_apply, add_comm]
    choose g hg using hfs; exact ⟨g, funext hg⟩
  · rintro f ⟨g, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun s => ?_)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (g s)
    change GradedModule.Hom.secMap σ.hom _
        (GradedModule.Hom.secMap (GradedModule.Presentation.kerIncl σ) _ (g s)) = 0
    rw [← hy]
    refine (GradedModule.sec_mk_eq D _).mpr ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul D 0 (σ.hom.toLinearMap y.num) = GradedModule.monMul D _ 0
    rw [LinearMap.mem_ker.mp y.hnum.2, map_zero, map_zero]

theorem GradedModule.snake_data (i : ℕ)
    (z : ↥(LinearMap.ker (GradedModule.d D i))) :
    ∃ (k₀ : ↥(LinearMap.ker (GradedModule.d σ.ker (i + 1))))
      (f₀ : GradedModule.cochain σ.F i),
        (GradedModule.Hom.cochainMap σ.hom) i f₀ = z.1 ∧ (GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) (i + 1) k₀.1 = GradedModule.d σ.F i f₀ ∧
        ∀ f, (GradedModule.Hom.cochainMap σ.hom) i f = z.1 → ∃ h, (GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) (i + 1) k₀.1
          = GradedModule.d σ.F i f + (GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) (i + 1) (GradedModule.d σ.ker i h) := by
  obtain ⟨f₀, hf₀⟩ := GradedModule.piC_surjective σ i z.1
  have hdF : GradedModule.d σ.F i f₀ ∈ LinearMap.range ((GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) (i + 1)) := by
    rw [← GradedModule.altC_exact]
    refine LinearMap.mem_ker.mpr ?_
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hf₀]
    exact LinearMap.mem_ker.mp z.2
  obtain ⟨k₀, hk₀⟩ := hdF
  have hk₀c : k₀ ∈ LinearMap.ker (GradedModule.d σ.ker (i + 1)) := by
    refine LinearMap.mem_ker.mpr (GradedModule.iotaC_injective σ (i + 2) ?_)
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hk₀,
      map_zero]
    exact LinearMap.congr_fun (GradedModule.d_sq σ.F i) f₀
  refine ⟨⟨k₀, hk₀c⟩, f₀, hf₀, hk₀, fun f hf => ?_⟩
  have hdiff : f₀ - f ∈ LinearMap.range ((GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i) := by
    rw [← GradedModule.altC_exact]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hf₀, hf, sub_self])
  obtain ⟨h, hh⟩ := hdiff
  refine ⟨h, ?_⟩
  rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hh,
    map_sub, hk₀]
  abel


def GradedModule.delta0 (i : ℕ) :
    ↥(LinearMap.ker (GradedModule.d D i)) →ₗ[R] GradedModule.H σ.ker (i + 1) := by
  classical
  choose k₀ f₀ hf₀ hk₀ hany using GradedModule.snake_data σ i
  refine
    { toFun := fun z => Submodule.Quotient.mk (k₀ z)
      map_add' := fun z₁ z₂ => (Submodule.Quotient.eq _).mpr ?_
      map_smul' := fun r z => (Submodule.Quotient.eq _).mpr ?_ }
  · obtain ⟨h, hh⟩ := hany (z₁ + z₂) (f₀ z₁ + f₀ z₂) (by rw [map_add, hf₀, hf₀]; rfl)
    refine ⟨h, GradedModule.iotaC_injective σ (i + 1) ?_⟩
    simp only [Submodule.coe_subtype, map_sub, map_add]
    rw [hh, hk₀, hk₀, map_add]; abel
  · obtain ⟨h, hh⟩ := hany (r • z) (r • f₀ z) (by rw [map_smul, hf₀]; rfl)
    refine ⟨h, GradedModule.iotaC_injective σ (i + 1) ?_⟩
    simp only [Submodule.coe_subtype, map_sub, map_smul, RingHom.id_apply]
    rw [hh, hk₀, map_smul]; abel

theorem GradedModule.ker_delta0_le (i : ℕ) :
    LinearMap.ker (GradedModule.delta0 σ i)
      ≤ LinearMap.range (GradedModule.Hom.cochainMapKer σ.hom i) := by
  classical
  intro z hz
  simp only [GradedModule.delta0, LinearMap.mem_ker] at hz
  obtain ⟨h', hh'⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  simp only [Submodule.coe_subtype] at hh'
  obtain ⟨f₀, hf₀, hk₀, _⟩ := Classical.choose_spec (GradedModule.snake_data σ i z)
  have hdF : GradedModule.d σ.F i (f₀ - (GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i h') = 0 := by
    have hchain := LinearMap.congr_fun
      (GradedModule.Hom.cochainMap_comm (GradedModule.Presentation.kerIncl σ) i) h'
    simp only [LinearMap.comp_apply] at hchain
    rw [map_sub, hchain, hh', hk₀, sub_self]
  refine ⟨⟨f₀ - (GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i h', LinearMap.mem_ker.mpr hdF⟩, Subtype.ext ?_⟩
  change (GradedModule.Hom.cochainMap σ.hom) i (f₀ - (GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i h') = z.1
  have hιker : (GradedModule.Hom.cochainMap σ.hom) i ((GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)) i h') = 0 :=
    LinearMap.mem_ker.mp (GradedModule.altC_exact σ i ▸ ⟨h', rfl⟩)
  rw [map_sub, hf₀, hιker, sub_zero]

theorem GradedModule.delta0_vanish_on_bdry (j : ℕ)
    (z : ↥(LinearMap.ker (GradedModule.d D (j + 1))))
    (hz : z.1 ∈ LinearMap.range (GradedModule.d D j)) :
    GradedModule.delta0 σ (j + 1) z = 0 := by
  classical
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w', hw'⟩ := GradedModule.piC_surjective σ j w
  have hπf : (GradedModule.Hom.cochainMap σ.hom) (j + 1) (GradedModule.d σ.F j w') = z.1 := by
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hw', hw]
  obtain ⟨_, _, _, hany⟩ :=
    Classical.choose_spec (GradedModule.snake_data σ (j + 1) z)
  obtain ⟨h, hh⟩ := hany _ hπf
  simp only [GradedModule.delta0]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨h,
    GradedModule.iotaC_injective σ (j + 2) ?_⟩
  have hsq : (GradedModule.d σ.F (j + 1)) ((GradedModule.d σ.F j) w') = 0 := by
    have h0 := LinearMap.congr_fun (GradedModule.d_sq σ.F j) w'
    rwa [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  simp only [Submodule.coe_subtype, hh, hsq, zero_add]

namespace GradedModule
namespace Presentation
end Presentation
end GradedModule
theorem GradedModule.Presentation.finite_H_of_ses' [IsNoetherianRing R] (i : ℕ)
    (hF : Module.Finite R (GradedModule.H σ.F i))
    (hK : Module.Finite R (GradedModule.H σ.ker (i + 1))) :
    Module.Finite R (GradedModule.H D i) := by
  classical
  have hrange_α : (LinearMap.range (GradedModule.Hom.HMap σ.hom i)).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.finite_def.mp hF).map _
  have hNα : IsNoetherian R
      ↥(LinearMap.range (GradedModule.Hom.HMap σ.hom i)) :=
    isNoetherian_of_fg_of_noetherian _ hrange_α
  have hNK : IsNoetherian R (GradedModule.H σ.ker (i + 1)) := by
    have := hK; exact isNoetherian_of_isNoetherianRing_of_finite R _
  have hker_δ_le : ∀ (δ : GradedModule.H D i →ₗ[R] GradedModule.H σ.ker (i + 1))
      (_ : LinearMap.ker δ ≤ LinearMap.range (GradedModule.Hom.HMap σ.hom i)),
      Module.Finite R (GradedModule.H D i) := by
    intro δ hδ
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker δ ?_ ?_⟩
    · rw [Submodule.map_top]
      exact (IsNoetherian.noetherian _ : (LinearMap.range δ).FG)
    · rw [top_inf_eq]
      have hcomap : ((LinearMap.ker δ).comap
          (LinearMap.range (GradedModule.Hom.HMap σ.hom i)).subtype).FG :=
        IsNoetherian.noetherian _
      have hmap := hcomap.map (LinearMap.range (GradedModule.Hom.HMap σ.hom i)).subtype
      rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hδ] at hmap
  rcases i with _ | j
  · exact hker_δ_le (GradedModule.delta0 σ 0) (GradedModule.ker_delta0_le σ 0)
  · refine hker_δ_le
      (Submodule.liftQ _ (GradedModule.delta0 σ (j + 1))
        (fun z hz => GradedModule.delta0_vanish_on_bdry σ j z hz)) ?_
    intro z hz
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hw0 : GradedModule.delta0 σ (j + 1) w = 0 := by
      have h := LinearMap.mem_ker.mp hz
      erw [Submodule.liftQ_apply] at h
      exact h
    obtain ⟨f', hf'⟩ := GradedModule.ker_delta0_le σ (j + 1) (LinearMap.mem_ker.mpr hw0)
    exact ⟨Submodule.Quotient.mk f', congrArg Submodule.Quotient.mk hf'⟩

end SES

end ProjSpaceCech

end
end ProjSpaceCech_GradedModule_Presentation_finite_H_of_ses
end AlgebraicCurves.Cohomology.Cech.Proofs
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_Presentation_finite_H_of_ses Finset Function MvPolynomial in
theorem ProjSpaceCech.GradedModule.Presentation.finite_H_of_ses {R : Type u} [CommRing R]
    [IsNoetherianRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) (i : ℕ)
    (hF : Module.Finite R (ProjSpaceCech.GradedModule.H σ.F i)) (hK : Module.Finite R
      (ProjSpaceCech.GradedModule.H σ.ker (i + 1))) :
    Module.Finite R (ProjSpaceCech.GradedModule.H D i) :=
  ProjSpaceCech.GradedModule.Presentation.finite_H_of_ses' σ i hF hK

end Src_DotTwoNeronPort245

section Src_DotTwoTamePort065

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

def henselFactorization_henselIterate {R : Type*} [CommRing R]
    (π : R) (F0 : R[X]) (corr : ℕ → R[X]) : ℕ → R[X]
  | 0 => F0
  | n + 1 =>
      henselFactorization_henselIterate π F0 corr n +
        Polynomial.C (π ^ (n + 1)) * corr (n + 1)

@[simp]
theorem henselFactorization_henselIterate_zero
    {R : Type*} [CommRing R] (π : R) (F0 : R[X]) (corr : ℕ → R[X]) :
    henselFactorization_henselIterate π F0 corr 0 = F0 :=
  rfl

@[simp]
theorem henselFactorization_henselIterate_succ
    {R : Type*} [CommRing R] (π : R) (F0 : R[X]) (corr : ℕ → R[X])
    (n : ℕ) :
    henselFactorization_henselIterate π F0 corr (n + 1) =
      henselFactorization_henselIterate π F0 corr n +
        Polynomial.C (π ^ (n + 1)) * corr (n + 1) :=
  rfl

theorem henselFactorization_henselIterate_reduction_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ n i : ℕ,
      (henselFactorization_henselIterate π F0 corr n - F0).coeff i ∈
        IsLocalRing.maximalIdeal R := by
  intro n
  induction n with
  | zero =>
      intro i
      rw [henselFactorization_henselIterate_zero, sub_self, Polynomial.coeff_zero]
      exact (IsLocalRing.maximalIdeal R).zero_mem
  | succ n ih =>
      intro i
      simpa [henselFactorization_henselIterate_succ] using
        (henselFactorization_update_preserves_reduction_of_mem
          (π := π) (n := n + 1)
          (g := henselFactorization_henselIterate π F0 corr n)
          (g0 := F0) (p := corr (n + 1))
          (Nat.succ_pos n) hπ ih i)

theorem henselFactorization_henselIterate_span_singleton
    {R : Type*} [CommRing R] {π : R}
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ n i : ℕ,
      (henselFactorization_henselIterate π F0 corr n - F0).coeff i ∈
        Ideal.span ({π} : Set R) := by
  intro n
  induction n with
  | zero =>
      intro i
      rw [henselFactorization_henselIterate_zero, sub_self, Polynomial.coeff_zero]
      exact (Ideal.span ({π} : Set R)).zero_mem
  | succ n ih =>
      intro i
      simpa [henselFactorization_henselIterate_succ] using
        (henselFactorization_update_preserves_span_singleton
          (π := π) (n := n + 1)
          (g := henselFactorization_henselIterate π F0 corr n)
          (g0 := F0) (p := corr (n + 1))
          (Nat.succ_pos n) ih i)

theorem henselFactorization_henselIterate_natDegree_le
    {R : Type*} [CommRing R] {π : R} {F0 : R[X]} {corr : ℕ → R[X]} {M : ℕ}
    (hF0 : F0.natDegree ≤ M)
    (hcorr : ∀ n : ℕ, (corr n).natDegree ≤ M) :
    ∀ n : ℕ, (henselFactorization_henselIterate π F0 corr n).natDegree ≤ M := by
  intro n
  induction n with
  | zero =>
      simpa using hF0
  | succ n ih =>
      rw [henselFactorization_henselIterate_succ]
      have hterm :
          (Polynomial.C (π ^ (n + 1)) * corr (n + 1)).natDegree ≤ M :=
        (Polynomial.natDegree_C_mul_le (π ^ (n + 1)) (corr (n + 1))).trans
          (hcorr (n + 1))
      exact Polynomial.natDegree_add_le_of_degree_le ih hterm

theorem henselFactorization_henselIterate_eq_of_corr_eq_le
    {R : Type*} [CommRing R] {π : R} {F0 : R[X]}
    {corr corr' : ℕ → R[X]} :
    ∀ n : ℕ,
      (∀ k : ℕ, k ≤ n → corr k = corr' k) →
        henselFactorization_henselIterate π F0 corr n =
          henselFactorization_henselIterate π F0 corr' n := by
  intro n hcorr
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [henselFactorization_henselIterate_succ,
        henselFactorization_henselIterate_succ]
      have hprev :
          henselFactorization_henselIterate π F0 corr n =
            henselFactorization_henselIterate π F0 corr' n :=
        ih (by
          intro k hk
          exact hcorr k (Nat.le_trans hk (Nat.le_succ n)))
      rw [hprev, hcorr (n + 1) le_rfl]

theorem henselFactorization_henselIterate_update_of_lt
    {R : Type*} [CommRing R] (π : R) (F0 : R[X])
    (corr : ℕ → R[X]) {n k : ℕ} (c : R[X]) (h : n < k) :
    henselFactorization_henselIterate π F0 (Function.update corr k c) n =
      henselFactorization_henselIterate π F0 corr n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [henselFactorization_henselIterate_succ,
        henselFactorization_henselIterate_succ]
      have hnlt : n < k := lt_trans (Nat.lt_succ_self n) h
      rw [ih hnlt]
      have hne : n + 1 ≠ k := ne_of_lt h
      rw [Function.update_of_ne hne]

theorem henselFactorization_henselIterate_update_next
    {R : Type*} [CommRing R] (π : R) (F0 : R[X])
    (corr : ℕ → R[X]) (n : ℕ) (c : R[X]) :
    henselFactorization_henselIterate π F0
        (Function.update corr (n + 1) c) (n + 1) =
      henselFactorization_henselIterate π F0 corr n +
        Polynomial.C (π ^ (n + 1)) * c := by
  rw [henselFactorization_henselIterate_succ]
  rw [henselFactorization_henselIterate_update_of_lt
    (π := π) (F0 := F0) (corr := corr) (c := c) (Nat.lt_succ_self n)]
  rw [Function.update_self]

theorem henselFactorization_henselIterate_update_preserves_factor_of_le
    {R : Type*} [CommRing R] {π : R}
    {f g0 h0 : R[X]} (pCorr qCorr : ℕ → R[X])
    {n r : ℕ} (hr : r ≤ n) (p q fn : R[X])
    (hfactor :
      f - henselFactorization_henselIterate π g0 pCorr r *
          henselFactorization_henselIterate π h0 qCorr r =
        Polynomial.C (π ^ (r + 1)) * fn) :
    f - henselFactorization_henselIterate π g0
          (Function.update pCorr (n + 1) p) r *
        henselFactorization_henselIterate π h0
          (Function.update qCorr (n + 1) q) r =
      Polynomial.C (π ^ (r + 1)) * fn := by
  have hrlt : r < n + 1 := Nat.lt_succ_of_le hr
  rw [henselFactorization_henselIterate_update_of_lt
      (π := π) (F0 := g0) (corr := pCorr) (c := p) hrlt,
    henselFactorization_henselIterate_update_of_lt
      (π := π) (F0 := h0) (corr := qCorr) (c := q) hrlt]
  exact hfactor

theorem henselFactorization_henselIterate_update_next_factor
    {R : Type*} [CommRing R] {π : R}
    {f g0 h0 : R[X]} (pCorr qCorr : ℕ → R[X])
    (n : ℕ) (p q fnNext : R[X])
    (hfactorNext :
      f - (henselFactorization_henselIterate π g0 pCorr n +
            Polynomial.C (π ^ (n + 1)) * p) *
          (henselFactorization_henselIterate π h0 qCorr n +
            Polynomial.C (π ^ (n + 1)) * q) =
        Polynomial.C (π ^ (n + 2)) * fnNext) :
    f - henselFactorization_henselIterate π g0
          (Function.update pCorr (n + 1) p) (n + 1) *
        henselFactorization_henselIterate π h0
          (Function.update qCorr (n + 1) q) (n + 1) =
      Polynomial.C (π ^ (n + 2)) * fnNext := by
  rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := g0) (corr := pCorr) (c := p),
    henselFactorization_henselIterate_update_next
      (π := π) (F0 := h0) (corr := qCorr) (c := q)]
  exact hfactorNext

theorem henselFactorization_update_corr_natDegree_le
    {R : Type*} [CommRing R] {corr : ℕ → R[X]} {k M : ℕ} {c : R[X]}
    (hcorr : ∀ r : ℕ, (corr r).natDegree ≤ M)
    (hc : c.natDegree ≤ M) :
    ∀ r : ℕ, ((Function.update corr k c) r).natDegree ≤ M := by
  intro r
  by_cases h : r = k
  · subst r
    simpa [Function.update_self] using hc
  · rw [Function.update_of_ne h]
    exact hcorr r

theorem henselFactorization_henselIterate_succ_sub_eq
    {R : Type*} [CommRing R] (π : R) (F0 : R[X]) (corr : ℕ → R[X])
    (n : ℕ) :
    henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n =
      Polynomial.C (π ^ (n + 1)) * corr (n + 1) := by
  rw [henselFactorization_henselIterate_succ]
  ring

theorem henselFactorization_henselIterate_succ_sub_coeff_mem_span_singleton_pow
    {R : Type*} [CommRing R] {π : R} (F0 : R[X]) (corr : ℕ → R[X])
    (n i : ℕ) :
    (henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n).coeff i ∈
      Ideal.span ({π ^ (n + 1)} : Set R) := by
  rw [henselFactorization_henselIterate_succ_sub_eq, Polynomial.coeff_C_mul]
  refine Ideal.mem_span_singleton'.mpr ⟨(corr (n + 1)).coeff i, ?_⟩
  ring

theorem henselFactorization_henselIterate_succ_sub_coeff_mem_span_pow
    {R : Type*} [CommRing R] {π : R} (F0 : R[X]) (corr : ℕ → R[X])
    (n i : ℕ) :
    (henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n).coeff i ∈
      Ideal.span ({π} : Set R) ^ (n + 1) := by
  rw [Ideal.span_singleton_pow]
  exact henselFactorization_henselIterate_succ_sub_coeff_mem_span_singleton_pow
    F0 corr n i

theorem henselFactorization_henselIterate_succ_sub_coeff_mem_maximalIdeal_pow_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (F0 : R[X]) (corr : ℕ → R[X]) (n i : ℕ) :
    (henselFactorization_henselIterate π F0 corr (n + 1) -
        henselFactorization_henselIterate π F0 corr n).coeff i ∈
      IsLocalRing.maximalIdeal R ^ (n + 1) :=
  henselFactorization_coeff_mem_maximalIdeal_pow_of_factor_of_mem
    (π := π) (n := n + 1) hπ
    (henselFactorization_henselIterate_succ_sub_eq π F0 corr n) i

theorem henselFactorization_henselIterate_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ {m n : ℕ}, m ≤ n → ∀ i : ℕ,
      (henselFactorization_henselIterate π F0 corr n -
          henselFactorization_henselIterate π F0 corr m).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (m + 1) := by
  intro m n hmn
  induction n generalizing m with
  | zero =>
      intro i
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      simp only [hm0, zero_add, pow_one, henselFactorization_henselIterate_zero, sub_self,
        Polynomial.coeff_zero, zero_mem]
  | succ n ih =>
      intro i
      by_cases hm : m = n + 1
      · simp only [hm, henselFactorization_henselIterate_succ, map_pow, sub_self,
        Polynomial.coeff_zero, zero_mem]
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
        have hprev := ih hmle i
        have hincr :
            (henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr n).coeff i ∈
              IsLocalRing.maximalIdeal R ^ (m + 1) :=
          (Ideal.pow_le_pow_right (Nat.succ_le_succ hmle))
            (henselFactorization_henselIterate_succ_sub_coeff_mem_maximalIdeal_pow_of_mem
              (π := π) hπ F0 corr n i)
        have hsplit :
            henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr m =
              (henselFactorization_henselIterate π F0 corr n -
                  henselFactorization_henselIterate π F0 corr m) +
                (henselFactorization_henselIterate π F0 corr (n + 1) -
                  henselFactorization_henselIterate π F0 corr n) := by
          ring
        rw [hsplit, Polynomial.coeff_add]
        exact (IsLocalRing.maximalIdeal R ^ (m + 1)).add_mem hprev hincr

theorem henselFactorization_henselIterate_sub_coeff_mem_span_pow_of_le
    {R : Type*} [CommRing R] {π : R}
    (F0 : R[X]) (corr : ℕ → R[X]) :
    ∀ {m n : ℕ}, m ≤ n → ∀ i : ℕ,
      (henselFactorization_henselIterate π F0 corr n -
          henselFactorization_henselIterate π F0 corr m).coeff i ∈
        Ideal.span ({π} : Set R) ^ (m + 1) := by
  intro m n hmn
  induction n generalizing m with
  | zero =>
      intro i
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      simp only [hm0, zero_add, pow_one, henselFactorization_henselIterate_zero, sub_self,
        Polynomial.coeff_zero, zero_mem]
  | succ n ih =>
      intro i
      by_cases hm : m = n + 1
      · simp only [hm, henselFactorization_henselIterate_succ, map_pow, sub_self,
        Polynomial.coeff_zero, zero_mem]
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hm)
        have hprev := ih hmle i
        have hincr :
            (henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr n).coeff i ∈
              Ideal.span ({π} : Set R) ^ (m + 1) :=
          (Ideal.pow_le_pow_right (Nat.succ_le_succ hmle))
            (henselFactorization_henselIterate_succ_sub_coeff_mem_span_pow
              F0 corr n i)
        have hsplit :
            henselFactorization_henselIterate π F0 corr (n + 1) -
                henselFactorization_henselIterate π F0 corr m =
              (henselFactorization_henselIterate π F0 corr n -
                  henselFactorization_henselIterate π F0 corr m) +
                (henselFactorization_henselIterate π F0 corr (n + 1) -
                  henselFactorization_henselIterate π F0 corr n) := by
          ring
        rw [hsplit, Polynomial.coeff_add]
        exact (Ideal.span ({π} : Set R) ^ (m + 1)).add_mem hprev hincr

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort065

section Src_DotTwoTamePort075

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

def absoluteValueUnitBallSubring
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) : Subring K where
  carrier := {x | v x ≤ 1}; add_mem' := by
    intro x y hx hy
    exact (LubinTate.Valuations.strong_triangle_of_nonarchimedean
      v hnonarch x y).trans (max_le hx hy)
  zero_mem' := by change v 0 ≤ 1; rw [v.map_zero]; exact zero_le_one
  one_mem' := by change v 1 ≤ 1; rw [v.map_one]
  neg_mem' := by
    intro x hx
    change v (-x) ≤ 1
    rw [AbsoluteValue.map_neg]
    exact hx
  mul_mem' := by
    intro x y hx hy
    change v (x * y) ≤ 1
    rw [v.map_mul]
    exact (mul_le_of_le_one_left (v.nonneg y) hx).trans hy

theorem mem_absoluteValueUnitBallSubring_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x : K) :
    x ∈ absoluteValueUnitBallSubring v hnonarch ↔ v x ≤ 1 :=
  Iff.rfl

theorem absoluteValueUnitBallSubring_mem_or_inv_mem
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x : K) :
    x ∈ absoluteValueUnitBallSubring v hnonarch ∨
      x⁻¹ ∈ absoluteValueUnitBallSubring v hnonarch := by
  by_cases hx : v x ≤ 1
  · exact Or.inl ((mem_absoluteValueUnitBallSubring_iff
      v hnonarch x).2 hx)
  · right
    have hx_gt : 1 < v x := lt_of_not_ge hx
    rw [mem_absoluteValueUnitBallSubring_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hx_gt.le

def absoluteValueValuationSubring
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationSubring K :=
  ValuationSubring.ofSubring
    (absoluteValueUnitBallSubring v hnonarch)
    (absoluteValueUnitBallSubring_mem_or_inv_mem v hnonarch)

theorem mem_absoluteValueValuationSubring_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x : K) :
    x ∈ absoluteValueValuationSubring v hnonarch ↔
      v x ≤ 1 := by
  exact (ValuationSubring.mem_ofSubring
    (absoluteValueUnitBallSubring v hnonarch)
    (absoluteValueUnitBallSubring_mem_or_inv_mem v hnonarch) x).trans
    (mem_absoluteValueUnitBallSubring_iff v hnonarch x)

theorem isUnit_iff_abs_eq_one_of_mem_iff_le_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {C : Type*} [SetLike C K] [SubmonoidClass C K]
    (S : C) (hS : ∀ x : K, x ∈ S ↔ v x ≤ 1) (x : S) :
    IsUnit x ↔ v (x : K) = 1 := by
  constructor
  · intro hx
    have hx_inv :=
      (Submonoid.isUnit_iff_and (S := S) (a := x)).mp hx
    have hx_le : v (x : K) ≤ 1 := (hS (x : K)).1 x.property
    have hinv_le : v ((x : K)⁻¹) ≤ 1 :=
      (hS ((x : K)⁻¹)).1 hx_inv.2
    have hmul : v (x : K) * v ((x : K)⁻¹) = 1 := by
      rw [← v.map_mul, mul_inv_cancel₀ hx_inv.1, v.map_one]
    have hge : 1 ≤ v (x : K) := by
      calc
        1 = v (x : K) * v ((x : K)⁻¹) := hmul.symm
        _ ≤ v (x : K) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (v.nonneg (x : K))
        _ = v (x : K) := mul_one _
    exact le_antisymm hx_le hge
  · intro hx
    rw [Submonoid.isUnit_iff_and (S := S) (a := x)]
    constructor
    · intro hx_zero
      have hzero_one : (0 : ℝ) = 1 := by
        rw [hx_zero, v.map_zero] at hx
        exact hx
      exact zero_ne_one hzero_one
    · exact (hS ((x : K)⁻¹)).2 <| by
        rw [map_inv₀, hx, inv_one]

theorem not_isUnit_iff_abs_lt_one_of_mem_iff_le_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {C : Type*} [SetLike C K] [SubmonoidClass C K]
    (S : C) (hS : ∀ x : K, x ∈ S ↔ v x ≤ 1) (x : S) :
    ¬ IsUnit x ↔ v (x : K) < 1 := by
  have hx_le : v (x : K) ≤ 1 := (hS (x : K)).1 x.property
  rw [isUnit_iff_abs_eq_one_of_mem_iff_le_one v S hS]
  exact hx_le.lt_iff_ne.symm

theorem absoluteValueUnitBallSubringAsValuationSubring_isUnit_iff_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    IsUnit x ↔ v (x : K) = 1 :=
  isUnit_iff_abs_eq_one_of_mem_iff_le_one
    v (absoluteValueValuationSubring v hnonarch)
    (mem_absoluteValueValuationSubring_iff v hnonarch) x

theorem absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    x ∈ IsLocalRing.maximalIdeal
        (absoluteValueValuationSubring v hnonarch) ↔
      v (x : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_isUnit_iff_abs_lt_one_of_mem_iff_le_one
    v (absoluteValueValuationSubring v hnonarch)
    (mem_absoluteValueValuationSubring_iff v hnonarch) x

theorem absoluteValueUnitBallSubringAsValuationSubring_residue_eq_zero_iff_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch) x = 0 ↔
      v (x : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,
    absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]

theorem absoluteValueUnitBallSubringAsValuationSubring_residue_ne_zero_iff_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch) x ≠ 0 ↔
      v (x : K) = 1 := by
  have hx_le : v (x : K) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      v hnonarch (x : K)).1 x.property
  rw [ne_eq,
    absoluteValueUnitBallSubringAsValuationSubring_residue_eq_zero_iff_abs_lt_one]
  constructor
  · intro hx
    exact le_antisymm hx_le (not_lt.mp hx)
  · intro hx
    rw [hx]
    exact not_lt_of_ge le_rfl

theorem absoluteValueUnitBallSubring_isIntegrallyClosedIn
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    IsIntegrallyClosedIn (absoluteValueUnitBallSubring v hnonarch) K := by
  let V := absoluteValueValuationSubring v hnonarch
  change IsIntegrallyClosedIn V K
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := V) (K := K)).mp
    inferInstance

theorem comap_absoluteValueUnitBallSubring_eq_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (hvnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hwnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue w)
    (hw_ext : ∀ x : K, w (algebraMap K L x) = v x) :
    (absoluteValueUnitBallSubring w hwnonarch).comap
        (algebraMap K L) =
      absoluteValueUnitBallSubring v hvnonarch := by
  ext x
  change w (algebraMap K L x) ≤ 1 ↔ v x ≤ 1
  rw [hw_ext x]

theorem polynomial_lifts_absoluteValueUnitBallSubring_iff_coeff_mem
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (f : K[X]) :
    f ∈ Polynomial.lifts
        (algebraMap (absoluteValueUnitBallSubring v hnonarch) K) ↔
      ∀ n : ℕ, f.coeff n ∈ absoluteValueUnitBallSubring v hnonarch := by
  rw [Polynomial.lifts_iff_coeff_lifts
    (f := algebraMap (absoluteValueUnitBallSubring v hnonarch) K)]
  constructor
  · intro h n
    rcases h n with ⟨a, ha⟩
    rw [← ha]
    exact a.property
  · intro h n
    exact ⟨⟨f.coeff n, h n⟩, rfl⟩

theorem exists_monic_polynomial_over_absoluteValueUnitBallSubring_of_coeff_mem
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) {f : K[X]}
    (hfmonic : f.Monic)
    (hfcoeff : ∀ n : ℕ, f.coeff n ∈ absoluteValueUnitBallSubring v hnonarch) :
    ∃ F : (absoluteValueUnitBallSubring v hnonarch)[X],
      F.Monic ∧
        F.map (algebraMap (absoluteValueUnitBallSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree := by
  have hlifts :
      f ∈ Polynomial.lifts
        (algebraMap (absoluteValueUnitBallSubring v hnonarch) K) :=
    (polynomial_lifts_absoluteValueUnitBallSubring_iff_coeff_mem
      v hnonarch f).2 hfcoeff
  rcases Polynomial.lifts_and_natDegree_eq_and_monic
      (f := algebraMap (absoluteValueUnitBallSubring v hnonarch) K)
      hlifts hfmonic with
    ⟨F, hmap, hdeg, hmonic⟩
  exact ⟨F, hmonic, hmap, hdeg⟩

theorem exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (f : K[X])
    (hfcoeff : ∀ n : ℕ, v (f.coeff n) ≤ 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      F.map (algebraMap
          (absoluteValueValuationSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree ∧
          ∀ n : ℕ, v (F.coeff n : K) = v (f.coeff n) := by
  let V := absoluteValueValuationSubring v hnonarch
  have hlifts : f ∈ Polynomial.lifts (algebraMap V K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact
      ⟨⟨f.coeff n,
          (mem_absoluteValueValuationSubring_iff
            v hnonarch (f.coeff n)).2 (hfcoeff n)⟩,
        by simp [V]⟩
  rcases Polynomial.exists_degree_eq_of_mem_lifts hlifts with
    ⟨F, hmap, hdegree⟩
  refine ⟨F, hmap, Polynomial.natDegree_eq_of_degree_eq hdegree, ?_⟩
  intro n
  have hcoeff :
      (F.coeff n : K) = f.coeff n := by
    have h := congrArg (fun P : K[X] => P.coeff n) hmap
    simpa [Polynomial.coeff_map, V] using h
  rw [hcoeff]

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort075
