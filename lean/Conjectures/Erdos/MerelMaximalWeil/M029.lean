import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M016
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021

section Src_DotTwoGroupLikePort04

section

namespace AbelianVarieties.NOSProofs.HopfFaithfullyFlatBaseChange

open scoped TensorProduct

universe u v

open AbelianVarieties.NOSProofs.SubalgebraTensorQuotients

namespace TensorBaseChange
open TensorTorsor

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (K' K : Subalgebra k H) [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H]
variable (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

noncomputable abbrev inclKH : ↥K →ₐ[↥K'] H := IsScalarTower.toAlgHom (↥K') (↥K) H

noncomputable abbrev idIncl : H ⊗[↥K'] ↥K →ₐ[↥K'] H ⊗[↥K'] H :=
  Algebra.TensorProduct.map (AlgHom.id (↥K') H) (inclKH K' K)

noncomputable abbrev Kbar : Subalgebra k (Q K') := K.map (π K')

noncomputable abbrev ιbar : H ⊗[k] ↥(Kbar K' K) →ₐ[k] C K' :=
  Algebra.TensorProduct.map (AlgHom.id k H) (Kbar K' K).val

omit [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H] in
theorem ιbar_injective : Function.Injective (ιbar K' K) := by
  have : Function.Injective ((Kbar K' K).val.toLinearMap.lTensor H) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  intro x y hxy
  exact this (by exact hxy)

noncomputable def c : H ⊗[↥K'] ↥K →ₐ[k] C K' :=
  ((β K' hΔ').restrictScalars k).comp ((idIncl K' K).restrictScalars k)

theorem c_tmul (h : H) (a : ↥K) : c K' K hΔ' (h ⊗ₜ[↥K'] a) = (h ⊗ₜ[k] (1 : Q K')) * θ K'
    (Coalgebra.comul (R := k) (a : H)) := by
  simp only [c, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  exact β_tmul K' hΔ' h _

omit [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H] in
theorem θ_mem_range_of_mem_span (t : H ⊗[k] H)
    (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    θ K' t ∈ (ιbar K' K).range := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    refine ⟨x ⊗ₜ[k] ⟨π K' y, Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
    rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
  | smul r t _ ht => rw [map_smul]; exact Subalgebra.smul_mem _ ht r

include hΔ in
theorem range_c_le : (c K' K hΔ').range ≤ (ιbar K' K).range := by
  rintro _ ⟨t, rfl⟩
  change c K' K hΔ' t ∈ _
  induction t using TensorProduct.inductionOn with
  | tmul h a =>
    rw [c_tmul]
    have hθ : θ K' (Coalgebra.comul (R := k) (a : H)) ∈ (ιbar K' K).range :=
      θ_mem_range_of_mem_span K' K _ (hΔ a a.2)
    have h1 : (h ⊗ₜ[k] (1 : Q K')) ∈ (ιbar K' K).range := ⟨h ⊗ₜ[k] 1, rfl⟩
    exact mul_mem h1 hθ
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

include hΔ in
theorem le_range_c : (ιbar K' K).range ≤ (c K' K hΔ').range := by
  rw [Algebra.TensorProduct.map_range]
  apply sup_le
  · rintro _ ⟨h, rfl⟩
    refine ⟨h ⊗ₜ[↥K'] 1, ?_⟩
    change c K' K hΔ' (h ⊗ₜ[↥K'] 1) = h ⊗ₜ[k] (1 : Q K')
    rw [c_tmul, Subalgebra.coe_one, Bialgebra.comul_one, show (1 : H ⊗[k] H) = (1 : H) ⊗ₜ[k] (1 : H)
      from rfl,
      θ_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  · rintro _ ⟨⟨_, ha⟩, rfl⟩
    obtain ⟨a, haK, rfl⟩ := Subalgebra.mem_map.mp ha
    have key' : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
        ∃ s : H ⊗[↥K'] ↥K, (idIncl K' K) s = mapK K' ((HopfAlgebra.antipode k).rTensor H t) := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨x, hx, y, hy, rfl⟩ := ht
        exact ⟨(HopfAlgebra.antipode k x) ⊗ₜ[↥K'] ⟨y, hy⟩, rfl⟩
      | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
      | add s t _ _ hs ht =>
        obtain ⟨s₁, hs₁⟩ := hs; obtain ⟨t₁, ht₁⟩ := ht
        exact ⟨s₁ + t₁, by rw [map_add, map_add, map_add, hs₁, ht₁]⟩
      | smul r t _ ht =>
        obtain ⟨t₁, ht₁⟩ := ht
        refine ⟨algebraMap k (↥K') r • t₁, ?_⟩
        rw [map_smul, ht₁, map_smul, algebraMap_smul, map_smul]
    obtain ⟨s, hs⟩ := key' _ (hΔ a haK)
    refine ⟨s, ?_⟩
    change (β K' hΔ') ((idIncl K' K) s) = (1 : H) ⊗ₜ[k] π K' a
    rw [hs, ← ψ₀_apply, β_ψ₀]

include hΔ in
theorem range_c_eq : (c K' K hΔ').range = (ιbar K' K).range :=
  le_antisymm (range_c_le K' K hΔ' hΔ) (le_range_c K' K hΔ' hΔ)

theorem nontrivial_Q : Nontrivial (Q K') := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  have h1 : J K' = ⊤ := Ideal.Quotient.zero_eq_one_iff.mp h01
  revert h1
  intro h1
  have hε : ∀ x ∈ J K', Coalgebra.counit (R := k) x = 0 := by
    intro x hx
    rw [J] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx.2
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, Bialgebra.counit_mul, hx, mul_zero]
  have := hε 1 ((Ideal.eq_top_iff_one _).mp h1)
  rw [Bialgebra.counit_one] at this
  exact one_ne_zero this

noncomputable def e₂ [Module.Flat (↥K') H] : (H ⊗[↥K'] ↥K) ≃ₐ[k] (H ⊗[k] ↥(Kbar K' K)) :=
  have hinj : Function.Injective (c K' K hΔ') := by
    have h1 : Function.Injective (idIncl K' K) := by
      have : Function.Injective ((inclKH K' K).toLinearMap.lTensor H) :=
        Module.Flat.lTensor_preserves_injective_linearMap _ (fun x y h => Subtype.ext h)
      intro x y hxy
      exact this (by exact hxy)
    intro x y hxy
    exact h1 ((βEquiv K' hΔ').injective hxy)
  (AlgEquiv.ofInjective (c K' K hΔ') hinj).trans
    ((Subalgebra.equivOfEq _ _ (range_c_eq K' K hΔ' hΔ)).trans
      (AlgEquiv.ofInjective (ιbar K' K) (ιbar_injective K' K)).symm)

theorem ιbar_e₂ [Module.Flat (↥K') H] (s : H ⊗[↥K'] ↥K) :
    ιbar K' K (e₂ K' K hΔ' hΔ s) = c K' K hΔ' s := by
  simp only [e₂, AlgEquiv.trans_apply]
  have h1 : ∀ y : ↥((ιbar K' K).range), ιbar K' K ((AlgEquiv.ofInjective (ιbar K' K) (ιbar_injective
    K' K)).symm y) = y := by
    intro y
    have := AlgEquiv.ofInjective_apply (ιbar K' K) (ιbar_injective K' K) ((AlgEquiv.ofInjective
      (ιbar K' K) (ιbar_injective K' K)).symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [h1]
  rfl

theorem idIncl_eq [Module.Flat (↥K') H] :
    (idIncl K' K).toRingHom = ((βEquiv K' hΔ').symm.toRingEquiv.toRingHom.comp (ιbar K'
      K).toRingHom).comp
      (e₂ K' K hΔ' hΔ).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro s
  change idIncl K' K s = (βEquiv K' hΔ').symm (ιbar K' K (e₂ K' K hΔ' hΔ s))
  rw [ιbar_e₂, AlgEquiv.eq_symm_apply]
  rfl

theorem respectsIso_left {R S T : Type v} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (e :
    S ≃+* T)
    (hf : f.FaithfullyFlat) : (e.toRingHom.comp f).FaithfullyFlat :=
  RingHom.FaithfullyFlat.respectsIso.1 f e hf

theorem respectsIso_right {R S T : Type v} [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (e :
    R ≃+* S)
    (hf : f.FaithfullyFlat) : (f.comp e.toRingHom).FaithfullyFlat :=
  RingHom.FaithfullyFlat.respectsIso.2 f e hf

set_option synthInstance.maxHeartbeats 120000 in
theorem ff_map_val_id (L : Subalgebra k (Q K')) [Module.Free ↥L (Q K')] :
    (Algebra.TensorProduct.map L.val (AlgHom.id k H) : ↥L ⊗[k] H →ₐ[k] Q K' ⊗[k]
      H).toRingHom.FaithfullyFlat := by
  have : Nontrivial (Q K') := nontrivial_Q K'
  have : Module.FaithfullyFlat (↥L) (Q K') := inferInstance
  have : Module.FaithfullyFlat (↥L ⊗[k] H) ((↥L ⊗[k] H) ⊗[↥L] Q K') := inferInstance
  have h1 : (algebraMap (↥L ⊗[k] H) ((↥L ⊗[k] H) ⊗[↥L] Q K')).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  let e : ((↥L ⊗[k] H) ⊗[↥L] Q K') ≃ₐ[↥L] (Q K' ⊗[k] H) :=
    (Algebra.TensorProduct.comm (↥L) (↥L ⊗[k] H) (Q K')).trans
      (Algebra.TensorProduct.cancelBaseChange k (↥L) (↥L) (Q K') H)
  have h2 := respectsIso_left _ e.toRingEquiv h1
  convert h2 using 1
  apply RingHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a h =>
    change (a : Q K') ⊗ₜ[k] h = e ((a ⊗ₜ[k] h) ⊗ₜ[↥L] (1 : Q K'))
    simp only [e]
    erw [Algebra.TensorProduct.cancelBaseChange_tmul]
    rw [Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H] in
theorem ff_ιbar [Module.Free ↥(Kbar K' K) (Q K')] : (ιbar K' K).toRingHom.FaithfullyFlat := by
  have h := ff_map_val_id K' (Kbar K' K)
  have h2 := respectsIso_right _ (Algebra.TensorProduct.comm k H ↥(Kbar K' K)).toRingEquiv
    (respectsIso_left _ (Algebra.TensorProduct.comm k (Q K') H).toRingEquiv h)
  convert h2 using 1
  apply RingHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul h a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

include hΔ' hΔ in
theorem ff_idIncl [Module.Flat (↥K') H] [Module.Free ↥(Kbar K' K) (Q K')] :
    (idIncl K' K).toRingHom.FaithfullyFlat := by
  rw [idIncl_eq K' K hΔ' hΔ]
  exact respectsIso_right _ _ (respectsIso_left _ _ (ff_ιbar K' K))

include hΔ' hΔ in
theorem ff_inclId [Module.Flat (↥K') H] [Module.Free ↥(Kbar K' K) (Q K')] :
    (Algebra.TensorProduct.map (inclKH K' K) (AlgHom.id (↥K') H)).toRingHom.FaithfullyFlat := by
  have h := ff_idIncl K' K hΔ' hΔ
  have h2 := respectsIso_right _ (Algebra.TensorProduct.comm (↥K') (↥K) H).toRingEquiv
    (respectsIso_left _ (Algebra.TensorProduct.comm (↥K') H H).toRingEquiv h)
  convert h2 using 1
  apply RingHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a h => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorBaseChange

end HopfFaithfullyFlatBaseChange
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HopfFaithfullyFlatBaseChange
open scoped TensorProduct
universe u v
open AbelianVarieties.NOSProofs.SubalgebraTensorQuotients
open TensorTorsor TensorBaseChange in
theorem HopfAlgebra.faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' K : Subalgebra k H) [Algebra ↥K' ↥K] [IsScalarTower ↥K' ↥K H]
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    [Module.Flat ↥K' H]
    (Hb : Type v) [CommRing Hb] [Algebra k Hb] (π : H →ₐ[k] Hb) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0})
    [Module.Free ↥(K.map π) Hb] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K'
      H)).toRingHom.FaithfullyFlat := by
  classical
  have hJ : J K' = RingHom.ker π := by rw [hker]; rfl
  let e : Q K' ≃ₐ[k] Hb :=
    (Ideal.quotientEquivAlgOfEq k hJ).trans (Ideal.quotientKerAlgEquivOfSurjective hπ)
  have he : ∀ x : H, e (TensorTorsor.π K' x) = π x := by
    intro x
    change (Ideal.quotientKerAlgEquivOfSurjective hπ) ((Ideal.quotientEquivAlgOfEq k hJ)
      (Ideal.Quotient.mkₐ k (J K') x)) = π x
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]
    exact Ideal.quotientKerAlgEquivOfSurjective_apply hπ x
  have hmap : (Kbar K' K).map e.toAlgHom = K.map π := by
    rw [Kbar, Subalgebra.map_map]
    congr 1
  let eK : ↥(Kbar K' K) ≃ₐ[k] ↥(K.map π) :=
    ((Kbar K' K).equivMapOfInjective e.toAlgHom e.injective).trans (Subalgebra.equivOfEq _ _ hmap)
  have heK : ∀ a : ↥(Kbar K' K), ((eK a : ↥(K.map π)) : Hb) = e (a : Q K') := fun a => rfl
  have heK' : ∀ b : ↥(K.map π), ((eK.symm b : ↥(Kbar K' K)) : Q K') = e.symm (b : Hb) := by
    intro b
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, ← heK, AlgEquiv.apply_symm_apply]
  have : Module.Free ↥(Kbar K' K) (Q K') := by
    let σ : ↥(K.map π) →+* ↥(Kbar K' K) := eK.symm.toRingEquiv.toRingHom
    let σ' : ↥(Kbar K' K) →+* ↥(K.map π) := eK.toRingEquiv.toRingHom
    have : RingHomInvPair σ σ' := RingHomInvPair.of_ringEquiv eK.symm.toRingEquiv
    have : RingHomInvPair σ' σ := RingHomInvPair.of_ringEquiv eK.toRingEquiv
    let f : Hb ≃ₛₗ[σ] Q K' :=
      { e.symm.toLinearEquiv.toAddEquiv with
        map_smul' := fun b x => by
          change e.symm ((b : Hb) * x) = (eK.symm b : Q K') * e.symm x
          rw [map_mul, heK'] }
    exact Module.Free.of_equiv f
  exact ff_inclId K' K hΔ' hΔ
end
end

section

namespace AbelianVarieties.NOSProofs.HopfFaithfulFlatness

open scoped TensorProduct

universe u v w

namespace SpectrumSurjectivity

variable {k : Type u} [Field k]

theorem isOpen_range_comap (K : Type v) [CommRing K] [Algebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [Algebra k H] [Algebra.FiniteType k H] [Algebra K H] [IsScalarTower k
      K H]
    [Module.Flat K H] : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap K H))) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing k K
  have : Algebra.FiniteType K H := Algebra.FiniteType.of_restrictScalars_finiteType k K H
  have : Algebra.FinitePresentation K H := (Algebra.FinitePresentation.of_finiteType (R := K) (A :=
    H)).mp inferInstance
  have : Algebra.HasGoingDown K H := Algebra.HasGoingDown.of_flat
  exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := K) (S :=
    H)).isOpen_range

theorem algHom_eq_of_ker_eq {A : Type*} [CommRing A] [Algebra k A] (z z' : A →ₐ[k] k)
    (h : RingHom.ker z = RingHom.ker z') : z = z' := by
  apply AlgHom.ext
  intro x
  have hx : x - algebraMap k A (z x) ∈ RingHom.ker z := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [h, RingHom.mem_ker, map_sub, AlgHom.commutes] at hx
  exact (sub_eq_zero.mp hx).symm

theorem exists_algHom_of_finiteType [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Nontrivial A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  have : M.IsMaximal := hM
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k (A ⧸ M) := inferInstance
  have : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  have : Algebra.IsIntegral k (A ⧸ M) := Algebra.IsIntegral.of_finite k (A ⧸ M)
  have hbij : Function.Bijective (algebraMap k (A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : (A ⧸ M) ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ M)) hbij).symm
  exact ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ k M)⟩

theorem mem_range_comap_iff_exists_lift [IsAlgClosed k] (K : Type v) [CommRing K] [Algebra k K]
    (H : Type w) [CommRing H] [Algebra k H] [Algebra.FiniteType k H] [Algebra K H] [IsScalarTower k
      K H]
    (z : K →ₐ[k] k) :
    (⟨RingHom.ker z.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum K) ∈
        Set.range (PrimeSpectrum.comap (algebraMap K H)) ↔
      ∃ y : H →ₐ[k] k, y.comp (IsScalarTower.toAlgHom k K H) = z := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    have : M.IsMaximal := hM
    have : Nontrivial (H ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM.ne_top
    obtain ⟨y₀⟩ := exists_algHom_of_finiteType (k := k) (A := H ⧸ M)
    refine ⟨y₀.comp (Ideal.Quotient.mkₐ k M), ?_⟩
    have hzmax : (RingHom.ker z.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective z.toRingHom (fun c => ⟨algebraMap k K c, AlgHom.commutes z
        c⟩)
    symm
    apply algHom_eq_of_ker_eq
    apply hzmax.eq_of_le (RingHom.ker_ne_top _)
    intro x hx
    have hPx : (algebraMap K H x) ∈ P.asIdeal := by
      have := congrArg (fun Q : PrimeSpectrum K => x ∈ Q.asIdeal) hP
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, eq_iff_iff] at this
      exact this.mpr hx
    rw [RingHom.mem_ker]
    change y₀ (Ideal.Quotient.mk M (algebraMap K H x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hPM hPx), map_zero]
  · rintro ⟨y, rfl⟩
    refine ⟨⟨RingHom.ker y.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
    ext x
    rfl

theorem faithfullyFlat_of_range_eq_univ (K : Type v) [CommRing K] (H : Type w) [CommRing H] [Algebra
    K H]
    [Module.Flat K H] (h : Set.range (PrimeSpectrum.comap (algebraMap K H)) = Set.univ) :
    Module.FaithfullyFlat K H :=
  Module.FaithfullyFlat.of_comap_surjective (Set.range_eq_univ.mp h)

end SpectrumSurjectivity

namespace SpectrumSurjectivity

variable {k : Type u} [Field k]

section Points
variable (K : Type v) [CommRing K] [HopfAlgebra k K]

noncomputable abbrev antipodeAlgHom : K →ₐ[k] K := HopfAlgebra.antipodeAlgHom k K

theorem antipodeAlgHom_apply (a : K) : antipodeAlgHom (k := k) K a = HopfAlgebra.antipode k a := rfl

theorem antipodeAlgHom_bijective : Function.Bijective (antipodeAlgHom (k := k) K) :=
  Function.Involutive.bijective (fun a => HopfAlgebra.antipode_antipode (R := k) a)

noncomputable def transl (g : K →ₐ[k] k) : K →ₐ[k] K :=
  (Algebra.TensorProduct.lid k K).toAlgHom.comp
    ((Algebra.TensorProduct.map g (AlgHom.id k K)).comp (Bialgebra.comulAlgHom k K))

theorem transl_spec (g : K →ₐ[k] k) (h : K) :
    transl K g h = Algebra.TensorProduct.lid k K (Algebra.TensorProduct.map g (AlgHom.id k K)
      (Coalgebra.comul h)) :=
  rfl

variable {K}
variable {A : Type w} [CommRing A] [Algebra k A]

theorem comp_transl (g : K →ₐ[k] k) (x : K →ₐ[k] A) :
    x.comp (transl K g) = WithConv.ofConv (WithConv.toConv ((Algebra.ofId k A).comp g) *
      WithConv.toConv x) := by
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_apply,
    transl_spec]
  induction (Coalgebra.comul (R := k) c) using TensorProduct.inductionOn with
  | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
        Algebra.TensorProduct.lift_tmul,
        map_smul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.smul_def]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]

theorem comp_antipode_mul_self (x : K →ₐ[k] A) :
    WithConv.toConv (x.comp (antipodeAlgHom K)) * WithConv.toConv x = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.convOne_apply]
  have h : ∀ t : K ⊗[k] K, Algebra.TensorProduct.lift (x.comp (antipodeAlgHom K)) x (fun _ _ =>
    Commute.all _ _) t
      = x (LinearMap.mul' k K (LinearMap.rTensor K (HopfAlgebra.antipode k (A := K)) t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        AlgHom.comp_apply, antipodeAlgHom_apply, map_mul]
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]
  rw [h, HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes]

theorem mul_comp_antipode_self (x : K →ₐ[k] A) :
    WithConv.toConv x * WithConv.toConv (x.comp (antipodeAlgHom K)) = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.convOne_apply]
  have h : ∀ t : K ⊗[k] K, Algebra.TensorProduct.lift x (x.comp (antipodeAlgHom K)) (fun _ _ =>
    Commute.all _ _) t
      = x (LinearMap.mul' k K (LinearMap.lTensor K (HopfAlgebra.antipode k (A := K)) t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        AlgHom.comp_apply, antipodeAlgHom_apply, map_mul]
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]
  rw [h, HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes]

def pt (z : K →ₐ[k] k) : PrimeSpectrum K := ⟨RingHom.ker z.toRingHom, RingHom.ker_isPrime _⟩

theorem pt_isMaximal (z : K →ₐ[k] k) : (pt z).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective z.toRingHom (fun c => ⟨algebraMap k K c, AlgHom.commutes z c⟩)

theorem comap_pt (β : K →ₐ[k] K) (z : K →ₐ[k] k) :
    PrimeSpectrum.comap β.toRingHom (pt z) = pt (z.comp β) := by
  ext x
  rfl

end Points

theorem exists_pt_eq [IsAlgClosed k] (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType
    k K]
    (Q : PrimeSpectrum K) (hQ : Q.asIdeal.IsMaximal) : ∃ z : K →ₐ[k] k, pt z = Q := by
  have : Q.asIdeal.IsMaximal := hQ
  have : Nontrivial (K ⧸ Q.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  obtain ⟨y⟩ := exists_algHom_of_finiteType (k := k) (A := K ⧸ Q.asIdeal)
  refine ⟨y.comp (Ideal.Quotient.mkₐ k Q.asIdeal), ?_⟩
  apply PrimeSpectrum.ext
  change RingHom.ker _ = Q.asIdeal
  symm
  apply hQ.eq_of_le (RingHom.ker_ne_top _)
  intro x hx
  rw [RingHom.mem_ker]
  change y (Ideal.Quotient.mk Q.asIdeal x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem exists_isMaximal_mem (K : Type v) [CommRing K] [IsJacobsonRing K] (W : Set (PrimeSpectrum
    K))
    (hW : IsOpen W) (hne : W.Nonempty) : ∃ P ∈ W, P.asIdeal.IsMaximal := by
  have h := JacobsonSpace.closure_inter_closedPoints_eq_closure (X := PrimeSpectrum K)
    hW.isLocallyClosed
  have hne' : (W ∩ closedPoints (PrimeSpectrum K)).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, closure_empty] at h
    exact hne.ne_empty (Set.eq_empty_of_subset_empty (h ▸ subset_closure))
  obtain ⟨P, hPW, hPc⟩ := hne'
  exact ⟨P, hPW, (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mp (mem_closedPoints_iff.mp
    hPc)⟩

theorem main [IsAlgClosed k]
    (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra K H] [IsScalarTower k K H] (hinj : Function.Injective (algebraMap K H))
    (hcomul : ∀ x : K, Coalgebra.comul (R := k) (algebraMap K H x) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap (IsScalarTower.toAlgHom k K
        H).toLinearMap
        (Coalgebra.comul (R := k) x))
    (hcounit : ∀ x : K, Coalgebra.counit (R := k) (algebraMap K H x) = Coalgebra.counit (R := k) x)
    [Module.Flat K H] :
    Module.FaithfullyFlat K H := by
  classical
  let ι : K →ₐ[k] H := IsScalarTower.toAlgHom k K H
  let ιb : K →ₐc[k] H :=
    BialgHom.mk
      { toLinearMap := ι.toLinearMap
        counit_comp := by ext x; exact hcounit x
        map_comp_comul := by ext x; exact (hcomul x).symm }
      (map_one ι) (map_mul ι)
  have hιb : ((ιb : K →ₐc[k] H) : K →ₐ[k] H) = ι := rfl
  let Lifts : (K →ₐ[k] k) → Prop := fun z => ∃ y : H →ₐ[k] k, y.comp ι = z
  have lifts_mul : ∀ z z', Lifts z → Lifts z' →
      Lifts (WithConv.ofConv (WithConv.toConv z * WithConv.toConv z')) := by
    rintro z z' ⟨y, rfl⟩ ⟨y', rfl⟩
    refine ⟨WithConv.ofConv (WithConv.toConv y * WithConv.toConv y'), ?_⟩
    rw [← hιb]
    exact AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv y) (WithConv.toConv y') ιb
  let U : Set (PrimeSpectrum K) := Set.range (PrimeSpectrum.comap (algebraMap K H))
  have hUopen : IsOpen U := isOpen_range_comap (k := k) K H
  have hUdense : Dense U := by
    have : DenseRange (PrimeSpectrum.comap (algebraMap K H)) :=
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
        (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    exact this
  have hU_iff : ∀ z : K →ₐ[k] k, pt z ∈ U ↔ Lifts z := fun z => mem_range_comap_iff_exists_lift K H
    z
  have : IsJacobsonRing K := isJacobsonRing_of_finiteType (A := k) (B := K)
  obtain ⟨hbij, -, -⟩ :=
    HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq (k := k) (H := K)
      (transl K) (fun g h => rfl)
  have key : ∀ z : K →ₐ[k] k, Lifts z := by
    intro z
    let β : K →ₐ[k] K := (antipodeAlgHom K).comp (transl K z)
    let V : Set (PrimeSpectrum K) := (PrimeSpectrum.comap β.toRingHom) ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage (PrimeSpectrum.continuous_comap β.toRingHom)
    have hβpt : ∀ x : K →ₐ[k] k, PrimeSpectrum.comap β.toRingHom (pt x) =
        pt (WithConv.ofConv (WithConv.toConv z * WithConv.toConv (x.comp (antipodeAlgHom K)))) := by
      intro x
      rw [comap_pt]
      congr 1
      change (x.comp (antipodeAlgHom K)).comp (transl K z) = _
      rw [comp_transl]
      congr 2
    have hzV : pt z ∈ V := by
      change PrimeSpectrum.comap β.toRingHom (pt z) ∈ U
      rw [hβpt, mul_comp_antipode_self, hU_iff]
      refine ⟨WithConv.ofConv 1, ?_⟩
      apply AlgHom.ext
      intro c
      rw [AlgHom.comp_apply, AlgHom.convOne_apply, AlgHom.convOne_apply]
      exact congrArg _ (hcounit c)
    obtain ⟨P, ⟨hPV, hPU⟩, hPmax⟩ :=
      exists_isMaximal_mem K (V ∩ U) (hVopen.inter hUopen) (hUdense.inter_open_nonempty V hVopen ⟨_,
        hzV⟩)
    obtain ⟨x, rfl⟩ := exists_pt_eq (k := k) K P hPmax
    have hx : Lifts x := (hU_iff x).mp hPU
    have hw : Lifts (WithConv.ofConv (WithConv.toConv z * WithConv.toConv (x.comp (antipodeAlgHom
      K)))) := by
      rw [← hU_iff, ← hβpt]
      exact hPV
    have := lifts_mul _ _ hw hx
    rwa [WithConv.toConv_ofConv, mul_assoc, comp_antipode_mul_self, mul_one, WithConv.ofConv_toConv]
      at this
  have hU : U = Set.univ := by
    apply PrimeSpectrum.eq_univ_of_isOpen_of_nonempty_of_forall_isMaximal U hUopen
    · obtain ⟨y⟩ : Nonempty (K →ₐ[k] k) := by
        have : Nontrivial K := nontrivial_of_ne 1 0 (fun h10 => by
          have := congrArg (Coalgebra.counit (R := k) (A := K)) h10
          rw [Bialgebra.counit_one, map_zero] at this
          exact one_ne_zero this)
        exact exists_algHom_of_finiteType
      exact ⟨pt y, (hU_iff y).mpr (key y)⟩
    · intro P Q _ hQ _
      obtain ⟨z, rfl⟩ := exists_pt_eq (k := k) K Q hQ
      exact (hU_iff z).mpr (key z)
  exact faithfullyFlat_of_range_eq_univ K H hU

end SpectrumSurjectivity

end HopfFaithfulFlatness
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HopfFaithfulFlatness
open scoped TensorProduct
universe u v w
theorem HopfAlgebra.faithfullyFlat_of_flat_of_injective_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra K H] [IsScalarTower k K H] (hinj : Function.Injective (algebraMap K H))
    (hcomul : ∀ x : K, Coalgebra.comul (R := k) (algebraMap K H x) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap (IsScalarTower.toAlgHom k K
        H).toLinearMap
        (Coalgebra.comul (R := k) x))
    (hcounit : ∀ x : K, Coalgebra.counit (R := k) (algebraMap K H x) = Coalgebra.counit (R := k) x)
    [Module.Flat K H] :
    Module.FaithfullyFlat K H :=
  SpectrumSurjectivity.main K H hinj hcomul hcounit
end
end

section

namespace AbelianVarieties.NOSProofs.NilpotentHopfFreeness

open AbelianVarieties.NOSProofs.SubalgebraTensorQuotients

open scoped TensorProduct

universe u v

namespace NilpotentAugmentation

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (K : Subalgebra k H)

abbrev augK : Ideal ↥K := RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val)

abbrev JH : Ideal H := Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}

theorem mem_augK_iff (x : ↥K) : x ∈ augK K ↔ Coalgebra.counit (R := k) (x : H) = 0 := by
  rw [RingHom.mem_ker]; rfl

theorem JH_eq_map : JH K = Ideal.map (algebraMap ↥K H) (augK K) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨hxK, hx⟩
    exact Ideal.mem_map_of_mem (algebraMap ↥K H) ((mem_augK_iff K ⟨x, hxK⟩).mpr hx)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact Ideal.subset_span ⟨x.2, (mem_augK_iff K x).mp hx⟩

theorem restrictScalars_JH : (JH K).restrictScalars ↥K = augK K • (⊤ : Submodule ↥K H) := by
  rw [Ideal.smul_top_eq_map, ← JH_eq_map]

theorem JH_pow_eq_bot (hnil : IsNilpotent (augK K)) : ∃ n : ℕ, JH K ^ n = ⊥ := by
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  rw [JH_eq_map, ← Ideal.map_pow, hn, Submodule.zero_eq_bot, Ideal.map_bot]

theorem mk_coe_eq (x : ↥K) :
    Ideal.Quotient.mk (JH K) (x : H) = algebraMap k (H ⧸ JH K) (Coalgebra.counit (R := k) (x : H))
      :=
  TensorTorsor.π_eq_algebraMap_counit_of_mem K x.property

theorem coe_smul_quot (x : ↥K) (q : H ⧸ JH K) : x • q = Coalgebra.counit (R := k) (x : H) • q := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1
  exact mk_coe_eq K x

theorem eq_top_of_le_sup_smul {I : Ideal ↥K} (hI : IsNilpotent I) (N : Submodule ↥K H)
    (h : (⊤ : Submodule ↥K H) ≤ N ⊔ I • ⊤) : N = ⊤ := by
  have key : ∀ m : ℕ, (⊤ : Submodule ↥K H) ≤ N ⊔ I ^ m • ⊤ := by
    intro m
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact le_sup_right
    | succ m ih =>
        have h1 : I • (⊤ : Submodule ↥K H) ≤ N ⊔ I ^ (m + 1) • ⊤ := by
          calc I • (⊤ : Submodule ↥K H) ≤ I • (N ⊔ I ^ m • ⊤) := Submodule.smul_mono le_rfl ih
            _ = I • N ⊔ I ^ (m + 1) • ⊤ := by rw [Submodule.smul_sup, ← Submodule.mul_smul,
              pow_succ']
            _ ≤ N ⊔ I ^ (m + 1) • ⊤ := sup_le_sup_right Submodule.smul_le_right _
        exact h.trans (sup_le le_sup_left h1)
  obtain ⟨n, hn⟩ := hI
  have := key n
  rw [hn, Submodule.zero_eq_bot, Submodule.bot_smul, sup_bot_eq] at this
  exact eq_top_iff.mpr this

section Core

variable {ι : Type*} (e : ι → H)

noncomputable abbrev Λ : (ι →₀ ↥K) →ₗ[↥K] H := Finsupp.linearCombination ↥K e

theorem range_Λ_eq_top (hnil : IsNilpotent (augK K)) (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) : LinearMap.range (Λ K e) = ⊤ := by
  classical
  apply eq_top_of_le_sup_smul K hnil
  rintro h -
  let q : H →ₐ[k] H ⧸ JH K := Ideal.Quotient.mkₐ k (JH K)
  have hq : ∀ y, q y = Ideal.Quotient.mk (JH K) y := fun _ => rfl
  set c := b.repr (q h) with hc
  set h₀ : H := c.sum fun i a => a • e i with hh₀
  have hq₀ : q h₀ = q h := by
    rw [hh₀, map_finsuppSum]
    conv_rhs => rw [← b.linearCombination_repr (q h), Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_smul, hq, he]
  have hdiff : h - h₀ ∈ (JH K).restrictScalars ↥K := by
    change h - h₀ ∈ JH K
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hq, map_sub, hq₀, sub_self]
  have hh₀N : h₀ ∈ LinearMap.range (Λ K e) := by
    refine ⟨c.mapRange (algebraMap k ↥K) (map_zero _), ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
    · rw [hh₀]; exact Finsupp.sum_congr fun i _ => algebraMap_smul (↥K) (c i) (e i)
    · intro i; exact zero_smul _ _
  rw [restrictScalars_JH] at hdiff
  have : h = h₀ + (h - h₀) := by ring
  rw [this]
  exact Submodule.add_mem_sup hh₀N hdiff

noncomputable abbrev Λ' : (ι →₀ H) →ₗ[H] (H ⊗[↥K] H) :=
  Finsupp.linearCombination H (fun i => (1 : H) ⊗ₜ[↥K] e i)

theorem Λ'_surjective (hΛ : LinearMap.range (Λ K e) = ⊤) : Function.Surjective (Λ' K e) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul h h' =>
      have hh' : h' ∈ LinearMap.range (Λ K e) := by rw [hΛ]; exact Submodule.mem_top
      obtain ⟨a, rfl⟩ := hh'
      have : h ⊗ₜ[↥K] (Λ K e a) = h • ((1 : H) ⊗ₜ[↥K] (Λ K e a)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      refine Submodule.smul_mem _ h ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← TensorProduct.smul_tmul]
      have : ((a i) • (1 : H)) ⊗ₜ[↥K] e i = (algebraMap ↥K H (a i)) • ((1 : H) ⊗ₜ[↥K] e i) := by
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨Finsupp.single i 1, by rw
        [Finsupp.linearCombination_single, one_smul]⟩)

theorem mk_smul (x : ↥K) (h : H) :
    Ideal.Quotient.mk (JH K) (x • h) = Coalgebra.counit (R := k) (x : H) • Ideal.Quotient.mk (JH K)
      h := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  exact mk_coe_eq K x

noncomputable def θ : H ⊗[↥K] H →ₗ[↥K] (H ⧸ JH K) ⊗[k] (H ⧸ JH K) :=
  TensorProduct.lift
    (LinearMap.mk₂ ↥K (fun h h' => Ideal.Quotient.mk (JH K) h ⊗ₜ[k] Ideal.Quotient.mk (JH K) h')
      (fun h₁ h₂ h' => by simp only [map_add, TensorProduct.add_tmul])
      (fun x h h' => by
        rw [mk_smul, ← coe_smul_quot]
        exact (TensorProduct.smul_tmul' x _ _).symm)
      (fun h h₁ h₂ => by simp only [map_add, TensorProduct.tmul_add])
      (fun x h h' => by
        rw [mk_smul, TensorProduct.tmul_smul]
        refine ((TensorProduct.smul_tmul' x _ _).trans ?_).symm
        rw [coe_smul_quot, TensorProduct.smul_tmul']))

theorem θ_tmul (h h' : H) :
    θ K (h ⊗ₜ[↥K] h') = Ideal.Quotient.mk (JH K) h ⊗ₜ[k] Ideal.Quotient.mk (JH K) h' :=
  TensorProduct.lift.tmul _ _

theorem apply_mem_JH_of_Λ'_eq_zero (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) (m : ι →₀ H) (hm : Λ' K e m = 0) (i : ι) :
    m i ∈ JH K := by
  classical
  let Φ : (H ⧸ JH K) ⊗[k] (H ⧸ JH K) ≃ₗ[k] (ι →₀ H ⧸ JH K) :=
    (TensorProduct.congr (LinearEquiv.refl k _) b.repr).trans (TensorProduct.finsuppScalarRight k k
      (H ⧸ JH K) ι)
  have hΦ : ∀ (q : H ⧸ JH K) (j : ι), Φ (q ⊗ₜ[k] b j) = Finsupp.single j q := by
    intro q j
    simp only [Φ, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, Module.Basis.repr_self, TensorProduct.finsuppScalarRight_apply_tmul,
      Finsupp.sum_single_index, one_smul, zero_smul, Finsupp.single_zero]
  have hcalc : Φ (θ K (Λ' K e m)) = m.mapRange (Ideal.Quotient.mk (JH K)) (map_zero _) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    have : ∀ j ∈ m.support, Φ (θ K (m j • ((1 : H) ⊗ₜ[↥K] e j))) = Finsupp.single j
      (Ideal.Quotient.mk (JH K) (m j)) := by
      intro j _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, θ_tmul, he, hΦ]
    rw [Finset.sum_congr rfl this]
    ext j
    rw [Finset.sum_apply', Finsupp.mapRange_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same]
    · intro j' _ hj'; rw [Finsupp.single_apply, ite_eq_right hj']
    · intro hj; rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hj, map_zero]
  rw [hm, map_zero, map_zero] at hcalc
  have := DFunLike.congr_fun hcalc.symm i
  rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

theorem ker_Λ'_eq_bot
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hnil : IsNilpotent (augK K)) (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) : LinearMap.ker (Λ' K e) = ⊥ := by
  classical
  obtain ⟨β, -⟩ := HopfAlgebra.exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span K
    hΔ
  have : Module.Free H (H ⊗[k] (H ⧸ JH K)) := Module.Free.of_basis (Algebra.TensorProduct.basis H b)
  have : Module.Projective H (H ⊗[↥K] H) := Module.Projective.of_equiv β.toLinearEquiv.symm
  have hsurj : Function.Surjective (Λ' K e) := Λ'_surjective K e (range_Λ_eq_top K e hnil b he)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (Λ' K e) LinearMap.id hsurj
  set M := LinearMap.ker (Λ' K e) with hM
  let p : (ι →₀ H) →ₗ[H] (ι →₀ H) := LinearMap.id - σ ∘ₗ (Λ' K e)
  have hp_mem : ∀ v, p v ∈ M := by
    intro v
    rw [hM, LinearMap.mem_ker]
    change Λ' K e (v - σ (Λ' K e v)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  have hp_fix : ∀ v ∈ M, p v = v := by
    intro v hv
    change v - σ (Λ' K e v) = v
    rw [LinearMap.mem_ker.mp hv, map_zero, sub_zero]
  have hMJ : M ≤ (JH K) • M := by
    intro v hv
    have hvJ : v ∈ (JH K) • (⊤ : Submodule H (ι →₀ H)) := by
      have hv' : v = v.sum fun i a => a • Finsupp.single i (1 : H) := by
        conv_lhs => rw [← Finsupp.sum_single v]
        exact Finsupp.sum_congr fun i _ => by rw [Finsupp.smul_single_one]
      rw [hv']
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
      exact apply_mem_JH_of_Λ'_eq_zero K e b he v (LinearMap.mem_ker.mp hv) i
    have h1 : p v ∈ Submodule.map p ((JH K) • ⊤) := Submodule.mem_map_of_mem hvJ
    rw [Submodule.map_smul'', hp_fix v hv] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨w, -, rfl⟩
    exact hp_mem w
  have hiter : ∀ j : ℕ, M ≤ (JH K) ^ j • M := by
    intro j
    induction j with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ j ih =>
        calc M ≤ (JH K) ^ j • M := ih
          _ ≤ (JH K) ^ j • ((JH K) • M) := Submodule.smul_mono le_rfl hMJ
          _ = (JH K) ^ (j + 1) • M := by rw [← Submodule.mul_smul, ← pow_succ]
  obtain ⟨n, hn⟩ := JH_pow_eq_bot K hnil
  have := hiter n
  rw [hn, Submodule.bot_smul] at this
  exact le_bot_iff.mp this

theorem Λ_injective
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hnil : IsNilpotent (augK K)) (b : Module.Basis ι k (H ⧸ JH K))
    (he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i) : Function.Injective (Λ K e) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  let a' : ι →₀ H := a.mapRange (algebraMap ↥K H) (map_zero _)
  have ha' : Λ' K e a' = (1 : H) ⊗ₜ[↥K] Λ K e a := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index]
    · rw [Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul]
    · intro i; exact zero_smul _ _
  have hker : a' ∈ LinearMap.ker (Λ' K e) := by
    rw [LinearMap.mem_ker, ha', ha, TensorProduct.tmul_zero]
  rw [ker_Λ'_eq_bot K e hΔ hnil b he, Submodule.mem_bot] at hker
  apply Finsupp.ext
  intro i
  have := DFunLike.congr_fun hker i
  rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at this
  apply Subtype.ext
  change (algebraMap ↥K H) (a i) = 0
  exact this

end Core

end NilpotentAugmentation

end NilpotentHopfFreeness
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.NilpotentHopfFreeness
open AbelianVarieties.NOSProofs.SubalgebraTensorQuotients
open scoped TensorProduct
universe u v
open NilpotentAugmentation in
theorem HopfAlgebra.free_subalgebra_of_isNilpotent_ker_counit
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (_hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hnil : IsNilpotent (RingHom.ker ((Bialgebra.counitAlgHom k H).comp K.val))) :
    Module.Free ↥K H := by
  classical
  let b := Module.Free.chooseBasis k (H ⧸ JH K)
  have hsurj := Ideal.Quotient.mk_surjective (I := JH K)
  let e : Module.Free.ChooseBasisIndex k (H ⧸ JH K) → H := fun i => (hsurj (b i)).choose
  have he : ∀ i, Ideal.Quotient.mk (JH K) (e i) = b i := fun i => (hsurj (b i)).choose_spec
  have hbij : Function.Bijective (Λ K e) :=
    ⟨Λ_injective K e hΔ hnil b he, LinearMap.range_eq_top.mp (range_Λ_eq_top K e hnil b he)⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (Λ K e) hbij)
end
end

end Src_DotTwoGroupLikePort04

section Src_DotTwoNeronPort188

section

namespace AbelianVarieties.NOSProofs.PrimePowerUnits

end PrimePowerUnits
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.PrimePowerUnits
theorem IsNoetherianRing.exists_unit_mul_zpow_eq_of_span_singleton_isPrime
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (hπ : (Ideal.span {π}).IsPrime) (hπ0 : π ≠ 0)
    (a : K) (hab : ∃ (m : ℕ) (b : A), a * algebraMap A K π ^ m = algebraMap A K b)
    (hac : ∃ (m : ℕ) (c : A), a⁻¹ * algebraMap A K π ^ m = algebraMap A K c) (ha0 : a ≠ 0) :
    ∃ (n : ℤ) (u : Aˣ), a = algebraMap A K (u : A) * algebraMap A K π ^ n := by
  classical
  obtain ⟨m, b, hb⟩ := hab
  obtain ⟨m', c, hc⟩ := hac
  have hprime : Prime π := (Ideal.span_singleton_prime hπ0).mp hπ
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hP : algebraMap A K π ≠ 0 := fun h => hπ0 (hinj (by rw [h, map_zero]))
  have hbc : b * c = π ^ (m + m') := by
    apply hinj
    rw [map_mul, map_pow, ← hb, ← hc, pow_add]
    calc a * algebraMap A K π ^ m * (a⁻¹ * algebraMap A K π ^ m')
        = (a * a⁻¹) * (algebraMap A K π ^ m * algebraMap A K π ^ m') := by ring
      _ = algebraMap A K π ^ m * algebraMap A K π ^ m' := by rw [mul_inv_cancel₀ ha0, one_mul]
  have hb0 : b ≠ 0 := by
    intro h; rw [h, zero_mul] at hbc; exact pow_ne_zero _ hπ0 hbc.symm
  have hc0 : c ≠ 0 := by
    intro h; rw [h, mul_zero] at hbc; exact pow_ne_zero _ hπ0 hbc.symm
  obtain ⟨i, b₀, hb₀, rfl⟩ := WfDvdMonoid.max_power_factor' hb0 hprime.not_isUnit
  obtain ⟨j, c₀, hc₀, rfl⟩ := WfDvdMonoid.max_power_factor' hc0 hprime.not_isUnit
  have hkey : π ^ (i + j) * (b₀ * c₀) = π ^ (m + m') := by
    rw [← hbc]; ring
  have hndvd : ¬ π ∣ b₀ * c₀ := fun h => (hprime.dvd_or_dvd h).elim hb₀ hc₀
  have hunit : b₀ * c₀ = 1 := by
    rcases le_total (i + j) (m + m') with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add π (i + j) d] at hkey
      have h1 : b₀ * c₀ = π ^ d := mul_left_cancel₀ (pow_ne_zero _ hπ0) hkey
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [h1, hd0, pow_zero]
      · exact absurd (h1 ▸ dvd_pow_self π hdpos.ne') hndvd
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add π (m + m') d, mul_assoc] at hkey
      have h1 : π ^ d * (b₀ * c₀) = 1 := mul_left_cancel₀ (pow_ne_zero _ hπ0) (hkey.trans (mul_one
          _).symm)
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [hd0, pow_zero, one_mul] at h1; exact h1
      · exfalso
        apply hprime.not_isUnit
        exact isUnit_of_dvd_one (Dvd.dvd.trans (dvd_pow_self π hdpos.ne') (Dvd.intro _ h1))
  refine ⟨(i : ℤ) - (m : ℤ), Units.mkOfMulEqOne b₀ c₀ hunit, ?_⟩
  rw [Units.val_mkOfMulEqOne]
  have ha : a = algebraMap A K (π ^ i * b₀) / algebraMap A K π ^ m := by
    rw [eq_div_iff (pow_ne_zero _ hP), hb]
  rw [ha, map_mul, map_pow, zpow_sub₀ hP, zpow_natCast, zpow_natCast, div_eq_mul_inv,
      div_eq_mul_inv]
  ring
end
end

section

namespace AbelianVarieties.NOSProofs.ResidueLifts

universe u v

end ResidueLifts
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ResidueLifts
universe u v
theorem ValuationSubring.exists_algebraicIndependent_residue_of_le_trdeg
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ} :
    let _ : Algebra k (IsLocalRing.ResidueField O) :=
      ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
    (d : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O) →
      ∃ (g : Fin d → K) (hg : ∀ i, g i ∈ O),
        AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩) := by
  classical
  intro instAlg hd
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k (IsLocalRing.ResidueField O)
  have hcard : (d : Cardinal) ≤ Cardinal.mk ι := by rw [hx.cardinalMk_eq_trdeg]; exact hd
  have hemb : Nonempty (Fin d ↪ ι) := by
    rw [← Cardinal.lift_mk_le']
    simpa only [Cardinal.lift_natCast, Cardinal.mk_fin, Cardinal.lift_lift,
      Cardinal.lift_id, Cardinal.lift_uzero] using hcard
  obtain ⟨e⟩ := hemb
  have hind : AlgebraicIndependent k (x ∘ e) := hx.1.comp e e.injective
  have hl : ∀ i, ∃ y : ↥O, IsLocalRing.residue ↥O y = x (e i) := fun i =>
      IsLocalRing.residue_surjective _
  choose gO hgO using hl
  refine ⟨fun i => (gO i : K), fun i => (gO i).2, ?_⟩
  have : (fun i => IsLocalRing.residue ↥O ⟨(gO i : K), (gO i).2⟩) = x ∘ e := funext fun i => hgO i
  rw [this]
  exact hind
end
end

section

namespace AbelianVarieties.NOSProofs.ResidueEvaluation

universe u v

end ResidueEvaluation
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ResidueEvaluation
universe u v
theorem ValuationSubring.eq_zero_of_valuation_eval2_lt_one
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ} (g : Fin d → K) (hg : ∀ i, g i ∈ O)
    (hind :
      let : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩))
    (Q : MvPolynomial (Fin d) k) (hQ : O.valuation (Q.eval₂ c g) < 1) : Q = 0 := by
  classical
  let instAlg : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
  let cO : k →+* ↥O := c.codRestrict O.toSubring hc
  let gO : Fin d → ↥O := fun j => ⟨g j, hg j⟩
  have hev : Q.eval₂ c g = algebraMap ↥O K (Q.eval₂ cO gO) := by
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [hev] at hQ
  have hmem : Q.eval₂ cO gO ∈ IsLocalRing.maximalIdeal ↥O := (O.valuation_lt_one_iff _).mpr hQ
  have hres : IsLocalRing.residue ↥O (Q.eval₂ cO gO) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
      hmem
  rw [MvPolynomial.eval₂_comp_left] at hres
  rw [algebraicIndependent_iff] at hind
  apply hind Q
  rw [MvPolynomial.aeval_def]
  exact hres
end
end

section

namespace AbelianVarieties.NOSProofs.ResidueBound
open ValuationSubring

open Cardinal

namespace ValuationSubring
namespace ResidueTrdeg

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)

abbrev B : ValuationSubring K := A.comap (algebraMap K L)

def resHom : B K A →+* A :=
  (algebraMap K L).restrict (B K A).toSubring A.toSubring (fun _ hx => hx)

@[local simp] lemma coe_resHom_apply (b : B K A) : ((resHom K A b : A) : L) = algebraMap K L (b :
    K) := rfl

lemma algebraMap_comp_resHom :
    (algebraMap A L).comp (resHom K A) = (algebraMap K L).comp (algebraMap (B K A) K) := by
  ext b
  rfl

theorem algebraicIndependent_lift
    [Algebra (IsLocalRing.ResidueField (B K A)) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : B K A,
      algebraMap (IsLocalRing.ResidueField (B K A)) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩)
    {ι : Type*} (y : ι → A)
    (hind : AlgebraicIndependent (IsLocalRing.ResidueField (B K A))
      (fun i => IsLocalRing.residue A (y i))) :
    AlgebraicIndependent K (fun i => ((y i : A) : L)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hP0
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image P.support
    (fun m => A.valuation (algebraMap K L (P.coeff m))) hsupp
  set c : K := P.coeff m₀ with hc
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  set Q : MvPolynomial ι K := MvPolynomial.C c⁻¹ * P with hQ
  have hQcoeff : ∀ m, Q.coeff m = c⁻¹ * P.coeff m := fun m => by
    rw [hQ, MvPolynomial.coeff_C_mul]
  have hQm₀ : Q.coeff m₀ = 1 := by rw [hQcoeff, ← hc, inv_mul_cancel₀ hc0]
  have hQeval : MvPolynomial.aeval (fun i => ((y i : A) : L)) Q = 0 := by
    rw [hQ, map_mul, hP, mul_zero]
  have hQmem : ∀ m, algebraMap K L (Q.coeff m) ∈ A := by
    intro m
    rw [← A.valuation_le_one_iff, hQcoeff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hm : m ∈ P.support
    · have hle := hmax m hm
      have hcv : A.valuation (algebraMap K L c) ≠ 0 := by
        rw [Ne, Valuation.zero_iff, map_eq_zero]
        exact hc0
      calc (A.valuation (algebraMap K L c))⁻¹ * A.valuation (algebraMap K L (P.coeff m))
          ≤ (A.valuation (algebraMap K L c))⁻¹ * A.valuation (algebraMap K L c) := by
            gcongr
        _ = 1 := inv_mul_cancel₀ hcv
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, map_zero, mul_zero]
      exact zero_le_one
  obtain ⟨QB, hQB⟩ : Q ∈ Set.range (MvPolynomial.map (algebraMap (B K A) K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro d hd
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hd
    exact ⟨⟨Q.coeff m, hQmem m⟩, rfl⟩
  have heval : MvPolynomial.eval₂ (resHom K A) y QB = 0 := by
    have h : algebraMap A L (MvPolynomial.eval₂ (resHom K A) y QB) = 0 := by
      rw [MvPolynomial.eval₂_comp_left, algebraMap_comp_resHom, ← MvPolynomial.eval₂_map, hQB]
      exact hQeval
    apply Subtype.val_injective
    change algebraMap A L (MvPolynomial.eval₂ (resHom K A) y QB) = algebraMap A L 0
    rw [h, map_zero]
  have hres : MvPolynomial.aeval (fun i => IsLocalRing.residue A (y i))
      (MvPolynomial.map (IsLocalRing.residue (B K A)) QB) = 0 := by
    have h1 := congrArg (IsLocalRing.residue A) heval
    rw [map_zero, MvPolynomial.eval₂_comp_left] at h1
    have h2 : (IsLocalRing.residue A).comp (resHom K A) =
        (algebraMap (IsLocalRing.ResidueField (B K A)) (IsLocalRing.ResidueField A)).comp
          (IsLocalRing.residue (B K A)) := by
      ext b
      simp only [RingHom.comp_apply]
      rw [hcompat b]
      rfl
    rw [h2, ← MvPolynomial.eval₂_map] at h1
    rw [MvPolynomial.aeval_def]
    exact h1
  have hzero : MvPolynomial.map (IsLocalRing.residue (B K A)) QB = 0 :=
    (algebraicIndependent_iff.mp hind) _ hres
  have h1 : QB.coeff m₀ = 1 := by
    have h : algebraMap (B K A) K (QB.coeff m₀) = algebraMap (B K A) K 1 := by
      rw [← MvPolynomial.coeff_map, hQB, hQm₀, map_one]
    exact Subtype.val_injective h
  have h2 := congrArg (fun P : MvPolynomial ι (IsLocalRing.ResidueField (B K A)) => P.coeff m₀)
    hzero
  rw [MvPolynomial.coeff_map, h1, map_one, AddMonoidAlgebra.coeff_zero] at h2
  exact one_ne_zero h2

theorem main
    [Algebra (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : A.comap (algebraMap K L),
      algebraMap (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩) :
    Algebra.trdeg (IsLocalRing.ResidueField (A.comap (algebraMap K L)))
        (IsLocalRing.ResidueField A) ≤ Algebra.trdeg K L := by
  classical
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  choose y hy using fun i : s.1 => IsLocalRing.residue_surjective (R := A) (i :
      IsLocalRing.ResidueField A)
  have hind : AlgebraicIndependent (IsLocalRing.ResidueField (B K A))
      (fun i : s.1 => IsLocalRing.residue A (y i)) := by
    have : (fun i : s.1 => IsLocalRing.residue A (y i)) = fun i : s.1 => (i :
        IsLocalRing.ResidueField A) :=
      funext hy
    rw [this]
    exact s.2
  have hK := algebraicIndependent_lift K A hcompat y hind
  exact hK.cardinalMk_le_trdeg

end ValuationSubring.ResidueTrdeg

end ResidueBound
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ResidueBound
open Cardinal
theorem ValuationSubring.trdeg_residueField_le_trdeg
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    [Algebra (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : A.comap (algebraMap K L),
      algebraMap (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩) :
    Algebra.trdeg (IsLocalRing.ResidueField (A.comap (algebraMap K L)))
        (IsLocalRing.ResidueField A) ≤ Algebra.trdeg K L :=
  ValuationSubring.ResidueTrdeg.main K A hcompat
end
end

section

namespace AbelianVarieties.NOSProofs.ValuationCenters
open Ideal

universe u v w

open scoped nonZeroDivisors

namespace Ideal
namespace PrimeDivisorCentre

theorem exists_valuationSubring_centre {B : Type*} [CommRing B] [IsDomain B] {K : Type*} [Field K]
    [Algebra B K] [IsFractionRing B K] (Q : Ideal B) [Q.IsPrime] :
    ∃ V : ValuationSubring K, (∀ b : B, algebraMap B K b ∈ V) ∧
      ∀ b : B, V.valuation (algebraMap B K b) < 1 ↔ b ∈ Q := by
  classical
  let L : Subalgebra B K :=
    Localization.subalgebra.ofField K Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have : IsLocalization.AtPrime L Q :=
    Localization.subalgebra.isLocalization_ofField K Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have hLloc : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L Q
  have hne : (IsLocalRing.maximalIdeal L : Ideal L.toSubring) ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal L).ne_top
  obtain ⟨V, hLV, hnon⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (A := L.toSubring) (IsLocalRing.maximalIdeal L) hne
  refine ⟨V, fun b => hLV (algebraMap B L b).2, fun b => ?_⟩
  constructor
  · intro hlt
    by_contra hb
    have hu : IsUnit (algebraMap B L b) := IsLocalization.map_units L (⟨b, hb⟩ : Q.primeCompl)
    have hu' : IsUnit (⟨algebraMap B K b, hLV (algebraMap B L b).2⟩ : V) :=
      hu.map (Subring.inclusion hLV)
    have h1 := (V.valuation_eq_one_iff _).mp hu'
    change V.valuation (algebraMap B K b) = 1 at h1
    exact (lt_irrefl _) (h1 ▸ hlt)
  · intro hb
    have hmem : algebraMap B L b ∈ IsLocalRing.maximalIdeal L :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q b).mpr hb
    have : algebraMap B K b ∈ V.nonunits := hnon ⟨algebraMap B L b, hmem, rfl⟩
    exact (ValuationSubring.mem_nonunits_iff V).mp this

theorem eq_of_one_add_eq_natCast_succ {x : WithBot ℕ∞} {d : ℕ}
    (h : (1 : WithBot ℕ∞) + x = ((d + 1 : ℕ) : WithBot ℕ∞)) : x = (d : WithBot ℕ∞) := by
  rw [← WithBot.coe_natCast] at h
  induction x using WithBot.recBotCoe with
  | bot => rw [WithBot.add_bot] at h; exact absurd h WithBot.bot_ne_coe
  | coe y =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj] at h
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h1 : (1 : ℕ∞) + ⊤ = ⊤ := add_top _
      rw [h1] at h
      exact ENat.top_ne_natCast _ h
    | coe m =>
      have h' : ((1 + m : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by rw [← h]; push_cast; rfl
      have : 1 + m = d + 1 := by exact_mod_cast h'
      have hm : m = d := by omega
      subst hm; rfl

theorem exists_ringKrullDim_eq_natCast (k : Type u) [Field k] (A : Type v) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) := by
  have h := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A
  have hfin : Algebra.trdeg k A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨n, ?_⟩
  rw [h, hn]
  simp only [Cardinal.toENat_nat, WithBot.coe_natCast]

theorem trdeg_eq_natCast_of_ringKrullDim_eq (k : Type u) [Field k] (A : Type v) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {n : ℕ}
    (h : ringKrullDim A = (n : WithBot ℕ∞)) : Algebra.trdeg k A = n := by
  have h1 := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A
  rw [h] at h1
  have h2 : Cardinal.toENat (Algebra.trdeg k A) = n := by
    have : ((n : ℕ∞) : WithBot ℕ∞) = (Cardinal.toENat (Algebra.trdeg k A) : WithBot ℕ∞) := by
      rw [← h1]; rfl
    exact_mod_cast this.symm
  exact (Cardinal.toENat_eq_natCast).mp h2

theorem exists_algebraicIndependent_of_ringKrullDim_eq (k : Type u) [Field k] (C : Type v)
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] {d : ℕ}
    (h : ringKrullDim C = (d : WithBot ℕ∞)) :
    ∃ x : Fin d → C, AlgebraicIndependent k x := by
  classical
  have : FaithfulSMul k C :=
    (faithfulSMul_iff_algebraMap_injective k C).mpr (algebraMap k C).injective
  have htr : Algebra.trdeg k C = d := trdeg_eq_natCast_of_ringKrullDim_eq k C h
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k C
  have hcard : Cardinal.mk s = d := by rw [hs.cardinalMk_eq_trdeg, htr]
  have hfin : (s : Set C).Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hcard]
    exact Cardinal.natCast_lt_aleph0
  have : Fintype s := hfin.fintype
  have hcard' : Fintype.card s = d := by
    have : Cardinal.mk s = Fintype.card s := Cardinal.mk_fintype s
    rw [this] at hcard
    exact_mod_cast hcard
  let e : s ≃ Fin d := Fintype.equivFinOfCardEq hcard'
  exact ⟨fun i => ((e.symm i : s) : C), hs.1.comp _ e.symm.injective⟩

section Main

variable (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
  (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]

theorem main (p : Ideal A) [hp : p.IsPrime] (hp0 : p ≠ ⊥) :
    ∃ (O : ValuationSubring K) (d : ℕ) (f : Fin d → K),
      O ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ O) ∧
      (∀ a : A, O.valuation (algebraMap A K a) < 1 ↔ a ∈ p) ∧
      ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A ∧
      (∀ i, f i ∈ O) ∧
      ∀ Q : MvPolynomial (Fin d) k, O.valuation (MvPolynomial.aeval f Q) < 1 → Q = 0 := by
  classical
  have hinjA : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast k A
  have hn1 : 1 ≤ n := by
    have hpos : 0 < ringKrullDim A := by
      rw [ringKrullDim, Order.krullDim_pos_iff]
      refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨p, hp⟩, ?_⟩
      change (⊥ : Ideal A) < p
      exact bot_lt_iff_ne_bot.mpr hp0
    rw [hn] at hpos
    have : (0 : ℕ) < n := by exact_mod_cast hpos
    omega
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨V, hAV, hVcen⟩ := exists_valuationSubring_centre (K := K) p
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian p : p.FG)
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hp0
    rw [← hs, Finset.coe_empty]
    exact Ideal.span_empty
  obtain ⟨a₁, ha₁s, ha₁max⟩ :=
    s.exists_max_image (fun a => V.valuation (algebraMap A K a)) hsne
  have hsp : ∀ a ∈ s, a ∈ p := fun a ha => hs ▸ Ideal.subset_span ha
  have ha₁p : a₁ ∈ p := hsp a₁ ha₁s
  have ha₁0 : a₁ ≠ 0 := by
    intro h0
    apply hp0
    rw [← hs, Ideal.span_eq_bot]
    intro a ha
    have hle := ha₁max a ha
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at hle
    exact hinjA (by rw [hle, map_zero])
  set α₁ : K := algebraMap A K a₁ with hα₁
  have hα₁0 : α₁ ≠ 0 := fun h => ha₁0 (hinjA (by rw [← hα₁, h, map_zero]))
  have hα₁lt : V.valuation α₁ < 1 := (hVcen a₁).mpr ha₁p
  let T : Finset K := s.image fun a => algebraMap A K a / α₁
  let B : Subalgebra A K := Algebra.adjoin A (T : Set K)
  have hAB : ∀ a : A, algebraMap A K a ∈ B := fun a => B.algebraMap_mem a
  have hTV : (T : Set K) ⊆ V := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    apply V.mem_of_valuation_le_one
    rw [Valuation.map_div]
    exact div_le_one_of_le₀ (ha₁max a ha) zero_le
  let SV : Subalgebra A K :=
    { V.toSubring with
      algebraMap_mem' := fun a => hAV a }
  have hBV : B ≤ SV := Algebra.adjoin_le hTV
  have hBV' : ∀ x : B, (x : K) ∈ V := fun x => hBV x.2
  have : Algebra.FiniteType A B :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset T)
  have : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun r => Subtype.ext (IsScalarTower.algebraMap_apply k A K r)
  have hBft : Algebra.FiniteType k B := Algebra.FiniteType.trans (inferInstance) (S := A)
      inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hinjAB : Function.Injective (algebraMap A B) := by
    intro a b hab
    apply hinjA
    have := congrArg (fun x : B => (x : K)) hab
    exact this
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinjAB
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have : Algebra.IsAlgebraic A B :=
    Algebra.IsAlgebraic.of_injective B.val Subtype.val_injective
  have htrB : Algebra.trdeg k B = (d + 1 : ℕ) := by
    have h1 := lift_trdeg_add_eq k A B
    rw [trdeg_eq_zero (R := A) (A := B), trdeg_eq_natCast_of_ringKrullDim_eq k A hn] at h1
    simp only [Cardinal.lift_natCast, Cardinal.lift_zero, add_zero] at h1
    exact (Cardinal.lift_eq_nat_iff.mp h1.symm)
  have hdimB : ringKrullDim B = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B, htrB]
    simp only [Cardinal.toENat_nat, WithBot.coe_natCast]
  let ψ : B →+* V := (B.val : B →ₐ[A] K).toRingHom.codRestrict V hBV'
  let Q₁ : Ideal B := (IsLocalRing.maximalIdeal V).comap ψ
  have : Q₁.IsPrime := Ideal.comap_isPrime ψ _
  have hQ₁ : ∀ x : B, x ∈ Q₁ ↔ V.valuation (x : K) < 1 := by
    intro x
    change ψ x ∈ IsLocalRing.maximalIdeal V ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let b₁ : B := algebraMap A B a₁
  have hb₁K : (b₁ : K) = α₁ := rfl
  have hb₁0 : b₁ ≠ 0 := fun h => hα₁0 (by rw [← hb₁K, h]; rfl)
  have hb₁Q₁ : b₁ ∈ Q₁ := (hQ₁ b₁).mpr (by rw [hb₁K]; exact hα₁lt)
  let I : Ideal B := Ideal.span {b₁}
  have hIQ₁ : I ≤ Q₁ := (Ideal.span_singleton_le_iff_mem _).mpr hb₁Q₁
  obtain ⟨Q, hQmin, hQQ₁⟩ := Ideal.exists_minimalPrimes_le hIQ₁
  have hQ : Q.IsPrime := hQmin.1.1
  have hIQ : I ≤ Q := hQmin.1.2
  have hb₁Q : b₁ ∈ Q := hIQ (Ideal.subset_span rfl)
  have hQht : Q.height = 1 := by
    have hle : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQmin
    have hne : Q.height ≠ 0 := by
      intro h0
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
        Set.mem_singleton_iff] at h0
      apply hb₁0
      have : b₁ ∈ (⊥ : Ideal B) := h0 ▸ hb₁Q
      exact this
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
  have hQA : ∀ a : A, algebraMap A B a ∈ Q ↔ a ∈ p := by
    intro a
    constructor
    · intro ha
      have h1 : V.valuation ((algebraMap A B a : B) : K) < 1 := (hQ₁ _).mp (hQQ₁ ha)
      exact (hVcen a).mp h1
    · intro ha
      have hpI : p ≤ I.comap (algebraMap A B) := by
        rw [← hs, Ideal.span_le]
        intro a' ha'
        change algebraMap A B a' ∈ I
        have hq : algebraMap A K a' / α₁ ∈ B :=
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha'))
        have hfac : algebraMap A B a' = b₁ * ⟨_, hq⟩ := by
          apply Subtype.ext
          change algebraMap A K a' = α₁ * (algebraMap A K a' / α₁)
          rw [mul_div_cancel₀ _ hα₁0]
        rw [hfac]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      exact hIQ (hpI ha)
  have hdimBQ : ringKrullDim (B ⧸ Q) = (d : WithBot ℕ∞) := by
    have h := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
    rw [hdimB, hQht] at h
    exact eq_of_one_add_eq_natCast_succ (by simpa only [WithBot.coe_one] using h)
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  obtain ⟨x, hx⟩ := exists_algebraicIndependent_of_ringKrullDim_eq k (B ⧸ Q) hdimBQ
  let g : Fin d → B := fun i => (Ideal.Quotient.mk_surjective (x i)).choose
  have hg : ∀ i, Ideal.Quotient.mk Q (g i) = x i := fun i =>
    (Ideal.Quotient.mk_surjective (x i)).choose_spec
  let f : Fin d → K := fun i => (g i : K)
  obtain ⟨O, hBO, hOcen⟩ := exists_valuationSubring_centre (K := K) Q
  have hBO' : ∀ y : B, (y : K) ∈ O := hBO
  have hOcen' : ∀ y : B, O.valuation (y : K) < 1 ↔ y ∈ Q := hOcen
  refine ⟨O, d, f, ?_, fun a => hBO' (algebraMap A B a), fun a => ?_, hn.symm, fun i => hBO' _, ?_⟩
  · intro htop
    have hlt : O.valuation α₁ < 1 := (hOcen' b₁).mpr hb₁Q
    have hmem : α₁⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle : O.valuation α₁⁻¹ ≤ 1 := O.valuation_le_one_iff _ |>.mpr hmem
    rw [Valuation.map_inv, inv_le_one₀ ((Valuation.pos_iff _).mpr hα₁0)] at hle
    exact (not_le.mpr hlt) hle
  · rw [← hQA a, ← hOcen' (algebraMap A B a)]
    rfl
  · intro P hP
    have hval : MvPolynomial.aeval f P = ((MvPolynomial.aeval g P : B) : K) := by
      have := MvPolynomial.comp_aeval_apply g (IsScalarTower.toAlgHom k B K) P
      exact this.symm
    rw [hval] at hP
    have hmemQ : MvPolynomial.aeval g P ∈ Q := (hOcen' _).mp hP
    have hzero : MvPolynomial.aeval x P = 0 := by
      have h1 : Ideal.Quotient.mkₐ k Q (MvPolynomial.aeval g P) = MvPolynomial.aeval x P := by
        rw [MvPolynomial.comp_aeval_apply]
        have hfun : (fun i => Ideal.Quotient.mkₐ k Q (g i)) = x := funext hg
        rw [hfun]
      rw [← h1, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hmemQ
    exact hx (by rw [hzero, map_zero])

end Main

end Ideal.PrimeDivisorCentre

end ValuationCenters
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ValuationCenters
universe u v w
open scoped nonZeroDivisors
open Ideal.PrimeDivisorCentre in
theorem Ideal.exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A]
    (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ (O : ValuationSubring K) (d : ℕ) (f : Fin d → K),
      O ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ O) ∧
      (∀ a : A, O.valuation (algebraMap A K a) < 1 ↔ a ∈ p) ∧
      ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A ∧
      (∀ i, f i ∈ O) ∧
      ∀ Q : MvPolynomial (Fin d) k, O.valuation (MvPolynomial.aeval f Q) < 1 → Q = 0 :=
  Ideal.PrimeDivisorCentre.main k K p hp
end
end

section

namespace AbelianVarieties.NOSProofs.HeightOne
open Ideal

universe u v

namespace Ideal
namespace HeightOneOfIndependentResidues

theorem algebraicIndependent_mk (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (p : Ideal A) {d : ℕ} (f : Fin d → A)
    (hind : ∀ Q : MvPolynomial (Fin d) k, MvPolynomial.aeval f Q ∈ p → Q = 0) :
    AlgebraicIndependent k (fun i => Ideal.Quotient.mk p (f i)) := by
  rw [AlgebraicIndependent]
  intro Q₁ Q₂ hQ
  have h1 : ∀ Q : MvPolynomial (Fin d) k,
      MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (f i)) Q =
        Ideal.Quotient.mkₐ k p (MvPolynomial.aeval f Q) := by
    intro Q
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have h2 : MvPolynomial.aeval f (Q₁ - Q₂) ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := hQ
    rw [h1, h1] at this
    change Ideal.Quotient.mk p (MvPolynomial.aeval f Q₁) = Ideal.Quotient.mk p (MvPolynomial.aeval
        f Q₂)
      at this
    rw [map_sub, map_sub, this, sub_self]
  exact sub_eq_zero.mp (hind _ h2)

theorem natCast_le_ringKrullDim_of_algebraicIndependent (k : Type u) [Field k] {B : Type v}
    [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] {d : ℕ} {x : Fin d → B}
    (hx : AlgebraicIndependent k x) : ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
  have h1 := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B
  have h2 : Cardinal.lift.{v} (Cardinal.mk (Fin d)) ≤ Cardinal.lift.{0} (Algebra.trdeg k B) :=
    hx.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at h2
  have h3 : (d : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k B) := by
    have := (OrderHomClass.mono Cardinal.toENat) h2
    simpa only [Cardinal.toENat_lift, Cardinal.toENat_nat] using this
  rw [h1]
  exact_mod_cast h3

theorem enat_eq_one_of_add_eq_of_le {h : ℕ∞} {x : WithBot ℕ∞} {d : ℕ}
    (hsum : (h : WithBot ℕ∞) + x = ((d + 1 : ℕ) : WithBot ℕ∞)) (hle : ((d : ℕ) : WithBot ℕ∞) ≤ x)
    (hne : h ≠ 0) : h = 1 := by
  induction x using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.add_bot] at hsum
    exact WithBot.bot_ne_coe (hsum.trans (WithBot.coe_natCast _).symm)
  | coe y =>
    have hsum' : h + y = ((d + 1 : ℕ) : ℕ∞) := by
      have : ((h + y : ℕ∞) : WithBot ℕ∞) = (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add]
        exact hsum.trans (WithBot.coe_natCast _).symm
      exact WithBot.coe_inj.mp this
    have hle' : (d : ℕ∞) ≤ y := by
      have : (((d : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (y : WithBot ℕ∞) := by
        rw [WithBot.coe_natCast]; exact hle
      exact WithBot.coe_le_coe.mp this
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      rw [add_top] at hsum'
      exact ENat.top_ne_natCast _ hsum'
    | coe m =>
      induction h using ENat.recTopCoe with
      | top =>
        exfalso
        rw [top_add] at hsum'
        exact ENat.top_ne_natCast _ hsum'
      | coe n =>
        have e1 : n + m = d + 1 := by exact_mod_cast hsum'
        have e2 : d ≤ m := by exact_mod_cast hle'
        have e3 : n ≠ 0 := by exact_mod_cast hne
        have : n = 1 := by omega
        subst this
        rfl

end Ideal.HeightOneOfIndependentResidues

end HeightOne
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HeightOne
universe u v
open Ideal.HeightOneOfIndependentResidues in
theorem Ideal.height_eq_one_of_ne_bot_of_forall_aeval_mem_imp_eq_zero_of_ringKrullDim_eq
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥)
    (d : ℕ) (hd : ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A)
    (f : Fin d → A) (hind : ∀ Q : MvPolynomial (Fin d) k, MvPolynomial.aeval f Q ∈ p → Q = 0) :
    p.height = 1 := by
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have hind' := algebraicIndependent_mk k p f hind
  have hle : ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) :=
    natCast_le_ringKrullDim_of_algebraicIndependent k hind'
  have hsum := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k p
  rw [← hd] at hsum
  have hne : p.height ≠ 0 := by
    intro h0
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff]
        at h0
    exact hp h0
  exact enat_eq_one_of_add_eq_of_le hsum hle hne
end
end

section

namespace AbelianVarieties.NOSProofs.ResidueTower

universe u

open Cardinal

namespace TranscendenceInequality

theorem card_book (a b c : Cardinal.{u}) (nK nL : ℕ)
    (h1 : ((nL - 1 : ℕ) : Cardinal) ≤ a + b) (h2 : b ≤ c) (h3 : (nK : Cardinal) + c ≤ nL) :
    ((nK - 1 : ℕ) : Cardinal) ≤ a := by
  rcases lt_or_ge a ℵ₀ with ha | ha
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp ha
    have hc : c < ℵ₀ := lt_of_le_of_lt (le_trans (self_le_add_left c (nK : Cardinal)) h3)
        Cardinal.natCast_lt_aleph0
    obtain ⟨c', rfl⟩ := Cardinal.lt_aleph0.mp hc
    have hb : b < ℵ₀ := lt_of_le_of_lt h2 Cardinal.natCast_lt_aleph0
    obtain ⟨b', rfl⟩ := Cardinal.lt_aleph0.mp hb
    rw [← Nat.cast_add, Nat.cast_le] at h1 h3
    rw [Nat.cast_le] at h2 ⊢
    omega
  · exact le_trans Cardinal.natCast_lt_aleph0.le ha

end TranscendenceInequality

end ResidueTower
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ResidueTower
universe u
open Cardinal
open TranscendenceInequality in
theorem ValuationSubring.le_trdeg_residueField_comap_of_le_trdeg_residueField
    {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L]
    (A : ValuationSubring L) (hk : ∀ x : k, algebraMap k L x ∈ A)
    (nK nL : ℕ) (hK : Algebra.trdeg k K = nK) (hL : Algebra.trdeg k L = nL)
    (hA : let : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
      ((nL - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A)) :
    let O : ValuationSubring K := A.comap (algebraMap K L)
    let hkO : ∀ x : k, algebraMap k K x ∈ O := fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hk x
    let : Algebra k (IsLocalRing.ResidueField O) :=
      ((IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hkO)).toAlgebra
    ((nK - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O) := by
  intro O hkO iO
  let f : O →+* A := ((algebraMap K L).comp O.toSubring.subtype).codRestrict A.toSubring
    (fun o => ValuationSubring.mem_comap.mp o.2)
  have hf : ∀ o : O, (f o : L) = algebraMap K L (o : K) := fun o => rfl
  have : IsLocalHom f := by
    constructor
    intro o ho
    obtain ⟨u, hu⟩ := ho
    have hne : (o : K) ≠ 0 := by
      intro h0
      have : (f o : L) = 0 := by rw [hf, h0, map_zero]
      exact (u.ne_zero) (by rw [hu]; exact Subtype.ext this)
    have hinvA : algebraMap K L (o : K)⁻¹ ∈ A := by
      have h1 : ((u : A) : L) * (((u⁻¹ : Aˣ) : A) : L) = 1 := congrArg Subtype.val u.mul_inv
      have h2 : (((u⁻¹ : Aˣ) : A) : L) = ((u : A) : L)⁻¹ := (eq_inv_of_mul_eq_one_right h1)
      rw [map_inv₀, ← hf, ← hu, ← h2]
      exact ((u⁻¹ : Aˣ) : A).2
    have hinvO : (o : K)⁻¹ ∈ O := ValuationSubring.mem_comap.mpr hinvA
    exact isUnit_iff_exists_inv.mpr ⟨⟨(o : K)⁻¹, hinvO⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  let : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) :=
    (IsLocalRing.ResidueField.map f).toAlgebra
  have hcompat : ∀ b : O,
      algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) (IsLocalRing.residue _
          b) =
        IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩ := fun b
            =>
    IsLocalRing.ResidueField.map_residue f b
  have h5 := ValuationSubring.trdeg_residueField_le_trdeg A hcompat
  let iA : Algebra k (IsLocalRing.ResidueField A) :=
    ((IsLocalRing.residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
  have : IsScalarTower k (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change IsLocalRing.residue A ⟨algebraMap k L x, hk x⟩ =
      IsLocalRing.ResidueField.map f (IsLocalRing.residue O ⟨algebraMap k K x, hkO x⟩)
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    apply Subtype.ext
    change algebraMap k L x = algebraMap K L (algebraMap k K x)
    exact IsScalarTower.algebraMap_apply k K L x
  have : FaithfulSMul k (IsLocalRing.ResidueField O) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k (IsLocalRing.ResidueField
        O)).injective
  have : FaithfulSMul (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A)).injective
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k
      K).injective
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr (algebraMap K
      L).injective
  have hadd : Algebra.trdeg k (IsLocalRing.ResidueField O) +
      Algebra.trdeg (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) =
        Algebra.trdeg k (IsLocalRing.ResidueField A) :=
    trdeg_add_eq k (IsLocalRing.ResidueField O)
  have hKL : Algebra.trdeg k K + Algebra.trdeg K L ≤ Algebra.trdeg k L := trdeg_add_le
  rw [hK, hL] at hKL
  change ((nL - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A) at hA
  rw [← hadd] at hA
  exact card_book _ _ _ nK nL hA h5 hKL
end
end

end Src_DotTwoNeronPort188

section Src_DotTwoNeronPort250

section ProofImplementation

open ProjSpaceCech
open ProjSpaceCech.Twist
open scoped ProjSpaceCech.Twist
namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech

section Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

namespace Twist
end Twist
theorem Twist.subsingleton_cohomology_of_lt {i : ℕ} (hi : n < i) :
    Subsingleton (Twist.H R n d i) := by
  rcases i with _ | j
  · exact absurd hi (Nat.not_lt_zero n)
  dsimp only [Twist.H]
  have hsub := Twist.cochain_subsingleton_of_lt R n d hi
  exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
    congrArg _ (Subtype.ext (hsub.elim a.1 b.1))⟩

end Cohomology

section Homotopy

variable {n : ℕ}

theorem Twist.idx_canonical {i : ℕ} (s : Idx n i) :
    s.1 = (Idx.img n s).orderEmbOfFin (Idx.card_img n s) :=
  Finset.orderEmbOfFin_unique _ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) s.2

theorem Twist.idx_eq_of_img {i : ℕ} {s t : Idx n i}
    (h : Idx.img n s = Idx.img n t) : s = t := by
  apply Subtype.ext
  rw [Twist.idx_canonical s]
  exact (Finset.orderEmbOfFin_unique (Idx.card_img n s)
    (fun k => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) t.2).symm

theorem Twist.img_face {i : ℕ} (s : Idx n (i + 1))
    (j : Fin (i + 2)) :
    Idx.img n (Idx.face n s j)
      = (Idx.img n s).erase (s.1 j) := by
  ext x
  simp only [Idx.img, Idx.face, mem_image, mem_univ, true_and,
    mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.2.injective.ne (Fin.succAbove_ne j k), Fin.succAbove j k, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg s.1 h))
    exact ⟨k', rfl⟩


def Twist.altOfFinset {i : ℕ} (T : Finset (Fin (n + 1))) (hT : T.card = i + 1) :
    Idx n i :=
  ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono⟩

theorem Twist.img_altOfFinset {i : ℕ} (T : Finset (Fin (n + 1)))
    (hT : T.card = i + 1) :
    Idx.img n (Twist.altOfFinset T hT) = T := by
  simp only [Idx.img, Twist.altOfFinset]
  exact Finset.image_orderEmbOfFin_univ T hT


def Twist.altPos {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∈ Idx.img n s) : Fin (i + 1) :=
  ((Idx.img n s).orderIsoOfFin (Idx.card_img n s)).symm ⟨j, hj⟩

theorem Twist.idx_val_altPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∈ Idx.img n s) :
    s.1 (Twist.altPos s j hj) = j := by
  rw [Twist.idx_canonical s, ← Finset.coe_orderIsoOfFin_apply,
    Twist.altPos, OrderIso.apply_symm_apply]

theorem Twist.altPos_val {i : ℕ} (s : Idx n i) (p : Fin (i + 1)) :
    Twist.altPos s (s.1 p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)) = p :=
  s.2.injective (Twist.idx_val_altPos s (s.1 p) _)


def Twist.altInsert {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∉ Idx.img n s) : Idx n (i + 1) :=
  Twist.altOfFinset (insert j (Idx.img n s))
    (by rw [Finset.card_insert_of_notMem hj, Idx.card_img])

theorem Twist.img_altInsert {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    Idx.img n (Twist.altInsert s j hj)
      = insert j (Idx.img n s) :=
  Twist.img_altOfFinset _ _


def Twist.insPos {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∉ Idx.img n s) : Fin (i + 2) :=
  Twist.altPos (Twist.altInsert s j hj) j
    (by rw [Twist.img_altInsert]; exact Finset.mem_insert_self j _)

theorem Twist.altInsert_val_insPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    (Twist.altInsert s j hj).1 (Twist.insPos s j hj) = j :=
  Twist.idx_val_altPos _ j _

theorem Twist.face_altInsert_insPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    Idx.face n (Twist.altInsert s j hj)
      (Twist.insPos s j hj) = s := by
  apply Twist.idx_eq_of_img
  rw [Twist.img_face, Twist.altInsert_val_insPos,
    Twist.img_altInsert, Finset.erase_insert hj]

theorem Twist.img_face_altInsert_ne {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s)
    (k : Fin (i + 2)) (hk : k ≠ Twist.insPos s j hj) :
    ∃ (m : Fin (n + 1)), m ∈ Idx.img n s ∧ m ≠ j ∧
      Idx.img n (Idx.face n (Twist.altInsert s j hj) k)
        = insert j ((Idx.img n s).erase m) := by
  set m := (Twist.altInsert s j hj).1 k with hm_def
  have hmne : m ≠ j := by
    intro heq
    apply hk
    have : (Twist.altInsert s j hj).1 k
        = (Twist.altInsert s j hj).1 (Twist.insPos s j hj) := by
      rw [Twist.altInsert_val_insPos]; exact heq
    exact (Twist.altInsert s j hj).2.injective this
  have hmem : m ∈ Idx.img n s := by
    have : m ∈ Idx.img n (Twist.altInsert s j hj) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [Twist.img_altInsert] at this
    exact (Finset.mem_insert.mp this).resolve_left hmne
  refine ⟨m, hmem, hmne, ?_⟩
  rw [Twist.img_face, Twist.img_altInsert,
    Finset.erase_insert_of_ne hmne.symm]

variable (R : Type u) [CommRing R] (d : ℤ)


def Twist.coeff {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) : R :=
  if h : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
    then f s ⟨a, h⟩ else 0

theorem Twist.coeff_eq {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.Mon n d (Idx.img n s)) :
    Twist.coeff R d f s a.1 = f s a := by
  rcases a with ⟨a, ha⟩
  rw [Twist.coeff, dite_eq_left ha]

theorem Twist.coeff_of_not {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n)
    (h : ¬ Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d f s a = 0 := by
  rw [Twist.coeff, dite_eq_right (fun h' => h h'.2)]

theorem Twist.coeff_add {i : ℕ} (f g : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (f + g) s a
      = Twist.coeff R d f s a + Twist.coeff R d g s a := by
  unfold Twist.coeff
  split_ifs with h
  · exact Finsupp.add_apply (f s) (g s)
      (show Twist.Mon n d (Idx.img n s) from ⟨a, h⟩)
  · exact (zero_add (0 : R)).symm

theorem Twist.coeff_smul {i : ℕ} (r : R) (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (r • f) s a = r • Twist.coeff R d f s a := by
  unfold Twist.coeff
  split_ifs with h
  · exact Finsupp.smul_apply r (f s)
      (show Twist.Mon n d (Idx.img n s) from ⟨a, h⟩)
  · exact (smul_zero r).symm

theorem Twist.ext_coeff {i : ℕ} {f g : Twist.cochain R n d i}
    (h : ∀ s a, Twist.coeff R d f s a = Twist.coeff R d g s a) :
    f = g := by
  funext s; ext a
  have := h s a.1
  rwa [Twist.coeff_eq, Twist.coeff_eq] at this

theorem Twist.coeff_d {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n (i + 1)) (a : Twist.MonExp n) :
    Twist.coeff R d (Twist.d R n d i f) s a
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Twist.coeff R d f (Idx.face n s j) a := by
  by_cases hok : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
  · erw [Twist.coeff, dite_eq_left hok, Twist.d_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [Finsupp.smul_apply, Twist.faceRes, Finsupp.lmapDomain_apply]
    by_cases hface : Twist.negSupp n a ⊆ Idx.img n (Idx.face n s j)
    · rw [Twist.coeff, dite_eq_left ⟨hok.1, hface⟩]
      congr 1
      have key : (⟨a, hok⟩ : Twist.Mon n d (Idx.img n s))
          = Twist.Mon.incl n d (Idx.img_face_subset n s j)
              ⟨a, hok.1, hface⟩ := rfl
      erw [key, Finsupp.mapDomain_apply_of_injective (Twist.Mon.incl_injective n d _)]
    · erw [Twist.coeff_of_not _ _ _ _ _ hface, smul_zero,
        Finsupp.mapDomain_of_notMem_range, smul_zero]
      rintro ⟨⟨b, hb1, hb2⟩, hb⟩
      apply hface
      have : a = b := congrArg Subtype.val hb.symm
      exact this ▸ hb2
  · rw [Twist.coeff, dite_eq_right hok]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [Twist.coeff, dite_eq_right, smul_zero]
    exact fun h' => hok ⟨h'.1, h'.2.trans (Idx.img_face_subset n s j)⟩

theorem Twist.coeff_piSingle {i : ℕ} (s₀ : Idx n i)
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (Pi.single s₀ (Finsupp.single b₀ r)) s a
      = if s = s₀ ∧ a = b₀.1 then r else 0 := by
  classical
  by_cases hsa : s = s₀ ∧ a = b₀.1
  · obtain ⟨rfl, rfl⟩ := hsa
    rw [ite_eq_left ⟨rfl, rfl⟩, Twist.coeff_eq, Pi.single_eq_same, Finsupp.single_eq_same]
  · rw [ite_eq_right hsa, Twist.coeff]
    split_ifs with hok
    · by_cases hs : s = s₀
      · subst hs
        erw [Pi.single_eq_same, Finsupp.single_apply, ite_eq_right]
        intro heq
        exact hsa ⟨rfl, (Subtype.ext_iff.mp heq : b₀.1 = a).symm⟩
      · erw [Pi.single_eq_of_ne hs, Finsupp.zero_apply]
    · rfl


def Twist.posMin (a : Twist.MonExp n)
    (ha : Twist.negSupp n a ≠ univ) : Fin (n + 1) :=
  (univ \ Twist.negSupp n a).min'
    (by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff])

theorem Twist.posMin_notMem_negSupp (a : Twist.MonExp n)
    (ha : Twist.negSupp n a ≠ univ) :
    Twist.posMin a ha ∉ Twist.negSupp n a := by
  have := Finset.min'_mem _
    (show (univ \ Twist.negSupp n a).Nonempty from
      by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff])
  exact (Finset.mem_sdiff.mp this).2

end Homotopy

section Rank

variable {n : ℕ}

theorem Twist.altPos_eq_card {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∈ Idx.img n s) :
    (Twist.altPos s j hj : ℕ) = #((Idx.img n s).filter (· < j)) := by
  set p := Twist.altPos s j hj
  have hval : s.1 p = j := Twist.idx_val_altPos s j hj
  have key : (Idx.img n s).filter (· < j) = (Finset.Iio p).image s.1 := by
    ext x
    simp only [Idx.img, mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, hlt⟩; exact ⟨k, s.2.lt_iff_lt.mp (hval ▸ hlt), rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hval ▸ s.2 hk⟩
  rw [key, Finset.card_image_of_injective _ s.2.injective, Fin.card_Iio]

theorem Twist.insPos_eq_card {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    (Twist.insPos s j hj : ℕ) = #((Idx.img n s).filter (· < j)) := by
  rw [Twist.insPos, Twist.altPos_eq_card, Twist.img_altInsert,
    Finset.filter_insert, ite_eq_right (lt_irrefl j)]

end Rank

section Hj

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

theorem Twist.img_subset_altInsert {i : ℕ} (s : Idx n i)
    (j₁ : Fin (n + 1)) (hj : j₁ ∉ Idx.img n s) :
    Idx.img n s ⊆ Idx.img n (Twist.altInsert s j₁ hj) := by
  rw [Twist.img_altInsert]; exact Finset.subset_insert _ _


def Twist.hj (j₁ : Fin (n + 1)) (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  LinearMap.pi fun s =>
    if hj : j₁ ∉ Idx.img n s then
      ((-1 : ℤ) ^ (Twist.insPos s j₁ hj : ℕ)) •
        ((Finsupp.lcomapDomain
            (Twist.Mon.incl n d (Twist.img_subset_altInsert s j₁ hj))
            (Twist.Mon.incl_injective n d _)).comp
          (LinearMap.proj (Twist.altInsert s j₁ hj)))
    else 0

theorem Twist.hj_apply_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (hmem : j₁ ∈ Idx.img n s) :
    Twist.hj R d j₁ i f s = 0 := by
  simp only [Twist.hj, LinearMap.pi_apply, dite_eq_right (not_not.mpr hmem),
    LinearMap.zero_apply]

theorem Twist.coeff_hj_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hmem : j₁ ∈ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a = 0 := by
  rw [Twist.coeff]; split_ifs with h
  · erw [Twist.hj_apply_of_mem R d j₁ f s hmem, Finsupp.zero_apply]
  · rfl

theorem Twist.coeff_hj (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hjs : j₁ ∉ Idx.img n s)
    (ha : Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a
      = ((-1 : ℤ) ^ (Twist.insPos s j₁ hjs : ℕ)) •
          Twist.coeff R d f (Twist.altInsert s j₁ hjs) a := by
  by_cases hsum : ∑ j, a j = d
  · have hok : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s := ⟨hsum, ha⟩
    have hok' : ∑ j, a j = d ∧ Twist.negSupp n a
        ⊆ Idx.img n (Twist.altInsert s j₁ hjs) :=
      ⟨hsum, ha.trans (Twist.img_subset_altInsert s j₁ hjs)⟩
    erw [Twist.coeff, dite_eq_left hok, Twist.hj, LinearMap.pi_apply, dite_eq_left hjs]
    change (((-1 : ℤ) ^ (Twist.insPos s j₁ hjs : ℕ)) •
        (Finsupp.lcomapDomain (R := R)
          (Twist.Mon.incl n d (Twist.img_subset_altInsert s j₁ hjs))
          (Twist.Mon.incl_injective n d _) (f (Twist.altInsert s j₁ hjs))))
          (show Twist.Mon n d (Idx.img n s) from ⟨a, hok⟩) = _
    erw [Finsupp.smul_apply, Twist.coeff, dite_eq_left hok']
    rfl
  · rw [Twist.coeff, dite_eq_right (fun h => hsum h.1), Twist.coeff,
      dite_eq_right (fun h => hsum h.1), smul_zero]

theorem Twist.coeff_zero {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) :
    Twist.coeff R d (0 : Twist.cochain R n d i) s a = 0 := by
  rw [Twist.coeff]
  split_ifs <;> rfl

end Hj

section DhHd

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

theorem Twist.dh_hd_coeff (j₁ : Fin (n + 1)) (i : ℕ)
    (s : Idx n (i + 1)) (a : Twist.MonExp n)
    (hsub : Twist.negSupp n a ⊆ Idx.img n s)
    (haj : j₁ ∉ Twist.negSupp n a)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d
        (Twist.d R n d i (Twist.hj R d j₁ i f)) s a
      + Twist.coeff R d
          (Twist.hj R d j₁ (i + 1) (Twist.d R n d (i + 1) f)) s a
      = Twist.coeff R d f s a := by
  rw [Twist.coeff_d]
  by_cases hmem : j₁ ∈ Idx.img n s
  · set p := Twist.altPos s j₁ hmem with hp_def
    rw [Twist.coeff_hj_of_mem R d j₁ _ s a hmem, add_zero,
      Finset.sum_eq_single p (fun j _ hjp => ?_) (fun h => absurd (Finset.mem_univ p) h)]
    · have hjp : s.1 p = j₁ := Twist.idx_val_altPos s j₁ hmem
      have hfjp : j₁ ∉ Idx.img n (Idx.face n s p) := by
        rw [Twist.img_face, hjp]; exact Finset.notMem_erase _ _
      have hsub' : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s p) := by
        rw [Twist.img_face, hjp]; exact Finset.subset_erase.mpr ⟨hsub, haj⟩
      rw [Twist.coeff_hj R d j₁ f _ a hfjp hsub', smul_smul, ← pow_add]
      have hins : Twist.altInsert (Idx.face n s p) j₁ hfjp = s := by
        apply Twist.idx_eq_of_img
        rw [Twist.img_altInsert, Twist.img_face, hjp,
          Finset.insert_erase hmem]
      have hsign : (Twist.insPos (Idx.face n s p) j₁ hfjp : ℕ) = p := by
        rw [Twist.insPos_eq_card, Twist.img_face, hjp,
          Finset.filter_erase, Finset.erase_eq_of_notMem
            (by simp only [mem_filter, lt_irrefl, and_false, not_false_iff]),
          ← Twist.altPos_eq_card s j₁ hmem]
      rw [hsign, ← two_mul, (even_two_mul (p : ℕ)).neg_one_pow, one_smul]
      exact congrArg (fun t => Twist.coeff R d f t a) hins
    · have hne : s.1 j ≠ j₁ := fun heq => hjp
        (s.2.injective (heq.trans (Twist.idx_val_altPos s j₁ hmem).symm))
      rw [Twist.coeff_hj_of_mem R d j₁ f _ a
        (by rw [Twist.img_face]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hmem⟩),
        smul_zero]
  · set q := Twist.insPos s j₁ hmem with hq_def
    rw [Twist.coeff_hj R d j₁ _ s a hmem hsub, Twist.coeff_d,
      Finset.smul_sum,
      show (Finset.univ : Finset (Fin (i + 3))) = insert q (Finset.univ.erase q) from
        (Finset.insert_erase (Finset.mem_univ q)).symm,
      Finset.sum_insert (Finset.notMem_erase q _),
      Twist.face_altInsert_insPos s j₁ hmem,
      smul_smul, ← pow_add, ← two_mul,
      (even_two_mul (q : ℕ)).neg_one_pow, one_smul, add_left_comm, add_eq_left, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
    have hmem_j : ∀ j : Fin (i + 2),
        s.1 j ∈ Idx.img n (Twist.altInsert s j₁ hmem) := fun j => by
      rw [Twist.img_altInsert]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hmem_k : ∀ k ∈ Finset.univ.erase q,
        (Twist.altInsert s j₁ hmem).1 k ∈ Idx.img n s := fun k hk => by
      have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
      have hne_j₁ : (Twist.altInsert s j₁ hmem).1 k ≠ j₁ := fun heq => hkq
        ((Twist.altInsert s j₁ hmem).2.injective
          (heq.trans (Twist.altInsert_val_insPos s j₁ hmem).symm))
      have : (Twist.altInsert s j₁ hmem).1 k
          ∈ Idx.img n (Twist.altInsert s j₁ hmem) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ k)
      rw [Twist.img_altInsert] at this
      exact (Finset.mem_insert.mp this).resolve_left hne_j₁
    refine Finset.sum_bij'
      (fun j _ => Twist.altPos (Twist.altInsert s j₁ hmem) (s.1 j) (hmem_j j))
      (fun k hk => Twist.altPos s ((Twist.altInsert s j₁ hmem).1 k)
        (hmem_k k hk))
      (fun j _ => Finset.mem_erase.mpr ⟨fun heq => hmem (by
        have heq' : Twist.altPos (Twist.altInsert s j₁ hmem) (s.1 j)
          (hmem_j j) = q := heq
        have hval := Twist.idx_val_altPos (Twist.altInsert s j₁ hmem)
          (s.1 j) (hmem_j j)
        rw [heq', hq_def, Twist.altInsert_val_insPos] at hval
        exact hval ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        Finset.mem_univ _⟩)
      (fun k hk => Finset.mem_univ _)
      (fun j _ => s.2.injective
        ((Twist.idx_val_altPos s _ _).trans
          (Twist.idx_val_altPos (Twist.altInsert s j₁ hmem) _ _)))
      (fun k hk => (Twist.altInsert s j₁ hmem).2.injective
        ((Twist.idx_val_altPos (Twist.altInsert s j₁ hmem) _ _).trans
          (Twist.idx_val_altPos s _ _)))
      (fun j _ => ?_)
    set m := s.1 j with hm_def
    have hms : m ∈ Idx.img n s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hmj₁ : m ≠ j₁ := fun h => hmem (h ▸ hms)
    have hjface : j₁ ∉ Idx.img n (Idx.face n s j) := fun h =>
      hmem ((Idx.img_face_subset n s j) h)
    set k := Twist.altPos (Twist.altInsert s j₁ hmem) m (hmem_j j)
    have hk_val : (Twist.altInsert s j₁ hmem).1 k = m :=
      Twist.idx_val_altPos _ m _
    have heq_tgt : Twist.altInsert (Idx.face n s j) j₁ hjface
        = Idx.face n (Twist.altInsert s j₁ hmem) k := by
      apply Twist.idx_eq_of_img
      rw [Twist.img_altInsert, Twist.img_face,
        Twist.img_face, Twist.img_altInsert, hk_val, ← hm_def,
        Finset.erase_insert_of_ne hmj₁.symm]
    by_cases hmneg : m ∈ Twist.negSupp n a
    · have hnot : ¬ Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j) := fun h => by
        rw [Twist.img_face, ← hm_def] at h
        exact (Finset.notMem_erase m _) (h hmneg)
      have hnot' : ¬ Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n (Twist.altInsert s j₁ hmem)
            k) := fun h => by
        rw [← heq_tgt, Twist.img_altInsert] at h
        exact hnot (fun x hx => (Finset.mem_insert.mp (h hx)).resolve_left
          (fun hx' => haj (hx' ▸ hx)))
      rw [Twist.coeff_of_not _ _ _ _ _ hnot, smul_zero,
        Twist.coeff_of_not _ _ _ _ _ hnot', smul_zero, smul_zero, neg_zero]
    · have hsub' : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j) := by
        rw [Twist.img_face, ← hm_def]; exact Finset.subset_erase.mpr ⟨hsub, hmneg⟩
      rw [Twist.coeff_hj R d j₁ f _ a hjface hsub', smul_smul, smul_smul, heq_tgt,
        ← neg_smul, ← pow_add, ← pow_add]
      congr 1
      set P := #((Idx.img n s).filter (· < j₁)) with hP_def
      set Q := #((Idx.img n s).filter (· < m)) with hQ_def
      have hjQ : (j : ℕ) = Q := by
        have h := Twist.altPos_eq_card s (s.1 j)
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [Twist.altPos_val] at h; rw [hQ_def, hm_def]; exact h
      have hqP : (q : ℕ) = P := hq_def ▸ Twist.insPos_eq_card s j₁ hmem
      have hkval : (k : ℕ) = Q + (if j₁ < m then 1 else 0) := by
        rw [Twist.altPos_eq_card, Twist.img_altInsert,
          Finset.filter_insert, hQ_def]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hj => hmem (Finset.mem_filter.mp hj).1)]
        · rfl
      have hinsval :
          (Twist.insPos (Idx.face n s j) j₁ hjface : ℕ)
            = P - (if m < j₁ then 1 else 0) := by
        rw [Twist.insPos_eq_card, Twist.img_face, ← hm_def,
          Finset.filter_erase, hP_def]
        split_ifs with h
        · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hms, h⟩)]
        · rw [Finset.erase_eq_of_notMem
            (show m ∉ (Idx.img n s).filter (· < j₁) from
              fun hm => h (Finset.mem_filter.mp hm).2)]
          exact (Nat.sub_zero _).symm
      have hPpos : (if m < j₁ then 1 else 0) ≤ P := by
        split_ifs with h
        · exact Nat.one_le_iff_ne_zero.mpr
            (Finset.card_ne_zero.mpr ⟨m, Finset.mem_filter.mpr ⟨hms, h⟩⟩)
        · exact Nat.zero_le _
      have htri : (if j₁ < m then 1 else 0) + (if m < j₁ then (1:ℕ) else 0) = 1 := by
        rcases lt_trichotomy j₁ m with h | h | h
        · simp [h, not_lt.mpr h.le]
        · exact absurd h hmj₁.symm
        · simp [h, not_lt.mpr h.le]
      rw [hjQ, hqP, hkval, hinsval,
        show P + (Q + (if j₁ < m then 1 else 0))
          = Q + (P - (if m < j₁ then 1 else 0)) + 1 from by omega, pow_succ]
      ring

end DhHd

section Homot

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)


def Twist.coeffL {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) : Twist.cochain R n d i →ₗ[R] R where
  toFun f := Twist.coeff R d f s a
  map_add' f g := Twist.coeff_add R d f g s a
  map_smul' r f := Twist.coeff_smul R d r f s a


def Twist.homot (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  ∑ s' : Idx n (i + 1),
    (Finsupp.lsum ℕ fun b =>
      if hb : Twist.negSupp n b.1 ≠ Finset.univ then
        (Twist.hj R d (Twist.posMin b.1 hb) i).comp
          ((LinearMap.single R _ s').comp (Finsupp.lsingle b))
      else 0).comp
    (LinearMap.proj s')

theorem Twist.homot_basis {i : ℕ} (s₀ : Idx n (i + 1))
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R) :
    Twist.homot R d i (Pi.single s₀ (Finsupp.single b₀ r))
      = if hb : Twist.negSupp n b₀.1 ≠ Finset.univ then
          Twist.hj R d (Twist.posMin b₀.1 hb) i
            (Pi.single s₀ (Finsupp.single b₀ r)) else 0 := by
  unfold Twist.homot
  rw [LinearMap.sum_apply,
    Finset.sum_eq_single s₀ (fun s' _ hne => by
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hne, map_zero])
      (fun h => absurd (Finset.mem_univ s₀) h)]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, Finsupp.lsum_single]
  split_ifs with hb
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.single_apply]
  · rfl

theorem Twist.coeff_homot {i : ℕ} (t : Idx n i)
    (a : Twist.MonExp n) (hsub : Twist.negSupp n a ⊆ Idx.img n t)
    (hne : Twist.negSupp n a ≠ Finset.univ)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d (Twist.homot R d i f) t a
      = Twist.coeff R d
          (Twist.hj R d (Twist.posMin a hne) i f) t a := by
  set j₁ := Twist.posMin a hne
  have hkey : (Twist.coeffL R d t a).comp (Twist.homot R d i)
      = (Twist.coeffL R d t a).comp (Twist.hj R d j₁ i) := by
    refine LinearMap.pi_ext' fun s₀ => Finsupp.lhom_ext fun b₀ r => ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    change Twist.coeff R d (Twist.homot R d i _) t a
      = Twist.coeff R d (Twist.hj R d j₁ i _) t a
    rw [Twist.homot_basis]
    have hvanish : ∀ j', a ≠ b₀.1 →
        Twist.coeff R d (Twist.hj R d j' i
          (Pi.single s₀ (Finsupp.single b₀ r))) t a = 0 := by
      intro j' hab
      by_cases hj't : j' ∈ Idx.img n t
      · exact Twist.coeff_hj_of_mem R d j' _ t a hj't
      · rw [Twist.coeff_hj R d j' _ t a hj't hsub, Twist.coeff_piSingle,
          ite_eq_right (fun h => hab h.2), smul_zero]
    by_cases hab : a = b₀.1
    · subst hab; rw [dite_eq_left hne]
    · split_ifs with hb
      · rw [hvanish _ hab, hvanish _ hab]
      · rw [Twist.coeff_zero, hvanish _ hab]
  exact congrFun (congrArg DFunLike.coe hkey) f

theorem Twist.subsingleton_cohomology_succ_of_le {i : ℕ} (hi : i + 2 ≤ n) :
    Subsingleton (Twist.H R n d (i + 1)) := by
  dsimp only [Twist.H]
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  rintro ⟨f, hf⟩
  refine Submodule.mem_comap.mpr ⟨Twist.homot R d i f, Twist.ext_coeff R d ?_⟩
  intro s a
  by_cases hok : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s
  · have hne : Twist.negSupp n a ≠ Finset.univ := fun h => by
      have := Finset.card_le_card (h ▸ hok.2)
      rw [Idx.card_img, Finset.card_univ, Fintype.card_fin] at this; omega
    set j₁ := Twist.posMin a hne
    have haj : j₁ ∉ Twist.negSupp n a := Twist.posMin_notMem_negSupp a hne
    rw [Twist.coeff_d]
    have hstep : ∀ j : Fin (i + 2),
        Twist.coeff R d (Twist.homot R d i f) (Idx.face n s j) a
          = Twist.coeff R d (Twist.hj R d j₁ i f)
              (Idx.face n s j) a := fun j => by
      by_cases hface : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j)
      · exact Twist.coeff_homot R d _ a hface hne f
      · rw [Twist.coeff_of_not _ _ _ _ _ hface,
          Twist.coeff_of_not _ _ _ _ _ hface]
    simp_rw [hstep]
    rw [← Twist.coeff_d]
    have hdf : Twist.d R n d (i + 1) f = 0 := (LinearMap.mem_ker).mp hf
    have key := Twist.dh_hd_coeff R d j₁ i s a hok.2 haj f
    rwa [hdf, map_zero, Twist.coeff_zero, add_zero] at key
  · rw [Twist.coeff, dite_eq_right hok, Twist.coeff, dite_eq_right hok]

end Homot

section HZero

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)


def Twist.vtx (j : Fin (n + 1)) : Idx n 0 :=
  ⟨fun _ => j, fun a b h => absurd h (by omega)⟩

theorem Twist.img_vtx (j : Fin (n + 1)) :
    Idx.img n (Twist.vtx j) = {j} := by
  rw [Idx.img, Twist.vtx]; ext x
  simp only [mem_image, mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem Twist.eq_vtx (t : Idx n 0) :
    t = Twist.vtx (t.1 0) := by
  exact Subtype.ext (funext fun p => Fin.fin_one_eq_zero p ▸ rfl)

scoped instance Twist.mon_empty_finite :
    Finite (Twist.Mon n d ∅) := by
  by_cases hd : 0 ≤ d
  · refine Finite.of_injective
      (β := Fin (n + 1) → Fin (d.toNat + 1))
      (fun a j => ⟨(a.1 j).toNat, ?_⟩) ?_
    · have hnn : ∀ k, 0 ≤ a.1 k := fun k => not_lt.mp fun h =>
        (Finset.notMem_empty k) (a.2.2 ((Twist.mem_negSupp n).mpr h))
      have hle : a.1 j ≤ d := (Finset.single_le_sum (fun k _ => hnn k)
        (Finset.mem_univ j)).trans_eq a.2.1
      omega
    · intro a b hab
      refine Subtype.ext (funext fun j => ?_)
      have hnn_a : 0 ≤ a.1 j := not_lt.mp fun h =>
        (Finset.notMem_empty j) (a.2.2 ((Twist.mem_negSupp n).mpr h))
      have hnn_b : 0 ≤ b.1 j := not_lt.mp fun h =>
        (Finset.notMem_empty j) (b.2.2 ((Twist.mem_negSupp n).mpr h))
      have := congrFun hab j; simp only [Fin.mk.injEq] at this; omega
  · have : IsEmpty (Twist.Mon n d ∅) := ⟨fun a => hd
      ((Finset.sum_nonneg fun k _ => not_lt.mp fun h =>
        (Finset.notMem_empty k) (a.2.2 ((Twist.mem_negSupp n).mpr h))).trans_eq a.2.1)⟩
    infer_instance


def Twist.constSec :
    (Twist.Mon n d ∅ →₀ R) →ₗ[R] Twist.cochain R n d 0 :=
  LinearMap.pi fun _s =>
    Finsupp.lmapDomain R R (Twist.Mon.incl n d (Finset.empty_subset _))

theorem Twist.coeff_constSec (g : Twist.Mon n d ∅ →₀ R)
    (t : Idx n 0) (a : Twist.MonExp n) :
    Twist.coeff R d (Twist.constSec R d g) t a
      = if h : (∑ j, a j = d ∧ Twist.negSupp n a = ∅) then g ⟨a, h.1, h.2.le⟩
        else 0 := by
  rw [Twist.coeff, Twist.constSec, LinearMap.pi_apply, Finsupp.lmapDomain_apply]
  split_ifs with h1 h2 h3
  · have key : (⟨a, h1⟩ : Twist.Mon n d (Idx.img n t))
        = Twist.Mon.incl n d (Finset.empty_subset _) ⟨a, h2.1, h2.2.le⟩ := rfl
    erw [key, Finsupp.mapDomain_apply_of_injective (Twist.Mon.incl_injective n d _)]
  · erw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨b, hb⟩
    refine h2 ⟨h1.1, ?_⟩
    have : b.1 = a := congrArg Subtype.val hb
    exact this ▸ Finset.subset_empty.mp b.2.2
  · exact absurd ⟨h3.1, h3.2.le.trans (Finset.empty_subset _)⟩ h1
  · rfl

theorem Twist.constSec_mem_ker (g : Twist.Mon n d ∅ →₀ R) :
    Twist.constSec R d g ∈ LinearMap.ker (Twist.d R n d 0) := by
  rw [LinearMap.mem_ker]
  refine Twist.ext_coeff R d fun s a => ?_
  rw [Twist.coeff_d, Fin.sum_univ_two, Twist.coeff_constSec,
    Twist.coeff_constSec, Twist.coeff_zero]
  split_ifs <;>
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, add_neg_cancel, smul_zero, add_zero]

theorem Twist.ker_edge {f : Twist.cochain R n d 0}
    (hf : f ∈ LinearMap.ker (Twist.d R n d 0))
    (j k : Fin (n + 1)) (a : Twist.MonExp n) :
    Twist.coeff R d f (Twist.vtx j) a
      = Twist.coeff R d f (Twist.vtx k) a := by
  have aux : ∀ x y : Fin (n + 1), x < y →
      Twist.coeff R d f (Twist.vtx x) a
        = Twist.coeff R d f (Twist.vtx y) a := by
    intro x y hxy
    set s : Idx n 1 := ⟨![x, y], by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (Nat.lt_irrefl 0 hab).elim
      · exact hxy
      · exact (Nat.not_lt_zero 1 hab).elim
      · exact (Nat.lt_irrefl 1 hab).elim⟩
    have hf0 : (Idx.face n s 0) = Twist.vtx y :=
      Subtype.ext (funext fun p => Fin.fin_one_eq_zero p ▸ rfl)
    have hf1 : (Idx.face n s 1) = Twist.vtx x :=
      Subtype.ext (funext fun p => Fin.fin_one_eq_zero p ▸ rfl)
    have hd0 : Twist.coeff R d (Twist.d R n d 0 f) s a = 0 := by
      rw [(LinearMap.mem_ker).mp hf, Twist.coeff_zero]
    rw [Twist.coeff_d, Fin.sum_univ_two] at hd0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      hf0, hf1] at hd0
    exact (add_neg_eq_zero.mp hd0).symm
  rcases lt_trichotomy j k with h | rfl | h
  · exact aux j k h
  · rfl
  · exact (aux k j h).symm

theorem Twist.H_zero_finite (hn : 1 ≤ n) :
    Module.Finite R (Twist.H R n d 0) := by
  have : Module.Finite R (Twist.Mon n d ∅ →₀ R) := Module.Finite.finsupp
  refine Module.Finite.of_surjective
    (show (Twist.Mon n d ∅ →₀ R) →ₗ[R] Twist.H R n d 0 from
      (Twist.constSec R d).codRestrict
        (LinearMap.ker (Twist.d R n d 0))
        (Twist.constSec_mem_ker R d))
    ?_
  intro x
  obtain ⟨f, hf⟩ := x
  refine ⟨Finsupp.comapDomain (Twist.Mon.incl n d (Finset.empty_subset _))
    (f (Twist.vtx 0))
    (Set.injOn_of_injective (Twist.Mon.incl_injective n d _)),
    Subtype.ext (Twist.ext_coeff R d fun t a => ?_)⟩
  change Twist.coeff R d (Twist.constSec R d _) t a
    = Twist.coeff R d f t a
  rw [Twist.coeff_constSec]
  split_ifs with hok
  · erw [Finsupp.comapDomain_apply,
      show Twist.Mon.incl n d (Finset.empty_subset _) ⟨a, hok.1, hok.2.le⟩
        = (⟨a, hok.1, hok.2.le.trans (Finset.empty_subset _)⟩ :
          Twist.Mon n d (Idx.img n (Twist.vtx 0))) from rfl,
      ← Twist.coeff_eq R d f (Twist.vtx 0),
      Twist.eq_vtx t, Twist.ker_edge R d hf]
  · by_cases hokt : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n t
    · have hns : Twist.negSupp n a ⊆ {t.1 0} := by
        rw [← Twist.img_vtx (t.1 0), ← Twist.eq_vtx t]; exact hokt.2
      have hne : Twist.negSupp n a ≠ ∅ := fun h => hok ⟨hokt.1, h⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k ≠ t.1 0 :=
        Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) (t.1 0)
      rw [Twist.eq_vtx t, Twist.ker_edge R d hf (t.1 0) k,
        Twist.coeff_of_not]
      rw [Twist.img_vtx]
      exact fun h => hk ((Finset.mem_singleton.mp
        (h (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)).symm.trans
        (Finset.mem_singleton.mp (hns (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)))
    · rw [Twist.coeff, dite_eq_right hokt]

end HZero

section HN

variable {m : ℕ} (R : Type u) [CommRing R] (d : ℤ)


def Twist.sfull : Idx (m + 1) (m + 1) := ⟨id, strictMono_id⟩

theorem Twist.img_sfull :
    Idx.img (m + 1) (Twist.sfull (m := m)) = Finset.univ := by
  simp [Idx.img, Twist.sfull, Finset.image_id]

theorem Twist.eq_sfull (s : Idx (m + 1) (m + 1)) :
    s = Twist.sfull := by
  apply Twist.idx_eq_of_img
  rw [Twist.img_sfull, ← Finset.card_eq_iff_eq_univ, Idx.card_img,
    Fintype.card_fin]

scoped instance Twist.mon_allNeg_finite :
    Finite {b : Twist.Mon (m + 1) d
      (Idx.img (m + 1) (Twist.sfull (m := m))) //
      Twist.negSupp (m + 1) b.1 = Finset.univ} := by
  have hall : ∀ (a : {b : Twist.Mon (m + 1) d
      (Idx.img (m + 1) (Twist.sfull (m := m))) //
      Twist.negSupp (m + 1) b.1 = Finset.univ}) k, a.1.1 k < 0 := fun a k =>
    (Twist.mem_negSupp (m + 1)).mp (by rw [a.2]; exact Finset.mem_univ k)
  refine Finite.of_injective (β := Fin (m + 2) → Fin ((-d).toNat + 1))
    (fun a j => ⟨(-1 - a.1.1 j).toNat, by
      have hbound : ∑ k, (-1 - a.1.1 k) = -(m + 2 : ℤ) - d := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          a.1.2.1]; ring
      have hle : -1 - a.1.1 j ≤ ∑ k, (-1 - a.1.1 k) := by
        have := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (m + 2))))
          (f := fun k => (-1 : ℤ) - a.1.1 k)
          (fun k _ => by have := hall a k; omega) (Finset.mem_univ j)
        simpa using this
      have := hall a j; omega⟩)
    (fun a b hab => Subtype.ext (Subtype.ext (funext fun j => by
      have ha := hall a j; have hb := hall b j
      have := congrFun hab j; simp only [Fin.mk.injEq] at this; omega)))

theorem Twist.basis_mem_range
    (b : Twist.Mon (m + 1) d
      (Idx.img (m + 1) (Twist.sfull (m := m))))
    (hb : Twist.negSupp (m + 1) b.1 ≠ Finset.univ) (r : R) :
    Pi.single (Twist.sfull (m := m)) (Finsupp.single b r)
      ∈ LinearMap.range (Twist.d R (m + 1) d m) := by
  set j₁ := Twist.posMin b.1 hb
  have haj : j₁ ∉ Twist.negSupp (m + 1) b.1 := Twist.posMin_notMem_negSupp b.1 hb
  set e : Twist.cochain R (m + 1) d (m + 1) :=
    Pi.single Twist.sfull (Finsupp.single b r)
  refine ⟨Twist.hj R d j₁ m e, Twist.ext_coeff R d fun s a => ?_⟩
  rw [Twist.eq_sfull s]
  have hsub : Twist.negSupp (m + 1) a
      ⊆ Idx.img (m + 1) (Twist.sfull (m := m)) := by
    rw [Twist.img_sfull]; exact Finset.subset_univ _
  have hde : Twist.d R (m + 1) d (m + 1) e = 0 :=
    (Twist.cochain_subsingleton_of_lt R (m + 1) d (by omega)).elim _ 0
  by_cases hajneg : j₁ ∈ Twist.negSupp (m + 1) a
  · have hab : a ≠ b.1 := fun h => haj (h ▸ hajneg)
    rw [Twist.coeff_d, Finset.sum_eq_zero, Twist.coeff_piSingle,
      ite_eq_right (fun h => hab h.2)]
    intro j _
    by_cases hjf : j₁ ∈ Idx.img (m + 1)
        (Idx.face (m + 1) Twist.sfull j)
    · rw [Twist.coeff_hj_of_mem R d j₁ e _ a hjf, smul_zero]
    · rw [Twist.coeff_of_not _ _ _ _ _ (fun h => hjf (h hajneg)), smul_zero]
  · have key := Twist.dh_hd_coeff R d j₁ m Twist.sfull a hsub hajneg e
    rwa [hde, map_zero, Twist.coeff_zero, add_zero] at key

theorem Twist.H_top_finite :
    Module.Finite R (Twist.H R (m + 1) d (m + 1)) := by
  set K := LinearMap.ker (Twist.d R (m + 1) d (m + 1))
  set Q := (LinearMap.range (Twist.d R (m + 1) d m)).comap K.subtype
  set S := {b : Twist.Mon (m + 1) d
    (Idx.img (m + 1) (Twist.sfull (m := m))) //
    Twist.negSupp (m + 1) b.1 = Finset.univ}
  have : Module.Finite R (S →₀ R) := Module.Finite.finsupp
  have hKtop : ∀ x, x ∈ K := fun x => LinearMap.mem_ker.mpr
    ((Twist.cochain_subsingleton_of_lt R (m + 1) d (by omega)).elim _ 0)
  refine Module.Finite.of_surjective
    (show (S →₀ R) →ₗ[R] Twist.H R (m + 1) d (m + 1) from
      Q.mkQ.comp ((Finsupp.lsum ℕ fun b : S =>
        (LinearMap.single R _ (Twist.sfull (m := m))).comp
          (Finsupp.lsingle b.1)).codRestrict K (fun g => hKtop _))) ?_
  intro x
  obtain ⟨⟨f, hf⟩, rfl⟩ := Q.mkQ_surjective x
  have hfeq : f = Pi.single (Twist.sfull (m := m)) (f Twist.sfull) := by
    funext s; rw [Twist.eq_sfull s, Pi.single_eq_same]
  set g := Finsupp.comapDomain (Subtype.val : S → _) (f Twist.sfull)
    (Set.injOn_of_injective Subtype.val_injective) with hg_def
  refine ⟨g, ?_⟩
  change Q.mkQ (LinearMap.codRestrict K _ _ g) = Q.mkQ ⟨f, hf⟩
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
    LinearMap.codRestrict_apply]
  set L : Twist.Sec R (m + 1) d (Idx.img (m + 1) Twist.sfull)
      →ₗ[R] Twist.cochain R (m + 1) d (m + 1) :=
    LinearMap.single R
      (fun s => Twist.Sec R (m + 1) d (Idx.img (m + 1) s))
      (Twist.sfull (m := m)) with hL_def
  have hstep : (Finsupp.lsum ℕ fun b : S => L.comp (Finsupp.lsingle b.1))
      = L.comp (Finsupp.lmapDomain R R (Subtype.val : S → _)) :=
    Finsupp.lhom_ext fun b r => by
      rw [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.comp_apply,
        Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [show (Finsupp.lsum ℕ fun b : S =>
      (LinearMap.single R _ (Twist.sfull (m := m))).comp (Finsupp.lsingle b.1)) g
      = (Finsupp.lsum ℕ fun b : S => L.comp (Finsupp.lsingle b.1)) g from rfl, hstep,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply, ← neg_sub]
  refine neg_mem ?_
  have hdiff : (f : Twist.cochain R (m + 1) d (m + 1))
      - L (Finsupp.mapDomain Subtype.val g)
      = L ((f Twist.sfull).filter
          (fun b => Twist.negSupp (m + 1) b.1 ≠ Finset.univ)) := by
    conv_lhs => rw [hfeq]
    rw [hL_def, LinearMap.single_apply, LinearMap.single_apply, ← Pi.single_sub]
    congr 1
    refine Finsupp.ext fun b => ?_
    rw [Finsupp.sub_apply, Finsupp.filter_apply]
    by_cases hb : Twist.negSupp (m + 1) b.1 = Finset.univ
    · rw [ite_eq_right (not_not.mpr hb), sub_eq_zero]
      have hkey : b = (Subtype.val : S → _) ⟨b, hb⟩ := rfl
      rw [hkey, Finsupp.mapDomain_apply_of_injective Subtype.val_injective, hg_def,
        Finsupp.comapDomain_apply]
    · rw [ite_eq_left hb, Finsupp.mapDomain_of_notMem_range, sub_zero]
      rintro ⟨c, hc⟩; exact hb (hc ▸ c.2)
  rw [hdiff, show ((f Twist.sfull).filter
      (fun b => Twist.negSupp (m + 1) b.1 ≠ Finset.univ))
        = ((f Twist.sfull).filter
      (fun b => Twist.negSupp (m + 1) b.1 ≠ Finset.univ)).sum Finsupp.single from
    (Finsupp.sum_single _).symm,
    map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun b hbsup => ?_
  rw [hL_def, LinearMap.single_apply]
  have hb : Twist.negSupp (m + 1) b.1 ≠ Finset.univ := by
    by_contra h
    exact hbsup (Finsupp.filter_apply_neg _ _ (fun hne => hne h))
  exact Twist.basis_mem_range R d b hb _

end HN

section Headline

variable (R : Type u) [CommRing R]

scoped instance Twist.mon_zero_finite (d : ℤ) (I : Finset (Fin 1)) :
    Finite (Twist.Mon 0 d I) :=
  Finite.of_injective (fun _ => (0 : Unit)) (fun a b _ => Subtype.ext
    (funext fun j => by
      have ha := a.2.1; have hb := b.2.1
      rw [Fin.sum_univ_one] at ha hb
      rw [Fin.fin_one_eq_zero j, ha, hb]))

theorem Twist.finite_of_subsingleton (n : ℕ) (d : ℤ) (i : ℕ)
    (h : Subsingleton (Twist.H R n d i)) :
    Module.Finite R (Twist.H R n d i) :=
  ⟨⟨∅, by rw [Submodule.eq_top_iff']; exact fun x => h.elim x 0 ▸ Submodule.zero_mem _⟩⟩

theorem Twist.finite_cohomology (n : ℕ) (d : ℤ) (i : ℕ) :
    Module.Finite R (Twist.H R n d i) := by
  rcases n with _ | m
  · rcases i with _ | j
    · have hsrc : Module.Finite R (Twist.cochain R 0 d 0) := by
        dsimp only [Twist.cochain]; infer_instance
      exact Module.Finite.of_surjective
        (show Twist.cochain R 0 d 0 →ₗ[R] Twist.H R 0 d 0 from
          LinearMap.id.codRestrict (LinearMap.ker (Twist.d R 0 d 0))
            (fun x => LinearMap.mem_ker.mpr
              ((Twist.cochain_subsingleton_of_lt R 0 d Nat.zero_lt_one).elim _ 0)))
        (fun ⟨x, hx⟩ => ⟨x, rfl⟩)
    · exact Twist.finite_of_subsingleton R 0 d (j + 1)
        (Twist.subsingleton_cohomology_of_lt R 0 d (Nat.succ_pos j))
  · rcases i with _ | j
    · exact Twist.H_zero_finite R d (Nat.succ_pos m)
    rcases lt_trichotomy (j + 1) (m + 1) with hlt | heq | hgt
    · exact Twist.finite_of_subsingleton R (m + 1) d (j + 1)
        (Twist.subsingleton_cohomology_succ_of_le (n := m + 1) R d (i := j) (by omega))
    · obtain rfl : j = m := Nat.succ_injective heq
      exact Twist.H_top_finite R d
    · exact Twist.finite_of_subsingleton R (m + 1) d (j + 1)
        (Twist.subsingleton_cohomology_of_lt R (m + 1) d hgt)

end Headline

end ProjSpaceCech

end
end ProjSpaceCech_Twist_finite_cohomology
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Cech
open AlgebraicCurves.Cohomology.Cech.Proofs
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology
universe u

open Finset Function

open AlgebraicCurves.Cohomology.Cech.Proofs in
theorem ProjSpaceCech.Twist.finite_cohomology (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (i
    : ℕ) :
    Module.Finite R (ProjSpaceCech.Twist.H R n d i) :=
  ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.finite_cohomology R n d i
end

end Src_DotTwoNeronPort250
