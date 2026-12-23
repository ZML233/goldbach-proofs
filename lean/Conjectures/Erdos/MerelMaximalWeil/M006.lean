import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Topology.Sheaves.Stalks

section Src_DotTwoGroupLikePort03

section

namespace AbelianVarieties
namespace NOSProofs
namespace HopfIdealQuotients
universe u v

open scoped TensorProduct

end HopfIdealQuotients
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HopfIdealQuotients
universe u v
open scoped TensorProduct
theorem HopfAlgebra.exists_hopfAlgebra_bialgHom_surjective_ker_eq_of_hopfIdeal
    {F : Type u} [Field F] {A : Type v} [CommRing A] [HopfAlgebra F A] (I : Ideal A)
    (hcomul : ∀ a ∈ I, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F I) (Ideal.Quotient.mkₐ F I)
      (Coalgebra.comul (R := F) a) = 0)
    (hcounit : ∀ a ∈ I, Coalgebra.counit (R := F) a = 0)
    (hanti : ∀ a ∈ I, HopfAlgebraStruct.antipode (R := F) a ∈ I) :
    ∃ (A' : Type v) (_ : CommRing A') (_ : HopfAlgebra F A') (π : A →ₐc[F] A'),
      Function.Surjective π ∧
      RingHom.ker (π : A →+* A') = I ∧
      (Coalgebra.IsCocomm F A → Coalgebra.IsCocomm F A') ∧
      (Module.Finite F A → Module.Finite F A') ∧
      (∀ (T : Type v) [CommRing T] [Algebra F T] (φ : A →ₐ[F] T),
        I ≤ RingHom.ker (φ : A →+* T) → ∃! φ' : A' →ₐ[F] T, φ'.comp (π : A →ₐ[F] A') = φ) := by
  have : I.IsHopfIdeal F :=
    { counit_eq_zero := fun {x} hx => hcounit x hx
      map_mkQ_comul_eq_zero := fun {x} hx => hcomul x hx
      antipode_mem := fun {x} hx => hanti x hx }
  let hH : HopfAlgebra F (A ⧸ I) := inferInstance
  let π : A →ₐc[F] (A ⧸ I) := Bialgebra.Quotient.mkBialgHom (R := F) I
  have hπ : ∀ a : A, π a = Ideal.Quotient.mk I a := fun a => rfl
  have hπalg : (π : A →ₐ[F] (A ⧸ I)) = Ideal.Quotient.mkₐ F I := by ext a; rfl
  refine ⟨A ⧸ I, inferInstance, hH, π, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨a, hπ a⟩
  · ext a
    rw [RingHom.mem_ker]
    change π a = 0 ↔ a ∈ I
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
  · intro hco
    refine ⟨?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change TensorProduct.comm F (A ⧸ I) (A ⧸ I)
      (Coalgebra.comul (R := F) (Ideal.Quotient.mk I a)) =
        Coalgebra.comul (R := F) (Ideal.Quotient.mk I a)
    rw [Bialgebra.Quotient.comul_mk, ← TensorProduct.map_comm, Coalgebra.comm_comul]
  · intro hfin
    exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ F I).toLinearMap
        (Ideal.Quotient.mkₐ_surjective F I)
  · intro T _ _ φ hφ
    refine ⟨Ideal.Quotient.liftₐ I φ (fun a ha => hφ ha), ?_, ?_⟩
    · rw [hπalg]; ext a; rfl
    · intro ψ hψ
      apply Ideal.Quotient.algHom_ext
      rw [← hπalg, hψ]
      ext a; rfl
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace SubalgebraTensorQuotients
open scoped TensorProduct

universe u v

namespace TensorTorsor

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (K : Subalgebra k H)

def J : Ideal H := Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}

abbrev Q : Type v := H ⧸ J K

def π : H →ₐ[k] Q K := Ideal.Quotient.mkₐ k (J K)

theorem π_eq_algebraMap_counit_of_mem {x : H} (hx : x ∈ K) :
    π K x = algebraMap k (Q K) (Coalgebra.counit (R := k) x) := by
  have hmem : x - algebraMap k H (Coalgebra.counit (R := k) x) ∈ J K := by
    apply Ideal.subset_span
    refine ⟨K.sub_mem hx (K.algebraMap_mem _), ?_⟩
    rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
  have h0 : π K (x - algebraMap k H (Coalgebra.counit (R := k) x)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
  exact h0

noncomputable def mapKₐ : H ⊗[k] H →ₐ[k] H ⊗[↥K] H :=
  Algebra.TensorProduct.mapOfCompatibleSMul ↥K k k H H

noncomputable def mapK : H ⊗[k] H →ₗ[k] H ⊗[↥K] H := (mapKₐ K).toLinearMap

@[local simp] theorem mapK_tmul (x y : H) :
    mapK K (x ⊗ₜ[k] y) = x ⊗ₜ[↥K] y := rfl

noncomputable def ψ₀ : H →ₐ[k] H ⊗[↥K] H :=
  (mapKₐ K).comp ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom k H) (AlgHom.id k H)).comp
      (Bialgebra.comulAlgHom k H))

theorem ψ₀_apply (c : H) :
    ψ₀ K c = mapK K ((HopfAlgebra.antipode k).rTensor H (Coalgebra.comul (R := k) c)) := by
  simp only [ψ₀, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  change mapK K (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom k H) (AlgHom.id k H)
      (Coalgebra.comul c)) = _
  congr 1

theorem ψ₀_eq_zero_of_mem {a : H} (ha : a ∈ K) (hε : Coalgebra.counit (R := k) a = 0)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    ψ₀ K a = 0 := by
  have key : ∀ t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b},
      mapK K ((HopfAlgebra.antipode k).rTensor H t)
        = (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H t)) ⊗ₜ[↥K] (1 : H) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, _, y, hy, rfl⟩ := ht
      simp only [LinearMap.rTensor_tmul, mapK_tmul, LinearMap.mul'_apply]
      rw [show (HopfAlgebra.antipode k x) ⊗ₜ[↥K] y = (HopfAlgebra.antipode k x) ⊗ₜ[↥K] ((⟨y, hy⟩ :
          ↥K) • (1 : H)) by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one]]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Subalgebra.smul_def, smul_eq_mul,
          mul_comm]
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add s t _ _ hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    | smul c t _ ht => simp only [map_smul, ht, TensorProduct.smul_tmul']
  rw [ψ₀_apply, key _ (hΔ a ha), HopfAlgebra.mul_antipode_rTensor_comul_apply, hε, map_zero,
    TensorProduct.zero_tmul]

variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

abbrev C : Type v := H ⊗[k] Q K

noncomputable def θ : H ⊗[k] H →ₐ[k] C K := Algebra.TensorProduct.map (AlgHom.id k H) (π K)

@[local simp] theorem θ_tmul (x y : H) : θ K (x ⊗ₜ[k] y) = x ⊗ₜ[k] π K y := rfl

theorem θ_eq_of_mem_span (t : H ⊗[k] H)
    (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    θ K t = (TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H t)) ⊗ₜ[k] (1 : Q
        K) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, _, y, hy, rfl⟩ := ht
    simp only [θ_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rw [π_eq_algebraMap_counit_of_mem K hy, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add s t _ _ hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  | smul c t _ ht => simp only [map_smul, ht, TensorProduct.smul_tmul']

include hΔ in
theorem θ_comul_of_mem {a : H} (ha : a ∈ K) : θ K (Coalgebra.comul (R := k) a) = a ⊗ₜ[k] (1 : Q K)
    := by
  rw [θ_eq_of_mem_span K _ (hΔ a ha), Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul,
      one_smul]

noncomputable def g : H →ₐ[↥K] C K :=
  { ((θ K).comp (Bialgebra.comulAlgHom k H)).toRingHom with
    commutes' := fun a => by
      change θ K (Coalgebra.comul (R := k) (a : H)) = algebraMap (↥K) (C K) a
      rw [θ_comul_of_mem K hΔ a.2]
      rfl }

theorem g_apply (h : H) : g K hΔ h = θ K (Coalgebra.comul (R := k) h) := rfl

noncomputable def β : H ⊗[↥K] H →ₐ[H] C K :=
  Algebra.TensorProduct.lift (Algebra.ofId H (C K)) (g K hΔ) (fun _ _ => Commute.all _ _)

theorem β_tmul (x y : H) : β K hΔ (x ⊗ₜ[↥K] y) = (x ⊗ₜ[k] (1 : Q K)) * θ K (Coalgebra.comul (R :=
    k) y) := by
  rw [β, Algebra.TensorProduct.lift_tmul]
  rfl

noncomputable def ψ : Q K →ₐ[k] H ⊗[↥K] H :=
  Ideal.Quotient.liftₐ (J K) (ψ₀ K) (fun a ha => by
    have hle : J K ≤ RingHom.ker (ψ₀ K).toRingHom := by
      rw [J, Ideal.span_le]
      rintro x ⟨hxK, hxε⟩
      exact ψ₀_eq_zero_of_mem K hxK hxε hΔ
    exact hle ha)

theorem ψ_π (c : H) : ψ K hΔ (π K c) = ψ₀ K c := rfl

noncomputable def δ : C K →ₐ[H] H ⊗[↥K] H :=
  Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[↥K] H)) (ψ K hΔ) (fun _ _ => Commute.all _ _)

theorem δ_tmul (x c : H) : δ K hΔ (x ⊗ₜ[k] π K c) = x • ψ₀ K c := by
  rw [δ, Algebra.TensorProduct.lift_tmul, ψ_π, Algebra.ofId_apply]
  exact (Algebra.smul_def x (ψ₀ K c)).symm

omit [HopfAlgebra k H] in
theorem assoc_symm_lTensor_rTensor_assoc [Module k H] (f : H →ₗ[k] H) :
    (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ (f.rTensor H).lTensor H ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap = (f.lTensor H).rTensor H := by
  apply TensorProduct.ext_threefold
  intro x y z
  rfl

theorem smul_mapK (x : H) (s : H ⊗[k] H) :
    x • mapK K s = mapK K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm (x
        ⊗ₜ[k] s))) := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [mapK_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply]
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  | add s t hs ht => simp only [map_add, smul_add, hs, ht, TensorProduct.tmul_add]

theorem δ_θ (t : H ⊗[k] H) :
    δ K hΔ (θ K t) = mapK K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((((HopfAlgebra.antipode k).rTensor H) ∘ₗ Coalgebra.comul).lTensor H t))) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [θ_tmul, δ_tmul, ψ₀_apply, smul_mapK]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

theorem sweedler₁ (h : H) :
    (LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((((HopfAlgebra.antipode k).rTensor H) ∘ₗ Coalgebra.comul).lTensor H (Coalgebra.comul (R :=
          k) h)))
      = (1 : H) ⊗ₜ[k] h := by
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← Coalgebra.coassoc_apply]
  have h1 := LinearMap.congr_fun (assoc_symm_lTensor_rTensor_assoc (k := k) (H := H)
      (HopfAlgebra.antipode k))
    ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
  rw [h1, ← LinearMap.comp_apply (f := (LinearMap.mul' k H).rTensor H), ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (f := ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).lTensor
        H).rTensor H),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul,
    LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

theorem δ_β_includeRight (h : H) : δ K hΔ (β K hΔ ((1 : H) ⊗ₜ[↥K] h)) = (1 : H) ⊗ₜ[↥K] h := by
  rw [β_tmul, show ((1 : H) ⊗ₜ[k] (1 : Q K)) = 1 from rfl, one_mul, δ_θ, sweedler₁, mapK_tmul]

theorem sweedler₂ (c : H) :
    (LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
      ((Coalgebra.comul (R := k)).lTensor H (((HopfAlgebra.antipode k).rTensor H) (Coalgebra.comul
          (R := k) c))))
      = (1 : H) ⊗ₜ[k] c := by
  have e1 : (Coalgebra.comul (R := k)).lTensor H (((HopfAlgebra.antipode k).rTensor H)
      (Coalgebra.comul (R := k) c))
      = ((HopfAlgebra.antipode k).rTensor (H ⊗[k] H)) ((Coalgebra.comul (R := k)).lTensor H
          (Coalgebra.comul (R := k) c)) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (g := (Coalgebra.comul (R := k)).lTensor H),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  rw [e1, ← Coalgebra.coassoc_apply]
  have e2 : ∀ t : (H ⊗[k] H) ⊗[k] H, (TensorProduct.assoc k H H H).symm
      (((HopfAlgebra.antipode k).rTensor (H ⊗[k] H)) (TensorProduct.assoc k H H H t))
      = ((HopfAlgebra.antipode k).rTensor H).rTensor H t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul s z =>
      induction s using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [e2, ← LinearMap.comp_apply (f := (LinearMap.mul' k H).rTensor H), ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (f := ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).rTensor
        H).rTensor H),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul,
    LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

theorem β_mapK (x y : H) : β K hΔ (mapK K (x ⊗ₜ[k] y)) = (x ⊗ₜ[k] (1 : Q K)) * θ K (Coalgebra.comul
    (R := k) y) := by
  rw [mapK_tmul, β_tmul]

theorem β_ψ₀ (c : H) : β K hΔ (ψ₀ K c) = (1 : H) ⊗ₜ[k] π K c := by
  rw [ψ₀_apply]
  have hgen : ∀ s : H ⊗[k] H, β K hΔ (mapK K s)
      = θ K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm
          ((Coalgebra.comul (R := k)).lTensor H s))) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      rw [β_mapK, LinearMap.lTensor_tmul]
      have : ∀ w : H ⊗[k] H, (x ⊗ₜ[k] (1 : Q K)) * θ K w
          = θ K ((LinearMap.mul' k H).rTensor H ((TensorProduct.assoc k H H H).symm (x ⊗ₜ[k] w)))
              := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          rw [θ_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, θ_tmul]
        | add a b ha hb => simp only [map_add, mul_add, ha, hb, TensorProduct.tmul_add]
      exact this _
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [hgen, sweedler₂, θ_tmul]

theorem β_δ_includeRight (c : H) : β K hΔ (δ K hΔ ((1 : H) ⊗ₜ[k] π K c)) = (1 : H) ⊗ₜ[k] π K c := by
  rw [δ_tmul, one_smul, β_ψ₀]

theorem δ_comp_β : (δ K hΔ).comp (β K hΔ) = AlgHom.id H (H ⊗[↥K] H) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply AlgHom.ext
    intro h
    change δ K hΔ (β K hΔ ((1 : H) ⊗ₜ[↥K] h)) = (1 : H) ⊗ₜ[↥K] h
    exact δ_β_includeRight K hΔ h

theorem β_comp_δ : (β K hΔ).comp (δ K hΔ) = AlgHom.id H (C K) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro c
    change β K hΔ (δ K hΔ ((1 : H) ⊗ₜ[k] π K c)) = (1 : H) ⊗ₜ[k] π K c
    exact β_δ_includeRight K hΔ c

noncomputable def βEquiv : (H ⊗[↥K] H) ≃ₐ[H] C K :=
  AlgEquiv.ofAlgHom (β K hΔ) (δ K hΔ) (β_comp_δ K hΔ) (δ_comp_β K hΔ)

end TensorTorsor

end SubalgebraTensorQuotients
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SubalgebraTensorQuotients
open scoped TensorProduct
universe u v
theorem HopfAlgebra.exists_algEquiv_subalgebraTensor_tensorQuotient_of_comul_mem_span
    {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) :
    ∃ β : (H ⊗[↥K] H) ≃ₐ[H]
        (H ⊗[k] (H ⧸ Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0})),
      ∀ h₁ h₂ : H, β (h₁ ⊗ₜ[↥K] h₂) =
        (h₁ ⊗ₜ[k] (1 : H ⧸ Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0})) *
          Algebra.TensorProduct.map (AlgHom.id k H)
            (Ideal.Quotient.mkₐ k (Ideal.span {x : H | x ∈ K ∧ Coalgebra.counit (R := k) x = 0}))
            (Coalgebra.comul (R := k) h₂) :=
  ⟨TensorTorsor.βEquiv K hΔ, fun h₁ h₂ => TensorTorsor.β_tmul K hΔ h₁ h₂⟩
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace HopfSubalgebraQuotients
open scoped TensorProduct

universe u v w

namespace AugmentationIdeal
variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

noncomputable def ee : H ⊗[k] H →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.counit (R := k) (A := H)) (Coalgebra.counit (R := k) (A := H))

theorem ee_tmul (a b : H) : ee (k := k) (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) a *
    Coalgebra.counit (R := k) b := by
  rfl

theorem ee_comul (a : H) : ee (k := k) (Coalgebra.comul (R := k) a) = Coalgebra.counit (R := k) a
    := by
  have h1 : TensorProduct.map (Coalgebra.counit (R := k) (A := H)) (Coalgebra.counit (R := k) (A :=
      H))
      (Coalgebra.comul (R := k) a) = (1 : k) ⊗ₜ[k] Coalgebra.counit (R := k) a := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.lTensor_tmul]
  change (TensorProduct.lid k k)
    (TensorProduct.map (Coalgebra.counit (R := k)) (Coalgebra.counit (R := k))
      (Coalgebra.comul (R := k) a)) = Coalgebra.counit (R := k) a
  rw [h1, TensorProduct.lid_tmul, one_smul]

theorem map_eq_of_mem_span (K' : Subalgebra k H) {B : Type w} [CommRing B] [Algebra k B] (φ : H
    →ₐ[k] B)
    (hφ : ∀ x ∈ K', φ x = algebraMap k B (Coalgebra.counit (R := k) x))
    {t : H ⊗[k] H} (ht : t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) :
    Algebra.TensorProduct.map φ φ t = ee (k := k) t • (1 : B ⊗[k] B) := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [Algebra.TensorProduct.map_tmul, hφ a ha, hφ b hb, ee_tmul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
            TensorProduct.tmul_smul,
        smul_smul, mul_comm, Algebra.TensorProduct.one_def]
  | zero => simp only [map_zero, zero_smul]
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, add_smul]
  | smul c x _ hx => rw [map_smul, hx, map_smul, smul_eq_mul, mul_smul]

end AugmentationIdeal

end HopfSubalgebraQuotients
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.HopfSubalgebraQuotients
open scoped TensorProduct
universe u v w
theorem
    HopfAlgebra.exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K' : Subalgebra k H)
    (hΔ' : ∀ x ∈ K', Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b})
    (hS' : ∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') :
    ∃ (Hb : Type v) (_ : CommRing Hb) (_ : HopfAlgebra k Hb) (π : H →ₐc[k] Hb),
      Function.Surjective π ∧
      RingHom.ker (π : H →+* Hb) = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} ∧
      (∀ x : H, Coalgebra.counit (R := k) (π x) = Coalgebra.counit (R := k) x) ∧
      (∀ x : H, π (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (π x)) ∧
      ∀ (K : Subalgebra k H),
        (∀ x ∈ K, Coalgebra.comul (R := k) x ∈
          Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) →
        (∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) →
        (∀ y ∈ K.map (π : H →ₐ[k] Hb), Coalgebra.comul (R := k) y ∈
          Submodule.span k {t : Hb ⊗[k] Hb |
            ∃ a ∈ K.map (π : H →ₐ[k] Hb), ∃ b ∈ K.map (π : H →ₐ[k] Hb), t = a ⊗ₜ[k] b}) ∧
        (∀ y ∈ K.map (π : H →ₐ[k] Hb), HopfAlgebra.antipode k y ∈ K.map (π : H →ₐ[k] Hb)) := by
  classical
  set J : Ideal H := Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} with hJ
  let mk : H →ₐ[k] H ⧸ J := Ideal.Quotient.mkₐ k J
  have hmk : ∀ x ∈ K', mk x = algebraMap k (H ⧸ J) (Coalgebra.counit (R := k) x) := by
    intro x hx
    have hmem : x - algebraMap k H (Coalgebra.counit (R := k) x) ∈ J :=
      Ideal.subset_span ⟨K'.sub_mem hx (K'.algebraMap_mem _), by
        rw [map_sub, Bialgebra.counit_algebraMap, sub_self]⟩
    have h0 : mk (x - algebraMap k H (Coalgebra.counit (R := k) x)) = 0 := by
      change Ideal.Quotient.mkₐ k J _ = 0
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at h0
    exact h0
  have hcomul : ∀ a ∈ J, Algebra.TensorProduct.map mk mk (Coalgebra.comul (R := k) a) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨hxK, hxε⟩ := hx
        rw [AugmentationIdeal.map_eq_of_mem_span K' mk hmk (hΔ' x hxK), AugmentationIdeal.ee_comul,
            hxε, zero_smul]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, Bialgebra.comul_mul, map_mul, hx, mul_zero]
  have hcounit : ∀ a ∈ J, Coalgebra.counit (R := k) a = 0 := by
    have hle : J ≤ RingHom.ker (Bialgebra.counitAlgHom k H) :=
      Ideal.span_le.mpr (fun x hx => by
        change x ∈ RingHom.ker (Bialgebra.counitAlgHom k H)
        rw [RingHom.mem_ker]; exact hx.2)
    intro a ha
    have := hle ha
    rwa [RingHom.mem_ker] at this
  have hanti : ∀ a ∈ J, HopfAlgebraStruct.antipode (R := k) a ∈ J := by
    have hmap : Ideal.map (HopfAlgebra.antipodeAlgHom k H) J ≤ J := by
      rw [Ideal.map_span]
      apply Ideal.span_mono
      rintro _ ⟨x, ⟨hxK, hxε⟩, rfl⟩
      exact ⟨hS' x hxK, by
        change Coalgebra.counit (R := k) (HopfAlgebra.antipode k x) = 0
        rw [HopfAlgebra.counit_antipode, hxε]⟩
    intro a ha
    exact hmap (Ideal.mem_map_of_mem (HopfAlgebra.antipodeAlgHom k H) ha)
  have : J.IsHopfIdeal k :=
    { counit_eq_zero := fun {x} hx => hcounit x hx
      map_mkQ_comul_eq_zero := fun {x} hx => hcomul x hx
      antipode_mem := fun {x} hx => hanti x hx }
  let Hb := H ⧸ J
  let π : H →ₐc[k] Hb := Bialgebra.Quotient.mkBialgHom (R := k) J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : H →+* Hb) = J := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hε : ∀ x : H, Coalgebra.counit (R := k) (π x) = Coalgebra.counit (R := k) x :=
    fun x => CoalgHomClass.counit_comp_apply π x
  have hSπ : ∀ x : H, π (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (π x) := by
    intro x
    exact (HopfAlgebra.Quotient.antipode_mk (R := k) J x).symm
  refine ⟨Hb, inferInstance, inferInstance, π, hπ, hker, hε, hSπ, ?_⟩
  intro K hΔ hS
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    change Coalgebra.comul (R := k) (π x) ∈ _
    rw [← CoalgHomClass.map_comp_comul_apply π x]
    have aux : ∀ t : H ⊗[k] H, t ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k]
        b} →
        TensorProduct.map ((π : H →ₐ[k] Hb) : H →ₗ[k] Hb) ((π : H →ₐ[k] Hb) : H →ₗ[k] Hb) t ∈
          Submodule.span k {t : Hb ⊗[k] Hb |
            ∃ a ∈ K.map (π : H →ₐ[k] Hb), ∃ b ∈ K.map (π : H →ₐ[k] Hb), t = a ⊗ₜ[k] b} := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
          obtain ⟨a, ha, b, hb, rfl⟩ := ht
          rw [TensorProduct.map_tmul]
          exact Submodule.subset_span ⟨π a, Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, π b,
            Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht
      | smul c t _ ht => rw [map_smul]; exact Submodule.smul_mem _ c ht
    exact aux _ (hΔ x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    change HopfAlgebra.antipode k (π x) ∈ _
    rw [← hSπ]
    exact Subalgebra.mem_map.mpr ⟨_, hS x hx, rfl⟩
end
end

end Src_DotTwoGroupLikePort03

section Src_DotTwoNeronPort020

section

noncomputable section

universe u

open scoped TensorProduct

namespace NeronModelInfra.TopFormOrder

variable (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
  [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
  [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ)

abbrev moduleAlong (N : Type u) [AddCommGroup N] [Module F N] : Module O N :=
  Module.compHom N (algebraMap O F)

def ιMultiAlong :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    (Ω[O⁄R']) [⋀^Fin d]→ₗ[O] (⋀[F]^d (Ω[F⁄K'])) := by
  intro mO
  have hTower : IsScalarTower O F (⋀[F]^d (Ω[F⁄K'])) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact { (@MultilinearMap.restrictScalars O _ (Fin d) (fun _ => Ω[F⁄K'])
      (⋀[F]^d (Ω[F⁄K'])) _ _ _ F _ _ _ _ mO (fun _ => inferInstance) hTower
      (exteriorPower.ιMulti F d (M := Ω[F⁄K'])).toMultilinearMap).compLinearMap
      (fun _ => KaehlerDifferential.map R' K' O F) with
    map_eq_zero_of_eq' := fun v i j h hij =>
      (exteriorPower.ιMulti F d (M := Ω[F⁄K'])).map_eq_zero_of_eq _ (congrArg
        (KaehlerDifferential.map R' K' O F) h) hij }

def topFormMap :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    ⋀[O]^d (Ω[O⁄R']) →ₗ[O] ⋀[F]^d (Ω[F⁄K']) := by
  intro targetModule
  exact exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d)

def integralTopForms :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    Submodule O (⋀[F]^d (Ω[F⁄K'])) := by
  intro targetModule
  exact LinearMap.range (topFormMap R' K' O F d)

section Order

variable [IsDomain O] [IsDiscreteValuationRing O]
variable (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] [Algebra K' L] [Algebra R' L]
  [IsScalarTower R' O L] [IsScalarTower R' K' L]

open IsDedekindDomain IsLocalRing in

def maximalSpectrum : HeightOneSpectrum O :=
  ⟨maximalIdeal O, inferInstance, IsDiscreteValuationRing.not_a_field O⟩

open IsDedekindDomain in

def addOrd (a : L) : ℤ :=
  open scoped Classical in
  if h : a = 0 then 0
  else -(Multiplicative.toAdd (WithZero.unzero
    (((maximalSpectrum O).valuation L).ne_zero_iff.mpr h)))

def ord (ω : ⋀[L]^d (Ω[L⁄K'])) : ℤ :=
  open scoped Classical in
  let _ : Module O (⋀[L]^d (Ω[L⁄K'])) := moduleAlong O L (⋀[L]^d (Ω[L⁄K']))
  if h : ∃ ρ : ⋀[L]^d (Ω[L⁄K']), integralTopForms R' K' O L d = Submodule.span O {ρ} ∧ ∃ a : L, ω
    = a • ρ
  then addOrd O L (a := h.choose_spec.2.choose)
  else 0

omit K' d in
theorem addOrd_uniformizer (ϖ : O) (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    addOrd O L (algebraMap O L ϖ) = 1 := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field O
    simpa only [h, Ideal.span_singleton_zero] using hϖ
  have hne : algebraMap O L ϖ ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hϖ0
  unfold addOrd
  rw [dite_eq_right hne]
  have hv : (maximalSpectrum O).valuation L (algebraMap O L ϖ) = Multiplicative.ofAdd (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (maximalSpectrum O).intValuation_singleton hϖ0 hϖ
  have : WithZero.unzero (((maximalSpectrum O).valuation L).ne_zero_iff.mpr hne) =
      Multiplicative.ofAdd (-1 : ℤ) := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, hv]
  rw [this]
  rfl

omit K' d in
theorem addOrd_uniformizer_sq (ϖ : O) (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    addOrd O L (algebraMap O L ϖ ^ 2) = 2 := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field O
    simpa only [h, Ideal.span_singleton_zero] using hϖ
  have hne : algebraMap O L ϖ ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hϖ0
  have hne2 : algebraMap O L ϖ ^ 2 ≠ 0 := pow_ne_zero 2 hne
  unfold addOrd
  rw [dite_eq_right hne2]
  have hv : (maximalSpectrum O).valuation L (algebraMap O L ϖ ^ 2) = Multiplicative.ofAdd (-2 : ℤ)
    := by
    rw [map_pow, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      (maximalSpectrum O).intValuation_singleton hϖ0 hϖ]; rfl
  have : WithZero.unzero (((maximalSpectrum O).valuation L).ne_zero_iff.mpr hne2) =
      Multiplicative.ofAdd (-2 : ℤ) := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, hv]
  rw [this]
  rfl

end Order

end NeronModelInfra.TopFormOrder

end

end

section

namespace AbelianVarieties.NOSProofs.TopFormBasis

universe u

open NeronModelInfra.TopFormOrder

namespace BenchLTopLine

theorem orderEmbedding_fin_eq_id {d : ℕ} (f : Fin d ↪o Fin d) : (f : Fin d → Fin d) = id := by
  have hs : Function.Surjective f := Finite.surjective_of_injective f.injective
  have h1 : Set.range (f : Fin d → Fin d) = Set.range (id : Fin d → Fin d) := by
    rw [Set.range_id, Set.range_eq_univ.mpr hs]
  exact (f.strictMono.range_inj_of_wellFoundedLT strictMono_id).mp h1

end BenchLTopLine
end AbelianVarieties.NOSProofs.TopFormBasis
end

noncomputable section
namespace AbelianVarieties.NOSProofs.TopFormBasis
open NeronModelInfra.TopFormOrder
universe u
theorem s4root_NeronModelInfra_TopFormOrder_topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq
    (R K O F : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing O] [IsDomain O] [Algebra R O] [Field F] [Algebra O F] [IsFractionRing O F]
    [Algebra K F] [Algebra R F] [IsScalarTower R O F] [IsScalarTower R K F]
    (d : ℕ) (b : Module.Basis (Fin d) O (Ω[O⁄R])) :
    let _ : Module O (⋀[F]^d (Ω[F⁄K])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K]))
    topFormMap R K O F d (exteriorPower.ιMulti O d b) ≠ 0 ∧
      ∀ ω : ⋀[F]^d (Ω[F⁄K]), ∃ a : F, ω = a • topFormMap R K O F d (exteriorPower.ιMulti O d b) :=
        by
  intro targetModule
  set v : Fin d → Ω[F⁄K] := fun i => KaehlerDifferential.map R K O F (b i) with hv
  have hρ : topFormMap R K O F d (exteriorPower.ιMulti O d b) = exteriorPower.ιMulti F d v := by
    change exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R K O F d) (exteriorPower.ιMulti O
      d b) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have : IsLocalizedModule (nonZeroDivisors O) (KaehlerDifferential.map R R O F) :=
    KaehlerDifferential.isLocalizedModule_map R O F (nonZeroDivisors O)
  let b₁ : Module.Basis (Fin d) F (Ω[F⁄R]) :=
    b.ofIsLocalizedModule F (nonZeroDivisors O) (KaehlerDifferential.map R R O F)
  have hinj : Function.Injective (KaehlerDifferential.map R K F F) := by
    have : Algebra.FormallyUnramified R K :=
      Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors R)
    rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.mp
      (KaehlerDifferential.exact_mapBaseChange_map R K F),
      LinearMap.range_eq_bot]
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul a y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero, map_zero,
      LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.zero_apply, add_zero]
  let e : Ω[F⁄R] ≃ₗ[F] Ω[F⁄K] :=
    LinearEquiv.ofBijective (KaehlerDifferential.map R K F F) ⟨hinj,
      KaehlerDifferential.map_surjective R K F⟩
  let b₂ : Module.Basis (Fin d) F (Ω[F⁄K]) := b₁.map e
  have hcomp : ∀ x : Ω[O⁄R], KaehlerDifferential.map R K F F (KaehlerDifferential.map R R O F x) =
      KaehlerDifferential.map R K O F x := by
    intro x
    have hx : x ∈ Submodule.span O (Set.range (KaehlerDifferential.D R O)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨o, rfl⟩ := hx
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        rfl
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul o x _ hx =>
        rw [LinearMap.map_smul, LinearMap.map_smul, ← hx, ← algebraMap_smul F o
          (KaehlerDifferential.map R R O F x),
          LinearMap.map_smul, algebraMap_smul]
  have hb₂ : (b₂ : Fin d → Ω[F⁄K]) = v := by
    funext i
    simp only [b₂, b₁, Module.Basis.map_apply, Module.Basis.ofIsLocalizedModule_apply]
    exact hcomp (b i)
  let B := b₂.exteriorPower d
  let s₀ : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp only [Set.powersetCard.mem_iff,
    Finset.card_univ, Fintype.card_fin]⟩
  have hs : ∀ s : Set.powersetCard (Fin d) d, s = s₀ := by
    intro s
    apply Subtype.ext
    change s.val = Finset.univ
    exact Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin]; exact s.prop)
  have hB : B s₀ = exteriorPower.ιMulti F d v := by
    rw [show B s₀ = exteriorPower.ιMulti_family F d b₂ s₀ from exteriorPower.basis_apply F d b₂ s₀]
    unfold exteriorPower.ιMulti_family
    rw [hb₂]
    congr 1
    funext i
    change v ((Set.powersetCard.ofFinEmbEquiv.symm s₀ : Fin d ↪o Fin d) i) = v i
    rw [BenchLTopLine.orderEmbedding_fin_eq_id]
    rfl
  rw [hρ]
  refine ⟨?_, fun ω => ?_⟩
  · rw [← hB]; exact B.ne_zero s₀
  · refine ⟨B.repr ω s₀, ?_⟩
    rw [← hB]
    conv_lhs => rw [← B.sum_repr ω]
    rw [Fintype.sum_eq_single s₀ (fun s hs' => absurd (hs s) hs')]

end AbelianVarieties.NOSProofs.TopFormBasis

alias NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq := AbelianVarieties.NOSProofs.TopFormBasis.s4root_NeronModelInfra_TopFormOrder_topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq

end

section

namespace AbelianVarieties.NOSProofs.TopFormNonvanishing

universe u

open NeronModelInfra NeronModelInfra.TopFormOrder

namespace P2mFrameNZ

theorem exists_smul_ιMulti_and_smul_injective {A M : Type u} [CommRing A] [AddCommGroup M] [Module
  A M]
    (d : ℕ) (b : Module.Basis (Fin d) A M) :
    (∀ η : ⋀[A]^d M, ∃ c : A, η = c • exteriorPower.ιMulti A d b) ∧
      ∀ c c' : A, c • exteriorPower.ιMulti A d b = c' • exteriorPower.ιMulti A d b → c = c' := by
  classical
  let B := b.exteriorPower d
  let s₀ : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp only [Set.powersetCard.mem_iff,
    Finset.card_univ, Fintype.card_fin]⟩
  have hs : ∀ s : Set.powersetCard (Fin d) d, s = s₀ := by
    intro s
    apply Subtype.ext
    change s.val = Finset.univ
    exact Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin]; exact s.prop)
  have hB : B s₀ = exteriorPower.ιMulti A d b := by
    rw [show B s₀ = exteriorPower.ιMulti_family A d b s₀ from exteriorPower.basis_apply A d b s₀]
    unfold exteriorPower.ιMulti_family
    congr 1
    funext i
    change b ((Set.powersetCard.ofFinEmbEquiv.symm s₀ : Fin d ↪o Fin d) i) = b i
    rw [AbelianVarieties.NOSProofs.TopFormBasis.BenchLTopLine.orderEmbedding_fin_eq_id]
    rfl
  refine ⟨fun η => ⟨B.repr η s₀, ?_⟩, fun c c' hc => ?_⟩
  · rw [← hB]
    conv_lhs => rw [← B.sum_repr η]
    rw [Fintype.sum_eq_single s₀ (fun s hs' => absurd (hs s) hs')]
  · rw [← hB] at hc
    have h := congrArg (fun x => B.repr x s₀) hc
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using h

theorem main
    (K A F : Type u) [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra A F] [Algebra K F]
    [IsScalarTower K A F] (M : Submonoid A) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) A (Ω[A⁄K]))
    (ω : ⋀[A]^d (Ω[A⁄K])) (hω : Function.Bijective fun g : A => g • ω) :
    topFormMap K K A F d ω ≠ 0 := by
  classical
  let _ : Module A (⋀[F]^d (Ω[F⁄K])) := moduleAlong A F (⋀[F]^d (Ω[F⁄K]))
  obtain ⟨hspan, hfree⟩ := exists_smul_ιMulti_and_smul_injective d b
  obtain ⟨c, hc⟩ := hspan ω
  obtain ⟨g, hg⟩ := hω.2 (exteriorPower.ιMulti A d b)
  have hgc : g * c = 1 := by
    have h1 : (g * c) • exteriorPower.ιMulti A d b = (1 : A) • exteriorPower.ιMulti A d b := by
      rw [mul_smul, ← hc, one_smul]; exact hg
    exact hfree _ _ h1
  have hcU : IsUnit c := IsUnit.of_mul_eq_one g (by rw [mul_comm]; exact hgc)
  set v : Fin d → Ω[F⁄K] := fun i => KaehlerDifferential.map K K A F (b i) with hv
  have hρ : topFormMap K K A F d (exteriorPower.ιMulti A d b) = exteriorPower.ιMulti F d v := by
    change exteriorPower.alternatingMapLinearEquiv (ιMultiAlong K K A F d) (exteriorPower.ιMulti A
      d b) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have : IsLocalizedModule M (KaehlerDifferential.map K K A F) :=
    KaehlerDifferential.isLocalizedModule_map K A F M
  let bF : Module.Basis (Fin d) F (Ω[F⁄K]) := b.ofIsLocalizedModule F M (KaehlerDifferential.map K
    K A F)
  have hbF : (bF : Fin d → Ω[F⁄K]) = v := by
    funext i
    simp only [bF, Module.Basis.ofIsLocalizedModule_apply, hv]
  obtain ⟨_, hfreeF⟩ := exists_smul_ιMulti_and_smul_injective d bF
  rw [hbF] at hfreeF
  have hω' : topFormMap K K A F d ω = algebraMap A F c • exteriorPower.ιMulti F d v := by
    rw [hc, LinearMap.map_smul, hρ]
    rfl
  rw [hω']
  intro h0
  have := hfreeF _ 0 (by rw [h0, zero_smul])
  exact (hcU.map (algebraMap A F)).ne_zero this

end P2mFrameNZ

end AbelianVarieties.NOSProofs.TopFormNonvanishing
end

noncomputable section
namespace AbelianVarieties.NOSProofs.TopFormNonvanishing
open NeronModelInfra NeronModelInfra.TopFormOrder
universe u
theorem s4root_NeronModelInfra_TopFormOrder_topFormMap_ne_zero_of_bijective_smul_of_isLocalization
    (K A F : Type u) [Field K] [CommRing A] [Algebra K A] [Field F] [Algebra A F] [Algebra K F]
    [IsScalarTower K A F] (M : Submonoid A) [IsLocalization M F]
    (d : ℕ) (b : Module.Basis (Fin d) A (Ω[A⁄K]))
    (ω : ⋀[A]^d (Ω[A⁄K])) (hω : Function.Bijective fun g : A => g • ω) :
    NeronModelInfra.TopFormOrder.topFormMap K K A F d ω ≠ 0 :=
  P2mFrameNZ.main K A F M d b ω hω

end AbelianVarieties.NOSProofs.TopFormNonvanishing

alias NeronModelInfra.TopFormOrder.topFormMap_ne_zero_of_bijective_smul_of_isLocalization := AbelianVarieties.NOSProofs.TopFormNonvanishing.s4root_NeronModelInfra_TopFormOrder_topFormMap_ne_zero_of_bijective_smul_of_isLocalization

end

section

namespace AbelianVarieties.NOSProofs.TopFormComposition

open NeronModelInfra.TopFormOrder

universe u

namespace BenchOTFMComp

theorem kaehlerMap_kaehlerMap
    (R₁ R₂ R₃ O₁ O₂ O₃ : Type u) [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing O₁] [CommRing O₂] [CommRing O₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [Algebra R₁ O₁] [Algebra R₂ O₂] [Algebra R₃ O₃]
    [Algebra O₁ O₂] [Algebra O₂ O₃] [Algebra O₁ O₃] [IsScalarTower O₁ O₂ O₃]
    [Algebra R₁ O₂] [IsScalarTower R₁ O₁ O₂] [IsScalarTower R₁ R₂ O₂]
    [Algebra R₂ O₃] [IsScalarTower R₂ O₂ O₃] [IsScalarTower R₂ R₃ O₃]
    [Algebra R₁ O₃] [IsScalarTower R₁ O₁ O₃] [IsScalarTower R₁ R₃ O₃]
    (x : Ω[O₁⁄R₁]) :
    KaehlerDifferential.map R₂ R₃ O₂ O₃ (KaehlerDifferential.map R₁ R₂ O₁ O₂ x) =
      KaehlerDifferential.map R₁ R₃ O₁ O₃ x := by
  have hx : x ∈ Submodule.span O₁ (Set.range (KaehlerDifferential.D R₁ O₁)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨o, rfl⟩ := hx
      simp only [KaehlerDifferential.map_D]
      rw [← IsScalarTower.algebraMap_apply]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul o x _ hx =>
      rw [LinearMap.map_smul, LinearMap.map_smul, ← hx,
        ← algebraMap_smul O₂ o (KaehlerDifferential.map R₁ R₂ O₁ O₂ x),
        LinearMap.map_smul, algebraMap_smul]

theorem topFormMap_ιMulti (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ) (v : Fin d → Ω[O⁄R']) :
    topFormMap R' K' O F d (exteriorPower.ιMulti O d v) =
      exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (v i)) := by
  let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
  change exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d) (exteriorPower.ιMulti O
    d v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end BenchOTFMComp

end AbelianVarieties.NOSProofs.TopFormComposition
end

noncomputable section
namespace AbelianVarieties.NOSProofs.TopFormComposition
open NeronModelInfra.TopFormOrder
universe u
theorem s4root_NeronModelInfra_TopFormOrder_topFormMap_topFormMap
    (R₁ R₂ R₃ O₁ O₂ O₃ : Type u) [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing O₁] [CommRing O₂] [CommRing O₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [Algebra R₁ O₁] [Algebra R₂ O₂] [Algebra R₃ O₃]
    [Algebra O₁ O₂] [Algebra O₂ O₃] [Algebra O₁ O₃] [IsScalarTower O₁ O₂ O₃]
    [Algebra R₁ O₂] [IsScalarTower R₁ O₁ O₂] [IsScalarTower R₁ R₂ O₂]
    [Algebra R₂ O₃] [IsScalarTower R₂ O₂ O₃] [IsScalarTower R₂ R₃ O₃]
    [Algebra R₁ O₃] [IsScalarTower R₁ O₁ O₃] [IsScalarTower R₁ R₃ O₃]
    (d : ℕ) (η : ⋀[O₁]^d (Ω[O₁⁄R₁])) :
    topFormMap R₂ R₃ O₂ O₃ d (topFormMap R₁ R₂ O₁ O₂ d η) = topFormMap R₁ R₃ O₁ O₃ d η := by
  let _ : Module O₁ (⋀[O₂]^d (Ω[O₂⁄R₂])) := moduleAlong O₁ O₂ (⋀[O₂]^d (Ω[O₂⁄R₂]))
  let _ : Module O₂ (⋀[O₃]^d (Ω[O₃⁄R₃])) := moduleAlong O₂ O₃ (⋀[O₃]^d (Ω[O₃⁄R₃]))
  let _ : Module O₁ (⋀[O₃]^d (Ω[O₃⁄R₃])) := moduleAlong O₁ O₃ (⋀[O₃]^d (Ω[O₃⁄R₃]))
  have hη : η ∈ Submodule.span O₁ (Set.range (exteriorPower.ιMulti O₁ d (M := Ω[O₁⁄R₁]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hη using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [BenchOTFMComp.topFormMap_ιMulti, BenchOTFMComp.topFormMap_ιMulti,
        BenchOTFMComp.topFormMap_ιMulti]
      congr 1
      funext i
      exact BenchOTFMComp.kaehlerMap_kaehlerMap R₁ R₂ R₃ O₁ O₂ O₃ (v i)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul o x _ hx =>
      rw [LinearMap.map_smul, LinearMap.map_smul]
      change topFormMap R₂ R₃ O₂ O₃ d (algebraMap O₁ O₂ o • topFormMap R₁ R₂ O₁ O₂ d x) =
        algebraMap O₁ O₃ o • topFormMap R₁ R₃ O₁ O₃ d x
      rw [LinearMap.map_smul, hx]
      change algebraMap O₂ O₃ (algebraMap O₁ O₂ o) • topFormMap R₁ R₃ O₁ O₃ d x = _
      rw [← IsScalarTower.algebraMap_apply]

end AbelianVarieties.NOSProofs.TopFormComposition

alias NeronModelInfra.TopFormOrder.topFormMap_topFormMap := AbelianVarieties.NOSProofs.TopFormComposition.s4root_NeronModelInfra_TopFormOrder_topFormMap_topFormMap

end

section

namespace AbelianVarieties.NOSProofs.TopFormValuation

universe u

open NeronModelInfra.TopFormOrder

namespace OCA
open NeronModelInfra.TopFormOrder IsDedekindDomain

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L]

lemma addOrd_of_ne_zero {a : L} (ha : a ≠ 0) :
    addOrd O L a = -(Multiplicative.toAdd (WithZero.unzero
      (((maximalSpectrum O).valuation L).ne_zero_iff.mpr ha))) := by
  unfold addOrd; rw [dite_eq_right ha]

lemma addOrd_mul {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    addOrd O L (a * b) = addOrd O L a + addOrd O L b := by
  rw [addOrd_of_ne_zero O L ha, addOrd_of_ne_zero O L hb, addOrd_of_ne_zero O L (mul_ne_zero ha hb),
    ← neg_add, ← toAdd_mul]
  congr 2
  apply WithZero.coe_injective
  rw [WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero, WithZero.coe_unzero, map_mul]

lemma unzero_le_one {x : O} (hx : x ≠ 0) :
    WithZero.unzero (((maximalSpectrum O).valuation L).ne_zero_iff.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hx)) ≤ 1 := by
  rw [← WithZero.coe_le_coe, WithZero.coe_unzero, WithZero.coe_one,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact (maximalSpectrum O).intValuation_le_one x

lemma addOrd_algebraMap_nonneg (x : O) : 0 ≤ addOrd O L (algebraMap O L x) := by
  by_cases hx : x = 0
  · subst x
    rw [map_zero, addOrd, dite_eq_left rfl]
  have hne : algebraMap O L x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hx
  rw [addOrd_of_ne_zero O L hne, neg_nonneg]
  have h := unzero_le_one O L hx
  rw [← Multiplicative.toAdd_le, toAdd_one] at h
  exact h

lemma addOrd_algebraMap_eq_zero_iff {x : O} (hx : x ≠ 0) :
    addOrd O L (algebraMap O L x) = 0 ↔ IsUnit x := by
  have hne : algebraMap O L x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hx
  rw [addOrd_of_ne_zero O L hne, neg_eq_zero]
  constructor
  · intro h
    have h1 : (maximalSpectrum O).valuation L (algebraMap O L x) = 1 := by
      rw [← WithZero.coe_unzero (((maximalSpectrum O).valuation L).ne_zero_iff.mpr hne), ←
        WithZero.coe_one,
        Multiplicative.toAdd.injective (h.trans toAdd_one.symm)]
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff] at h1
    by_contra hu
    exact h1 ((IsLocalRing.mem_maximalIdeal x).mpr hu)
  · intro hu
    have h1 : (maximalSpectrum O).intValuation x = 1 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
        (fun hm => (IsLocalRing.mem_maximalIdeal x).mp hm hu)
    have h2 : WithZero.unzero (((maximalSpectrum O).valuation L).ne_zero_iff.mpr hne) = 1 := by
      apply WithZero.coe_injective
      rw [WithZero.coe_unzero, WithZero.coe_one,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, h1]
    rw [h2, toAdd_one]

end OCA

end AbelianVarieties.NOSProofs.TopFormValuation
end

noncomputable section
namespace AbelianVarieties.NOSProofs.TopFormValuation
open NeronModelInfra.TopFormOrder
universe u
theorem s4root_NeronModelInfra_TopFormOrder_addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] :
    (∀ a b : L, a ≠ 0 → b ≠ 0 → addOrd O L (a * b) = addOrd O L a + addOrd O L b) ∧
    (∀ x : O, 0 ≤ addOrd O L (algebraMap O L x)) ∧
    (∀ x : O, x ≠ 0 → (addOrd O L (algebraMap O L x) = 0 ↔ IsUnit x)) ∧
    (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R' O]
      [IsLocalHom (algebraMap R' O)],
      Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O →
      ∀ π : R', IsLocalRing.maximalIdeal R' = Ideal.span {π} →
        addOrd O L (algebraMap O L (algebraMap R' O π)) = 1) := by
  refine ⟨fun a b ha hb => OCA.addOrd_mul O L ha hb, fun x => OCA.addOrd_algebraMap_nonneg O L x,
    fun x hx => OCA.addOrd_algebraMap_eq_zero_iff O L hx, ?_⟩
  intro R' _ _ _ _ _ hmap π hπ
  apply addOrd_uniformizer
  rw [← hmap, hπ, Ideal.map_span, Set.image_singleton]

end AbelianVarieties.NOSProofs.TopFormValuation

alias NeronModelInfra.TopFormOrder.addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer := AbelianVarieties.NOSProofs.TopFormValuation.s4root_NeronModelInfra_TopFormOrder_addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer

end

end Src_DotTwoNeronPort020

section Src_DotTwoNeronPort130

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Module_Flat_exists_ne_zero_flat_localization_tensorProduct

open TensorProduct

noncomputable section

namespace GenericFlatness

variable {A : Type*} [CommRing A]

def KT (a : A) (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (I : Ideal A) (k : M ⊗[A] I), LinearMap.lTensor M I.subtype k = 0 → ∃ n : ℕ, a ^ n • k = 0

section Basic

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

lemma KT.mul_right {a : A} (c : A) (h : KT a M) : KT (a * c) M := fun I k hk => by
  obtain ⟨n, hn⟩ := h I k hk
  exact ⟨n, by rw [mul_pow, mul_comm, mul_smul, hn, smul_zero]⟩

lemma KT.mul_left {a : A} (c : A) (h : KT a M) : KT (c * a) M := by
  rw [mul_comm]; exact h.mul_right c

lemma KT.of_pow {a : A} {m : ℕ} (h : KT (a ^ m) M) : KT a M := fun I k hk => by
  obtain ⟨n, hn⟩ := h I k hk
  exact ⟨m * n, by rw [pow_mul, hn]⟩

lemma KT.of_linearEquiv {a : A} (e : M ≃ₗ[A] N) (h : KT a M) : KT a N := fun I k hk => by
  have hk' : LinearMap.lTensor M I.subtype (LinearMap.rTensor I e.symm.toLinearMap k) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hk, map_zero]
  obtain ⟨n, hn⟩ := h I _ hk'
  refine ⟨n, ?_⟩
  have : k = LinearMap.rTensor I e.toLinearMap (LinearMap.rTensor I e.symm.toLinearMap k) := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      exact e.apply_symm_apply x
    rw [he, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [this, ← map_smul, hn, map_zero]

lemma KT.of_flat (a : A) [Module.Flat A M] : KT a M := fun I k hk =>
  ⟨0, by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := M) I.subtype
      I.injective_subtype
    rw [pow_zero, one_smul]
    exact this (by rw [hk, map_zero])⟩

lemma smul_tensor_eq_zero {a : A} (h : ∀ m : M, a • m = 0) {P : Type*} [AddCommGroup P]
    [Module A P] (k : M ⊗[A] P) : a • k = 0 := by
  induction k using TensorProduct.inductionOn with
  | tmul m x => rw [TensorProduct.smul_tmul', h, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

lemma KT.of_smul_eq_zero {a : A} (h : ∀ m : M, a • m = 0) : KT a M := fun I k _ =>
  ⟨1, by rw [pow_one]; exact smul_tensor_eq_zero h k⟩

end Basic

section Extension

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]

lemma rid_rTensor (ι : M₁ →ₗ[A] M₂) (z : M₁ ⊗[A] A) :
    TensorProduct.rid A M₂ (LinearMap.rTensor A ι z) = ι (TensorProduct.rid A M₁ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul m r =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.rid_tmul, map_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

lemma rTensor_injective_of_injective (ι : M₁ →ₗ[A] M₂) (hι : Function.Injective ι) :
    Function.Injective (LinearMap.rTensor A ι) := by
  intro x y hxy
  have h := congrArg (TensorProduct.rid A M₂) hxy
  rw [rid_rTensor, rid_rTensor] at h
  exact (TensorProduct.rid A M₁).injective (hι h)

theorem KT.extension {a₁ a₃ : A} (ι : M₁ →ₗ[A] M₂) (π : M₂ →ₗ[A] M₃)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π)
    (h₁ : KT a₁ M₁) (h₃ : KT a₃ M₃) : KT (a₁ * a₃) M₂ := by
  intro I k hk
  have hk3 : LinearMap.lTensor M₃ I.subtype (LinearMap.rTensor I π k) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hk, map_zero]
  obtain ⟨n, hn⟩ := h₃ I _ hk3
  have hmem : a₃ ^ n • k ∈ Set.range (LinearMap.rTensor I ι) := by
    refine (rTensor_exact (↥I) hex hπ _).mp ?_
    rw [map_smul, hn]
  obtain ⟨y, hy⟩ := hmem
  have hy0 : LinearMap.lTensor M₁ I.subtype y = 0 := by
    apply rTensor_injective_of_injective ι hι
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hy, map_smul, hk, smul_zero]
  obtain ⟨m, hm⟩ := h₁ I y hy0
  refine ⟨m + n, ?_⟩
  have e1 : (a₁ * a₃) ^ (m + n) = (a₁ ^ n * a₃ ^ m) * (a₁ ^ m * a₃ ^ n) := by ring
  rw [e1, mul_smul, mul_smul (a₁ ^ m), ← hy, ← map_smul, hm, map_zero, smul_zero]

end Extension

section Union

variable {M : Type*} [AddCommGroup M] [Module A M]

theorem KT.of_directed_cover {ι' : Type*} [Nonempty ι'] (N : ι' → Submodule A M)
    (hdir : Directed (· ≤ ·) N) (hcov : ∀ m : M, ∃ i, m ∈ N i) {a : A}
    (h : ∀ i, KT a (N i)) : KT a M := by
  classical
  intro I k hk
  have hlift : ∀ k : M ⊗[A] I, ∃ i, k ∈ Set.range (LinearMap.rTensor I (N i).subtype) := by
    intro k
    induction k using TensorProduct.inductionOn with
    | tmul m x =>
      obtain ⟨i, hi⟩ := hcov m
      exact ⟨i, ⟨m, hi⟩ ⊗ₜ x, rfl⟩
    | add x y hx hy =>
      obtain ⟨i, x', hx'⟩ := hx
      obtain ⟨j, y', hy'⟩ := hy
      obtain ⟨l, hil, hjl⟩ := hdir i j
      refine ⟨l, LinearMap.rTensor I (Submodule.inclusion hil) x' +
        LinearMap.rTensor I (Submodule.inclusion hjl) y', ?_⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion,
        Submodule.subtype_comp_inclusion,
        hx', hy']
  obtain ⟨i, k', rfl⟩ := hlift k
  have hk' : LinearMap.lTensor (N i) I.subtype k' = 0 := by
    apply rTensor_injective_of_injective (N i).subtype (N i).injective_subtype
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hk]
  obtain ⟨n, hn⟩ := h i I k' hk'
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

end Union

section Base

variable [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

theorem base_case : ∃ a : A, a ≠ 0 ∧ KT a M := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := M)
  let v : ↥G → M := fun g => (g : M)
  obtain ⟨T, hTind, hTmax⟩ := exists_maximal_linearIndepOn A v
  set F : Submodule A M := Submodule.span A (Set.range fun x : T => v x) with hFdef
  have hFeq : Submodule.span A (v '' T) = F := by rw [hFdef, Set.image_eq_range]
  have hli : LinearIndependent A (fun x : T => v x) := hTind
  have : Module.Free A F := Module.Free.of_basis (Module.Basis.span hli)
  choose! c hc0 hc using hTmax
  let a : A := ∏ g ∈ Finset.univ.filter (fun g : ↥G => g ∉ T), c g
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg => hc0 g (Finset.mem_filter.mp hg).2
  have hgen : ∀ g : ↥G, a • v g ∈ F := by
    intro g
    by_cases hgT : g ∈ T
    · exact F.smul_mem a (Submodule.subset_span ⟨⟨g, hgT⟩, rfl⟩)
    · have hmem : g ∈ Finset.univ.filter (fun g : ↥G => g ∉ T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgT⟩
      obtain ⟨d, hd⟩ : c g ∣ a := Finset.dvd_prod_of_mem c hmem
      rw [hd, mul_comm, mul_smul, ← hFeq]
      exact Submodule.smul_mem _ d (hc g hgT)
  have haF : ∀ m : M, a • m ∈ F := by
    intro m
    have hm : m ∈ Submodule.span A (G : Set M) := by rw [hG]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact hgen ⟨x, hx⟩
    | zero => rw [smul_zero]; exact F.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact F.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact F.smul_mem r hx
  refine ⟨a, ha, ?_⟩
  have h := KT.extension (a₁ := 1) (a₃ := a) F.subtype F.mkQ F.injective_subtype
    (LinearMap.exact_subtype_mkQ F) (Submodule.mkQ_surjective F) (KT.of_flat 1)
    (KT.of_smul_eq_zero fun q => by
      obtain ⟨m, rfl⟩ := F.mkQ_surjective q
      rw [← map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero F).mpr (haF m)])
  rwa [one_mul] at h

end Base

section Filt

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (f : M →ₗ[R] M) (M' : Submodule R M)

def filt : ℕ → Submodule R M
  | 0 => M'
  | i + 1 => filt i ⊔ M'.map (f ^ (i + 1))

@[local simp] lemma filt_zero : filt f M' 0 = M' := rfl

lemma filt_succ (i : ℕ) : filt f M' (i + 1) = filt f M' i ⊔ M'.map (f ^ (i + 1)) := rfl

lemma filt_le_succ (i : ℕ) : filt f M' i ≤ filt f M' (i + 1) := by
  rw [filt_succ]; exact le_sup_left

lemma filt_mono : Monotone (filt f M') := monotone_nat_of_le_succ (filt_le_succ f M')

lemma map_filt_le (i : ℕ) : (filt f M' i).map f ≤ filt f M' (i + 1) := by
  induction i with
  | zero =>
    rw [filt_succ, filt_zero, pow_one]
    exact le_sup_right
  | succ i ih =>
    rw [filt_succ, Submodule.map_sup, filt_succ f M' (i + 1)]
    refine sup_le (ih.trans (filt_le_succ f M' _)) ?_
    rw [← Submodule.map_comp]
    have : f ∘ₗ f ^ (i + 1) = f ^ (i + 1 + 1) := by rw [pow_succ' f (i + 1)]; rfl
    rw [this]
    exact le_sup_right

lemma pow_apply_mem_filt {i : ℕ} {x : M} (hx : x ∈ filt f M' i) (j : ℕ) :
    (f ^ j) x ∈ filt f M' (i + j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ← add_assoc]
    exact map_filt_le f M' _ (Submodule.mem_map_of_mem ih)

lemma pow_apply_mem_filt' (m : M') (j : ℕ) : (f ^ j) (m : M) ∈ filt f M' j := by
  simpa using pow_apply_mem_filt f M' (i := 0) m.2 j

def K (i : ℕ) : Submodule R M' := ((filt f M' i).comap (f ^ (i + 1))).comap M'.subtype

lemma mem_K (i : ℕ) (m : M') : m ∈ K f M' i ↔ (f ^ (i + 1)) (m : M) ∈ filt f M' i := Iff.rfl

lemma K_mono : Monotone (K f M') := by
  refine monotone_nat_of_le_succ fun i m hm => ?_
  rw [mem_K] at hm ⊢
  rw [pow_succ', mul_apply_eq_comp]
  exact map_filt_le f M' i (Submodule.mem_map_of_mem hm)

abbrev Gr (i : ℕ) := ↥(filt f M' (i + 1)) ⧸ (filt f M' i).comap (filt f M' (i + 1)).subtype

def toGr (i : ℕ) : M' →ₗ[R] Gr f M' i :=
  ((filt f M' i).comap (filt f M' (i + 1)).subtype).mkQ ∘ₗ
    (LinearMap.codRestrict (filt f M' (i + 1)) ((f ^ (i + 1)) ∘ₗ M'.subtype)
      (fun m => pow_apply_mem_filt' f M' m (i + 1)))

lemma toGr_apply (i : ℕ) (m : M') :
    toGr f M' i m = Submodule.Quotient.mk
      ⟨(f ^ (i + 1)) (m : M), pow_apply_mem_filt' f M' m (i + 1)⟩ :=
  rfl

lemma ker_toGr (i : ℕ) : LinearMap.ker (toGr f M' i) = K f M' i := by
  ext m
  rw [LinearMap.mem_ker, toGr_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_K]
  rfl

lemma toGr_surjective (i : ℕ) : Function.Surjective (toGr f M' i) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [filt_succ] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hz
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [toGr_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap]
  simpa using hy

def grEquiv (i : ℕ) : (M' ⧸ K f M' i) ≃ₗ[R] Gr f M' i :=
  (Submodule.quotEquivOfEq _ _ (ker_toGr f M' i).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (toGr_surjective f M' i))

section WithBase

variable [Algebra A R] [Module A M] [IsScalarTower A R M]

theorem KT_filt_succ {a : A} (i : ℕ) (ih : KT a (filt f M' i)) (hGr : KT a (Gr f M' i)) :
    KT a (filt f M' (i + 1)) := by
  let ι : ↥(filt f M' i) →ₗ[A] ↥(filt f M' (i + 1)) :=
    (Submodule.inclusion (filt_le_succ f M' i)).restrictScalars A
  let π : ↥(filt f M' (i + 1)) →ₗ[A] Gr f M' i :=
    ((filt f M' i).comap (filt f M' (i + 1)).subtype).mkQ.restrictScalars A
  have hι : Function.Injective ι := Submodule.inclusion_injective (filt_le_succ f M' i)
  have hπ : Function.Surjective π := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨x, rfl⟩
  have hex : Function.Exact ι π := by
    intro x
    change Submodule.Quotient.mk x = 0 ↔ x ∈ Set.range (Submodule.inclusion (filt_le_succ f M' i))
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, Set.mem_range]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have h := KT.extension ι π hι hex hπ ih hGr
  rw [← pow_two] at h
  exact h.of_pow

end WithBase

end Filt

section Step

universe uM

variable {B' : Type*} [CommRing B'] [Algebra A B'] [IsNoetherianRing B'] [IsDomain A]

open Polynomial in
theorem poly_step
    (IH : ∀ (N : Type uM) [AddCommGroup N] [Module A N] [Module B' N] [IsScalarTower A B' N]
      [Module.Finite B' N], ∃ a : A, a ≠ 0 ∧ KT a N)
    (M : Type uM) [AddCommGroup M] [Module A M] [Module B' M] [Module B'[X] M]
    [IsScalarTower A B' M] [IsScalarTower B' B'[X] M] [Module.Finite B'[X] M] :
    ∃ a : A, a ≠ 0 ∧ KT a M := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := B'[X]) (M := M)
  let M' : Submodule B' M := Submodule.span B' (G : Set M)
  have : Module.Finite B' M' := Module.Finite.iff_fg.mpr (Submodule.fg_span G.finite_toSet)
  have : IsNoetherian B' M' := isNoetherian_of_isNoetherianRing_of_finite B' M'
  let f : M →ₗ[B'] M :=
    { toFun := fun m => (X : B'[X]) • m
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun b m => by
        rw [RingHom.id_apply, ← algebraMap_smul (A := B'[X]) b, ← algebraMap_smul (A := B'[X]) b,
          smul_smul, smul_smul, mul_comm] }
  have hf : ∀ (j : ℕ) (m : M), (f ^ j) m = (X ^ j : B'[X]) • m := by
    intro j m
    induction j with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl
  obtain ⟨i₀, hi₀⟩ := (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian B' M'))
    ⟨K f M', K_mono f M'⟩
  simp only [OrderHom.coe_mk] at hi₀
  have hpieces : ∀ i, ∃ a : A, a ≠ 0 ∧ KT a (M' ⧸ K f M' i) := fun i => IH (↥M' ⧸ K f M' i)
  choose aa haa hKT using hpieces
  obtain ⟨a₀, ha₀, hKT₀⟩ := IH M'
  let a : A := a₀ * ∏ i ∈ Finset.range (i₀ + 1), aa i
  have ha : a ≠ 0 := mul_ne_zero ha₀ (Finset.prod_ne_zero_iff.mpr fun i _ => haa i)
  have hdvd : ∀ i ≤ i₀, aa i ∣ a := fun i hi =>
    (Finset.dvd_prod_of_mem aa (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).mul_left a₀
  have hall : ∀ i, KT a (M' ⧸ K f M' i) := by
    intro i
    by_cases hi : i ≤ i₀
    · obtain ⟨d, hd⟩ := hdvd i hi
      rw [hd]
      exact (hKT i).mul_right d
    · have hle : i₀ ≤ i := le_of_not_ge hi
      have heq : K f M' i₀ = K f M' i := hi₀ i hle
      obtain ⟨d, hd⟩ := hdvd i₀ le_rfl
      rw [hd]
      exact ((hKT i₀).mul_right d).of_linearEquiv
        ((Submodule.quotEquivOfEq _ _ heq).restrictScalars A)
  have hfilt : ∀ i, KT a (filt f M' i) := by
    intro i
    induction i with
    | zero => exact hKT₀.mul_right _
    | succ i ih =>
      have hGr : KT a (Gr f M' i) := (hall i).of_linearEquiv ((grEquiv f M' i).restrictScalars A)
      exact KT_filt_succ f M' i ih hGr
  have hcov : ∀ m : M, ∃ i, m ∈ filt f M' i := by
    intro m
    have hm : m ∈ Submodule.span B'[X] (G : Set M) := by rw [hG]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact ⟨0, Submodule.subset_span hx⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨max i j, Submodule.add_mem _ (filt_mono f M' (le_max_left i j) hi)
        (filt_mono f M' (le_max_right i j) hj)⟩
    | smul q x _ hx =>
      obtain ⟨i, hi⟩ := hx
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        obtain ⟨i₁, hi₁⟩ := h₁
        obtain ⟨i₂, hi₂⟩ := h₂
        refine ⟨max i₁ i₂, ?_⟩
        rw [add_smul]
        exact Submodule.add_mem _ (filt_mono f M' (le_max_left _ _) hi₁)
          (filt_mono f M' (le_max_right _ _) hi₂)
      | monomial n b =>
        refine ⟨i + n, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← hf, Polynomial.C_eq_algebraMap,
          algebraMap_smul]
        exact Submodule.smul_mem _ b (pow_apply_mem_filt f M' hi n)
  refine ⟨a, ha, ?_⟩
  refine KT.of_directed_cover (ι' := ℕ) (fun i => (filt f M' i).restrictScalars A) ?_ hcov hfilt
  exact (Monotone.directed_le fun i j hij => (filt_mono f M' hij : _))

end Step

section Induction

universe uM

variable [IsDomain A] [IsNoetherianRing A]

lemma finite_of_surjective_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (M : Type*) [AddCommGroup M] [Module S M] [Module R M]
    (hsmul : ∀ (r : R) (m : M), r • m = φ r • m) [Module.Finite S M] : Module.Finite R M := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := S) (M := M)
  refine ⟨G, ?_⟩
  rw [eq_top_iff]
  rintro m -
  have hm : m ∈ Submodule.span S (G : Set M) := by rw [hG]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul s x _ hx =>
    obtain ⟨r, rfl⟩ := hφ s
    rw [← hsmul]
    exact Submodule.smul_mem _ r hx

theorem mvPolynomial_case (n : ℕ) :
    ∀ (M : Type uM) [AddCommGroup M] [Module A M] [Module (MvPolynomial (Fin n) A) M]
      [IsScalarTower A (MvPolynomial (Fin n) A) M] [Module.Finite (MvPolynomial (Fin n) A) M],
      ∃ a : A, a ≠ 0 ∧ KT a M := by
  induction n with
  | zero =>
    intro M _ _ _ _ _
    have : Module.Finite A (MvPolynomial (Fin 0) A) :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toLinearEquiv.symm
    have : Module.Finite A M := Module.Finite.trans (MvPolynomial (Fin 0) A) M
    exact base_case
  | succ n ih =>
    intro M _ _ _ _ _
    let P := MvPolynomial (Fin n) A
    let e : MvPolynomial (Fin (n + 1)) A ≃ₐ[A] Polynomial P := MvPolynomial.finSuccEquiv A n
    let mPX : Module (Polynomial P) M := Module.compHom M e.symm.toRingEquiv.toRingHom
    let mP : Module P M := Module.compHom M (e.symm.toRingEquiv.toRingHom.comp Polynomial.C)
    have hPX : ∀ (q : Polynomial P) (m : M), q • m = e.symm q • m := fun _ _ => rfl
    have hP : ∀ (p : P) (m : M), p • m = e.symm (Polynomial.C p) • m := fun _ _ => rfl
    have : IsScalarTower A P M := IsScalarTower.of_algebraMap_smul fun r m => by
      rw [hP, ← Polynomial.algebraMap_apply, AlgEquiv.commutes, algebraMap_smul]
    have : IsScalarTower P (Polynomial P) M := IsScalarTower.of_algebraMap_smul fun p m => by
      rw [hPX, hP, Polynomial.algebraMap_eq]
    have : Module.Finite (Polynomial P) M :=
      finite_of_surjective_ringHom e.symm.toRingEquiv.toRingHom e.symm.surjective M
        (fun q m => hPX q m)
    have : IsNoetherianRing P := MvPolynomial.isNoetherianRing
    exact poly_step (B' := P) (fun N _ _ _ _ _ => ih N) M

theorem finiteType_case {B : Type*} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (M : Type uM) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] : ∃ a : A, a ≠ 0 ∧ KT a M := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  let P := MvPolynomial (Fin n) A
  let mP : Module P M := Module.compHom M φ.toRingHom
  have hP : ∀ (p : P) (m : M), p • m = φ p • m := fun _ _ => rfl
  have : IsScalarTower A P M := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [hP, AlgHom.commutes, algebraMap_smul]
  have : Module.Finite P M := finite_of_surjective_ringHom φ.toRingHom hφ M hP
  exact mvPolynomial_case n M

end Induction

section Convert

variable {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

theorem flat_of_isLocalizedModule (S : Submonoid A) (g : M →ₗ[A] M') [IsLocalizedModule S g]
    (h : ∀ (I : Ideal A) (k : M ⊗[A] I), LinearMap.lTensor M I.subtype k = 0 → ∃ s ∈ S, s • k = 0) :
    Module.Flat A M' := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let GX := TensorProduct.AlgebraTensorModule.rTensor A (↥I) g
  let GY := TensorProduct.AlgebraTensorModule.rTensor A A g
  have hX : IsLocalizedModule S GX := inferInstance
  have hY : IsLocalizedModule S GY := inferInstance
  have hmap : IsLocalizedModule.map S GX GY
      (TensorProduct.AlgebraTensorModule.lTensor A M I.subtype) =
      TensorProduct.AlgebraTensorModule.lTensor A M' I.subtype :=
    IsLocalizedModule.map_lTensor A S I.subtype g
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨⟨k, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S GX z
  simp only [Function.uncurry_apply_pair] at hz ⊢
  have h1 : IsLocalizedModule.mk' GY
      (TensorProduct.AlgebraTensorModule.lTensor A M I.subtype k) s = 0 := by
    rw [← IsLocalizedModule.map_mk' S GX GY, hmap,
      TensorProduct.AlgebraTensorModule.coe_lTensor, hz]
  obtain ⟨s', hs'⟩ := (IsLocalizedModule.mk'_eq_zero' GY s).mp h1
  have h2 : LinearMap.lTensor M I.subtype (s'.1 • k) = 0 := by
    rw [map_smul, ← TensorProduct.AlgebraTensorModule.coe_lTensor (A := A)]
    exact hs'
  obtain ⟨s'', hs''S, hs''⟩ := h I _ h2
  rw [IsLocalizedModule.mk'_eq_zero' GX s]
  refine ⟨⟨s'', hs''S⟩ * s', ?_⟩
  rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
  exact hs''

variable {B : Type*} [CommRing B] [Algebra A B] [Module B M] [IsScalarTower A B M]

theorem isLocalizedModule_powers (a : A) :
    IsLocalizedModule (Submonoid.powers a)
      ((TensorProduct.mk B
        (Localization (Submonoid.powers (algebraMap A B a))) M 1).restrictScalars A) := by
  set T : Submonoid B := Submonoid.powers (algebraMap A B a)
  set Ba := Localization T
  have hT : IsLocalizedModule T (TensorProduct.mk B Ba M 1) := inferInstance
  have hmemT : ∀ t ∈ T, ∃ n : ℕ, algebraMap A B (a ^ n) = t := fun t ht => by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ht
    exact ⟨n, map_pow _ _ _⟩
  refine (isLocalizedModule_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨s, n, rfl⟩
    have hu := hT.map_units ⟨algebraMap A B a ^ n, n, rfl⟩
    rw [Module.End.isUnit_iff] at hu ⊢
    have heq : ⇑((algebraMap A (Module.End A (Ba ⊗[B] M))) (a ^ n)) =
        ⇑((algebraMap B (Module.End B (Ba ⊗[B] M))) (algebraMap A B a ^ n)) := by
      funext y
      change (a ^ n) • y = (algebraMap A B a ^ n) • y
      rw [← map_pow, algebraMap_smul]
    rw [heq]
    exact hu
  · intro y
    obtain ⟨⟨m, t, ht⟩, hmt⟩ := hT.surj y
    obtain ⟨n, hn⟩ := hmemT t ht
    refine ⟨⟨m, ⟨a ^ n, n, rfl⟩⟩, ?_⟩
    change (a ^ n) • y = _
    rw [← algebraMap_smul B (a ^ n) y, hn]
    exact hmt
  · intro x₁ x₂ hx
    obtain ⟨⟨t, ht⟩, htx⟩ := hT.exists_of_eq hx
    obtain ⟨n, hn⟩ := hmemT t ht
    refine ⟨⟨a ^ n, n, rfl⟩, ?_⟩
    change (a ^ n) • x₁ = (a ^ n) • x₂
    rw [← algebraMap_smul B (a ^ n) x₁, ← algebraMap_smul B (a ^ n) x₂, hn]
    exact htx

end Convert

theorem genericFlatness {A B M : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] :
    ∃ a : A, a ≠ 0 ∧
      Module.Flat A (Localization (Submonoid.powers (algebraMap A B a)) ⊗[B] M) := by
  obtain ⟨a, ha, hKT⟩ := finiteType_case (A := A) (B := B) M
  refine ⟨a, ha, ?_⟩
  have := isLocalizedModule_powers (M := M) (B := B) a
  refine flat_of_isLocalizedModule (Submonoid.powers a)
    ((TensorProduct.mk B
      (Localization (Submonoid.powers (algebraMap A B a))) M 1).restrictScalars A)
    fun I k hk => ?_
  obtain ⟨n, hn⟩ := hKT I k hk
  exact ⟨a ^ n, ⟨n, rfl⟩, hn⟩

end GenericFlatness


end


end Module_Flat_exists_ne_zero_flat_localization_tensorProduct
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation

noncomputable section
namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_Flat_exists_ne_zero_flat_localization_tensorProduct
open TensorProduct
open TensorProduct in
theorem s4root_Module_Flat_exists_ne_zero_flat_localization_tensorProduct
    {A B M : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] :
    ∃ a : A, a ≠ 0 ∧
      Module.Flat A (Localization (Submonoid.powers (algebraMap A B a)) ⊗[B] M) :=
  GenericFlatness.genericFlatness

end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_Flat_exists_ne_zero_flat_localization_tensorProduct

alias Module.Flat.exists_ne_zero_flat_localization_tensorProduct := AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_Flat_exists_ne_zero_flat_localization_tensorProduct.s4root_Module_Flat_exists_ne_zero_flat_localization_tensorProduct

end

end Src_DotTwoNeronPort130

section Src_DotTwoNeronPort285

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd

open TensorProduct

namespace FibreStalkBC

variable {A R S k : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing k]
  [Algebra A R] [Algebra A k] [Algebra A S] [Algebra R S] [IsScalarTower A R S]

noncomputable abbrev tensorAlgebra : Algebra (R ⊗[A] k) (S ⊗[A] k) :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A R S) (AlgHom.id A k)).toRingHom.toAlgebra

noncomputable local instance tensorAlgebraLocalInst1 : Algebra (R ⊗[A] k) (S ⊗[A] k) :=
  tensorAlgebra

theorem algebraMap_tensor_tmul (r : R) (c : k) :
    algebraMap (R ⊗[A] k) (S ⊗[A] k) (r ⊗ₜ c) = algebraMap R S r ⊗ₜ c := rfl

noncomputable def cancelEquiv :
    ((R ⊗[A] k) ⊗[R] S) ≃ₐ[R ⊗[A] k] (S ⊗[A] k) := by
  let e₁ : ((R ⊗[A] k) ⊗[R] S) ≃ₐ[R] (S ⊗[R] (R ⊗[A] k)) := Algebra.TensorProduct.comm R (R ⊗[A] k)
    S
  let e₂ : (S ⊗[R] (R ⊗[A] k)) ≃ₐ[S] (S ⊗[A] k) := Algebra.TensorProduct.cancelBaseChange A R S S k
  refine AlgEquiv.ofRingEquiv (f := e₁.toRingEquiv.trans e₂.toRingEquiv) ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r c =>
    change e₂ (e₁ ((r ⊗ₜ[A] c) ⊗ₜ[R] (1 : S))) = algebraMap R S r ⊗ₜ c
    simp [e₁, e₂, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
      Algebra.smul_def]
  | add x y hx hy =>
    simp only [map_add]
    rw [hx, hy]

theorem isLocalization_tensor (M : Submonoid R) [IsLocalization M S] :
    IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[A] k) M) (S ⊗[A] k) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[A] k) M) ((R ⊗[A] k) ⊗[R] S) :=
    IsLocalization.tensor (R := R) (S := R ⊗[A] k) (A := S) M
  exact IsLocalization.isLocalization_of_algEquiv (R := R ⊗[A] k) (S := (R ⊗[A] k) ⊗[R] S) (P := S
    ⊗[A] k)
    (Algebra.algebraMapSubmonoid (R ⊗[A] k) M) (cancelEquiv (A := A) (R := R) (S := S) (k := k))

end FibreStalkBC

namespace FibreStalkBC

variable {A R S k : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing k]
  [Algebra A R] [Algebra A k] [Algebra A S] [Algebra R S] [IsScalarTower A R S]

noncomputable local instance tensorAlgebraLocalInst2 : Algebra (R ⊗[A] k) (S ⊗[A] k) :=
  tensorAlgebra

theorem isScalarTower_tensor : IsScalarTower R (R ⊗[A] k) (S ⊗[A] k) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := R ⊗[A] k) (A := S ⊗[A] k) fun r => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self,
      RingHom.id_apply, algebraMap_tensor_tmul]

theorem core (𝔭 : Ideal R) [𝔭.IsPrime] [IsLocalization.AtPrime S 𝔭]
    (𝔔 : Ideal (R ⊗[A] k)) [h𝔔 : 𝔔.IsPrime]
    (hQp : 𝔔.comap (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := R) (B :=
      k)).toRingHom = 𝔭)
    (Tq : Type*) [CommRing Tq] [Algebra (R ⊗[A] k) Tq] [IsLocalization.AtPrime Tq 𝔔]
    (φ : S →+* Tq) (hφ : ∀ r : R, φ (algebraMap R S r) = algebraMap (R ⊗[A] k) Tq (r ⊗ₜ 1)) :
    haveI := IsLocalization.AtPrime.isLocalRing S 𝔭
    ∃ (𝔮 : Ideal (S ⊗[A] k)) (_ : 𝔮.IsPrime) (e : Tq ≃+* Localization.AtPrime 𝔮),
      𝔮.comap (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := k)).toRingHom =
        IsLocalRing.maximalIdeal S ∧
      (∀ s : S, e (φ s) = algebraMap (S ⊗[A] k) (Localization.AtPrime 𝔮) (s ⊗ₜ[A] 1)) ∧
      (∀ c : k, e (algebraMap (R ⊗[A] k) Tq ((1 : R) ⊗ₜ[A] c)) = algebraMap (S ⊗[A] k)
        (Localization.AtPrime 𝔮) ((1 : S) ⊗ₜ[A] c)) := by
  have := IsLocalization.AtPrime.isLocalRing S 𝔭
  have := isScalarTower_tensor (A := A) (R := R) (S := S) (k := k)
  set T := R ⊗[A] k
  set M : Submonoid T := Algebra.algebraMapSubmonoid T 𝔭.primeCompl with hM
  have hloc : IsLocalization M (S ⊗[A] k) := isLocalization_tensor 𝔭.primeCompl
  have hdisj : Disjoint (M : Set T) (𝔔 : Set T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrQ
    apply hr
    rw [← hQp]
    exact hrQ
  let 𝔮 : Ideal (S ⊗[A] k) := 𝔔.map (algebraMap T (S ⊗[A] k))
  have h𝔮 : 𝔮.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M (S ⊗[A] k) 𝔔 h𝔔 hdisj
  have hunder : 𝔮.comap (algebraMap T (S ⊗[A] k)) = 𝔔 :=
    IsLocalization.under_map_of_isPrime_disjoint M (S ⊗[A] k) h𝔔 hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime 𝔮) (𝔮.comap (algebraMap T (S ⊗[A] k))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime 𝔮) 𝔮
  have hN : 𝔔.primeCompl = (Ideal.comap (algebraMap T (S ⊗[A] k)) 𝔮).primeCompl := by
    ext x
    change x ∉ 𝔔 ↔ x ∉ Ideal.comap (algebraMap T (S ⊗[A] k)) 𝔮
    rw [hunder]
  have : IsLocalization.AtPrime (Localization.AtPrime 𝔮) 𝔔 := by
    change IsLocalization 𝔔.primeCompl (Localization.AtPrime 𝔮)
    rw [hN]
    exact this
  let e : Tq ≃ₐ[T] Localization.AtPrime 𝔮 := IsLocalization.algEquiv 𝔔.primeCompl Tq
    (Localization.AtPrime 𝔮)
  refine ⟨𝔮, h𝔮, e.toRingEquiv, ?_, ?_, ?_⟩
  · have hle : IsLocalRing.maximalIdeal S ≤ 𝔮.comap (Algebra.TensorProduct.includeLeft (R := A) (S
      := A) (A := S) (B := k)).toRingHom := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 S, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_comap]
      change algebraMap R S r ⊗ₜ[A] (1 : k) ∈ 𝔮
      rw [← algebraMap_tensor_tmul]
      apply Ideal.mem_map_of_mem
      rw [← hQp] at hr
      exact hr
    refine ((IsLocalRing.maximalIdeal.isMaximal S).eq_of_le ?_ hle).symm
    intro htop
    apply h𝔮.ne_top
    rw [Ideal.eq_top_iff_one] at htop ⊢
    simpa only [Ideal.mem_comap, map_one] using htop
  · intro s
    suffices h : (e.toRingEquiv.toRingHom.comp φ) =
        (algebraMap (S ⊗[A] k) (Localization.AtPrime 𝔮)).comp
          (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := k)).toRingHom by
      exact congrArg (fun f : S →+* Localization.AtPrime 𝔮 => f s) h
    refine IsLocalization.ringHom_ext 𝔭.primeCompl ?_
    ext r
    change e (φ (algebraMap R S r)) = algebraMap (S ⊗[A] k) (Localization.AtPrime 𝔮) (algebraMap R
      S r ⊗ₜ[A] 1)
    rw [hφ, ← algebraMap_tensor_tmul, ← IsScalarTower.algebraMap_apply]
    exact e.commutes (r ⊗ₜ 1)
  · intro c
    change e (algebraMap T Tq ((1 : R) ⊗ₜ[A] c)) = _
    rw [e.commutes ((1 : R) ⊗ₜ[A] c), IsScalarTower.algebraMap_apply T (S ⊗[A] k)
      (Localization.AtPrime 𝔮), algebraMap_tensor_tmul,
      map_one]

end FibreStalkBC

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry

universe u

open AlgebraicCurves.Geometry.Schemes.Proofs in
open exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd in
open TensorProduct in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd
    {A : Type u} [CommRing A] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A))
    (k : Type u) [CommRing k] [Algebra A k]
    (x : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k))))) :
    letI z := (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base x
    letI : Algebra A (X.presheaf.stalk z) :=
      ((X.presheaf.germ ⊤ z trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
        A)).inv.hom)).toAlgebra
    ∃ (𝔮 : Ideal ((X.presheaf.stalk z) ⊗[A] k)) (_ : 𝔮.IsPrime)
      (e : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).presheaf.stalk x ≃+*
        Localization.AtPrime 𝔮),
      𝔮.comap (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := X.presheaf.stalk z) (B :=
        k)).toRingHom =
        IsLocalRing.maximalIdeal (X.presheaf.stalk z) ∧
      (∀ s : X.presheaf.stalk z,
        e (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).stalkMap x).hom s) =
          algebraMap ((X.presheaf.stalk z) ⊗[A] k) (Localization.AtPrime 𝔮) (s ⊗ₜ[A] 1)) ∧
      (∀ c : k,
        e ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).presheaf.germ ⊤ x trivial
            ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) =
          algebraMap ((X.presheaf.stalk z) ⊗[A] k) (Localization.AtPrime 𝔮) (1 ⊗ₜ[A] c)) := by
  classical
  have 𝒰 : X.AffineOpenCover := X.affineOpenCover
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰.openCover f (Spec.map (CommRingCat.ofHom (algebraMap A
    k)))
  obtain ⟨j, y, hyx⟩ := 𝒱.exists_eq x
  set! Rj : CommRingCat := 𝒰.X j with hRj
  set! fj : Spec Rj ⟶ X := 𝒰.f j with hfj
  let φ : CommRingCat.of A ⟶ Rj := (Spec.fullyFaithful.preimage (fj ≫ f)).unop
  have hφ : Spec.map φ = fj ≫ f := Spec.fullyFaithful.map_preimage (fj ≫ f)
  let : Algebra A Rj := φ.hom.toAlgebra
  have hφ' : CommRingCat.ofHom (algebraMap A Rj) = φ := rfl
  let ec : pullback (Spec.map (CommRingCat.ofHom (algebraMap A Rj))) (Spec.map (CommRingCat.ofHom
    (algebraMap A k))) ≅ 𝒱.X j :=
    pullback.congrHom (by rw [hφ', hφ]; rfl) rfl
  let eT : Spec (CommRingCat.of (Rj ⊗[A] k)) ≅ 𝒱.X j := (pullbackSpecIso A Rj k).symm ≪≫ ec
  let w : ↥(Spec (CommRingCat.of (Rj ⊗[A] k))) := eT.inv.base y
  have hw : eT.hom.base w = y :=
    congrArg (fun (g : 𝒱.X j ⟶ 𝒱.X j) => g.base y) eT.inv_hom_id
  set! ι : Spec (CommRingCat.of (Rj ⊗[A] k)) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap
    A k))) := eT.hom ≫ 𝒱.f j with hι
  have hxι : ι.base w = x := by
    rw [← hyx, ← hw, hι]; rfl
  have hvfst : 𝒱.f j ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k))) =
      pullback.fst (𝒰.openCover.f j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap A k))) ≫
        𝒰.openCover.f j := by
    change (pullback.map _ _ _ _ (𝒰.openCover.f j) (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ≫ _ = _
    exact pullback.lift_fst _ _ _
  have hvsnd : 𝒱.f j ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k))) =
      pullback.snd (𝒰.openCover.f j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap A k))) := by
    change (pullback.map _ _ _ _ (𝒰.openCover.f j) (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ≫ _ = _
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hcong (C : Type (u + 1)) [Category.{u} C] [HasPullbacks C]
      {P Q S : C} {a b : P ⟶ S} {c d : Q ⟶ S} (h : a = b) (k : c = d) :
      ((pullback.congrHom h k).hom ≫ pullback.fst b d = pullback.fst a c) ∧
        ((pullback.congrHom h k).hom ≫ pullback.snd b d = pullback.snd a c) := by
    cases h
    cases k
    constructor <;> simp only [pullback.congrHom_hom, pullback.map,
      pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  have hec := hcong Scheme.{u}
    (a := Spec.map (CommRingCat.ofHom (algebraMap A Rj)))
    (b := 𝒰.openCover.f j ≫ f)
    (c := Spec.map (CommRingCat.ofHom (algebraMap A k)))
    (d := Spec.map (CommRingCat.ofHom (algebraMap A k))) (by rw [hφ', hφ]; rfl) rfl
  have hecfst : ec.hom ≫ pullback.fst (𝒰.openCover.f j ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap A k))) = pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap A Rj)))
      (Spec.map (CommRingCat.ofHom (algebraMap A k))) := hec.1
  have hecsnd : ec.hom ≫ pullback.snd (𝒰.openCover.f j ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap A k))) = pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap A Rj)))
      (Spec.map (CommRingCat.ofHom (algebraMap A k))) := hec.2
  have hιfst : ι ≫ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := (Rj :
        Type u)) (B := k))) ≫ fj := by
    let q : Spec (CommRingCat.of (Rj ⊗[A] k)) ⟶ 𝒱.X j := (pullbackSpecIso A Rj k).inv ≫ ec.hom
    have hp : q ≫ pullback.fst (𝒰.openCover.f j ≫ f)
        (Spec.map (CommRingCat.ofHom (algebraMap A k))) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (R := A) (A := (Rj : Type u)) (B := k))) :=
      (Category.assoc _ _ _).trans ((congrArg
        (fun m : pullback (Spec.map (CommRingCat.ofHom (algebraMap A Rj)))
          (Spec.map (CommRingCat.ofHom (algebraMap A k))) ⟶ Spec Rj =>
            (pullbackSpecIso A Rj k).inv ≫ m) hecfst).trans (pullbackSpecIso_inv_fst A Rj k))
    exact (Category.assoc q (𝒱.f j) _).trans ((congrArg
      (fun m : 𝒱.X j ⟶ X => q ≫ m) hvfst).trans
        ((Category.assoc q _ (𝒰.openCover.f j)).symm.trans
          (congrArg (fun m : Spec (CommRingCat.of (Rj ⊗[A] k)) ⟶ Spec Rj => m ≫ fj) hp)))
  have hιsnd : ι ≫ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := (Rj : Type u))
        (B := k)).toRingHom) := by
    let q : Spec (CommRingCat.of (Rj ⊗[A] k)) ⟶ 𝒱.X j := (pullbackSpecIso A Rj k).inv ≫ ec.hom
    have hp : q ≫ pullback.snd (𝒰.openCover.f j ≫ f)
        (Spec.map (CommRingCat.ofHom (algebraMap A k))) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := A) (A := (Rj : Type u)) (B := k)).toRingHom) :=
      (Category.assoc _ _ _).trans ((congrArg
        (fun m : pullback (Spec.map (CommRingCat.ofHom (algebraMap A Rj)))
          (Spec.map (CommRingCat.ofHom (algebraMap A k))) ⟶ Spec (CommRingCat.of k) =>
            (pullbackSpecIso A Rj k).inv ≫ m) hecsnd).trans (pullbackSpecIso_inv_snd A Rj k))
    exact (Category.assoc q (𝒱.f j) _).trans ((congrArg
      (fun m : 𝒱.X j ⟶ Spec (CommRingCat.of k) => q ≫ m) hvsnd).trans hp)
  have : w.asIdeal.IsPrime := w.isPrime
  set! T : Type u := (Rj : Type u) ⊗[A] k with hT
  set! incl : CommRingCat.of (Rj : Type u) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := (Rj : Type u)) (B :=
      k)) with hincl
  set! w₁ : PrimeSpectrum Rj := PrimeSpectrum.comap incl.hom w with hw₁
  have hw₁' : (Spec.map incl).base w = w₁ := rfl
  have hzpt : (ι ≫ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k))))).base w =
    (Spec.map incl ≫ fj).base w := by rw [hιfst]
  have hz₁ : (Spec.map incl ≫ fj).base w = fj.base w₁ := rfl
  have hfjIO : IsOpenImmersion fj := 𝒰.map_prop j
  have : IsIso (fj.stalkMap w₁) := (IsOpenImmersion.iff_isIso_stalkMap.mp hfjIO).2 w₁
  have hιOpenImm : IsOpenImmersion ι := by rw [hι]; infer_instance
  have : IsIso (ι.stalkMap w) := (IsOpenImmersion.iff_isIso_stalkMap.mp hιOpenImm).2 w
  let eZ : X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base
    (ι.base w)) ≅ X.presheaf.stalk (fj.base w₁) :=
    X.presheaf.stalkCongr (.of_eq hzpt)
  let eJ : X.presheaf.stalk (fj.base w₁) ≅ (Spec Rj).presheaf.stalk w₁ := asIso (fj.stalkMap w₁)
  let eS : X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base
    (ι.base w)) ≅ CommRingCat.of (Localization.AtPrime w₁.asIdeal) :=
    eZ ≪≫ eJ ≪≫ Spec.stalkIso Rj w₁
  let rS : (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base
    (ι.base w)) : Type u) ≃+* Localization.AtPrime w₁.asIdeal :=
    eS.commRingCatIsoToRingEquiv
  let algRjS : Algebra Rj (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom
    (algebraMap A k)))).base (ι.base w))) :=
    (rS.symm.toRingHom.comp (algebraMap Rj (Localization.AtPrime w₁.asIdeal))).toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom
    (algebraMap A k)))).base (ι.base w)) : Type u) w₁.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv (R := Rj) (S := Localization.AtPrime w₁.asIdeal)
      w₁.asIdeal.primeCompl
      (AlgEquiv.ofRingEquiv (f := rS.symm) (fun r => rfl))
  let instA : Algebra A (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap
    A k)))).base (ι.base w))) :=
    ((X.presheaf.germ ⊤ ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base
      (ι.base w)) trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)).toAlgebra
  have hrS : ∀ a : A, rS (X.presheaf.germ ⊤ ((pullback.fst f (Spec.map (CommRingCat.ofHom
    (algebraMap A k)))).base (ι.base w)) trivial (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of
    A)).inv a))) =
      algebraMap Rj (Localization.AtPrime w₁.asIdeal) (φ a) := by
    intro a
    change (Spec.stalkIso Rj w₁).hom (fj.stalkMap w₁ (eZ.hom
      (X.presheaf.germ ⊤ ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base
        (ι.base w)) trivial (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))))) = _
    have s1 : eZ.hom (X.presheaf.germ ⊤ ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A
      k)))).base (ι.base w)) trivial
        (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))) =
        X.presheaf.germ ⊤ (fj.base w₁) trivial (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv
          a)) := by
      simp only [eZ, TopCat.Presheaf.stalkCongr_hom]
      exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤) trivial
        (Inseparable.of_eq hzpt).ge _
    rw [s1]
    erw [Scheme.Hom.germ_stalkMap_apply fj ⊤ w₁ trivial]
    have s345 : fj.app ⊤ (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
        (Scheme.ΓSpecIso Rj).inv (φ a) := by
      have h1 : fj.app ⊤ (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
          (fj ≫ f).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
        rw [Scheme.Hom.comp_appTop]; rfl
      rw [h1, ← hφ]
      have h2 := Scheme.ΓSpecIso_inv_naturality φ
      have h3 := congrArg (fun g : CommRingCat.of A ⟶ Γ(Spec Rj, ⊤) => g.hom a) h2
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
      exact h3.symm
    erw [s345]
    have s6 := congrArg (fun g : Γ(Spec Rj, ⊤) ⟶ CommRingCat.of (Localization.AtPrime w₁.asIdeal) =>
      g.hom ((Scheme.ΓSpecIso Rj).inv (φ a))) (Spec.germ_stalkMapIso_hom w₁)
    erw [s6]
    exact congrArg (algebraMap Rj (Localization.AtPrime w₁.asIdeal))
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Rj) (φ a))
  have : IsScalarTower A Rj (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom
    (algebraMap A k)))).base (ι.base w))) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      apply rS.injective
      change rS (X.presheaf.germ ⊤ ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A
        k)))).base (ι.base w)) trivial (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))) =
        rS (rS.symm (algebraMap Rj (Localization.AtPrime w₁.asIdeal) (φ.hom a)))
      rw [hrS, RingEquiv.apply_symm_apply]
  let φS : (X.presheaf.stalk ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base
    (ι.base w)) : Type u) →+* Localization.AtPrime w.asIdeal :=
    (Spec.stalkIso (CommRingCat.of T) w).hom.hom.comp ((ι.stalkMap w).hom.comp ((pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap A k)))).stalkMap (ι.base w)).hom)
  have hφS : ∀ r : Rj, φS (algebraMap Rj _ r) = algebraMap T (Localization.AtPrime w.asIdeal) (r ⊗ₜ
    1) := by
    intro r
    change (Spec.stalkIso (CommRingCat.of T) w).hom (ι.stalkMap w ((pullback.fst f (Spec.map
      (CommRingCat.ofHom (algebraMap A k)))).stalkMap (ι.base w)
      (rS.symm (algebraMap Rj (Localization.AtPrime w₁.asIdeal) r)))) = _
    have t1 : ∀ v, ι.stalkMap w ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A
      k)))).stalkMap (ι.base w) v) = (ι ≫ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap
      A k))))).stalkMap w v :=
      fun v => (congrArg (fun g : X.presheaf.stalk _ ⟶ _ => g.hom v) (Scheme.Hom.stalkMap_comp ι
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))) w)).symm
    rw [t1]
    rw [Scheme.Hom.stalkMap_congr_hom _ _ hιfst w]
    rw [Scheme.Hom.stalkMap_comp]
    change (Spec.stalkIso (CommRingCat.of T) w).hom ((Spec.map incl).stalkMap w (fj.stalkMap w₁
      (eZ.hom
      (rS.symm (algebraMap Rj (Localization.AtPrime w₁.asIdeal) r))))) = _
    have t4 : ∀ q, rS.symm q = eZ.inv (eJ.inv ((Spec.stalkIso Rj w₁).inv q)) := fun q => rfl
    rw [t4, Iso.inv_hom_id_apply]
    have t5 : ∀ u, fj.stalkMap w₁ (eJ.inv u) = u := fun u => Iso.inv_hom_id_apply eJ u
    rw [t5]
    have t6 := congrArg (fun g : (Spec Rj).presheaf.stalk w₁ ⟶ (Spec (CommRingCat.of
      T)).presheaf.stalk w =>
      (Spec.stalkIso (CommRingCat.of T) w).hom (g ((Spec.stalkIso Rj w₁).inv (algebraMap Rj
        (Localization.AtPrime w₁.asIdeal) r))))
      (Scheme.localRingHom_comp_stalkIso incl w).symm
    simp only [CommRingCat.comp_apply] at t6
    erw [t6]
    change (Spec.stalkIso (CommRingCat.of T) w).hom ((Spec.stalkIso (CommRingCat.of T) w).inv
      (Localization.localRingHom w₁.asIdeal w.asIdeal incl.hom rfl ((Spec.stalkIso Rj w₁).hom
        ((Spec.stalkIso Rj w₁).inv
        (algebraMap Rj (Localization.AtPrime w₁.asIdeal) r))))) = _
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    exact Localization.localRingHom_to_map w₁.asIdeal w.asIdeal incl.hom rfl r
  have hQp : (w.asIdeal).comap (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := (Rj :
    Type u)) (B := k)).toRingHom =
      w₁.asIdeal := rfl
  obtain ⟨𝔮, h𝔮, e, hcomap, hcompat, hcompatk⟩ :=
    FibreStalkBC.core (A := A) (R := (Rj : Type u)) (S := (X.presheaf.stalk ((pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base (ι.base w)) : Type u)) (k := k)
      w₁.asIdeal w.asIdeal hQp (Localization.AtPrime w.asIdeal) φS hφS
  subst hxι
  have hK : ∀ c : k, (Spec.stalkIso (CommRingCat.of ((Rj : Type u) ⊗[A] k)) w).hom (ι.stalkMap w
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).presheaf.germ ⊤ (ι.base w)
        trivial
        ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).appTop ((Scheme.ΓSpecIso
          (CommRingCat.of k)).inv c)))) =
      algebraMap ((Rj : Type u) ⊗[A] k) (Localization.AtPrime w.asIdeal) ((1 : (Rj : Type u)) ⊗ₜ[A]
        c) := by
    intro c
    erw [Scheme.Hom.germ_stalkMap_apply ι ⊤ w trivial]
    have s1 : ι.app ⊤ ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
        (Scheme.ΓSpecIso (CommRingCat.of ((Rj : Type u) ⊗[A] k))).inv ((1 : (Rj : Type u)) ⊗ₜ[A] c)
          := by
      have h1 : ι.app ⊤ ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
          (ι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
        rw [Scheme.Hom.comp_appTop]; rfl
      rw [h1, hιsnd]
      have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := A) (A := (Rj : Type u)) (B := k)).toRingHom)
      have h3 := congrArg (fun g : CommRingCat.of k ⟶ Γ(Spec (CommRingCat.of ((Rj : Type u) ⊗[A]
        k)), ⊤) => g.hom c) h2
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
      exact h3.symm
    erw [s1]
    have s6 := congrArg (fun g : Γ(Spec (CommRingCat.of ((Rj : Type u) ⊗[A] k)), ⊤) ⟶
      CommRingCat.of (Localization.AtPrime w.asIdeal) =>
      g.hom ((Scheme.ΓSpecIso (CommRingCat.of ((Rj : Type u) ⊗[A] k))).inv ((1 : (Rj : Type u))
        ⊗ₜ[A] c))) (Spec.germ_stalkMapIso_hom w)
    erw [s6]
    exact congrArg (algebraMap ((Rj : Type u) ⊗[A] k) (Localization.AtPrime w.asIdeal))
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ((Rj : Type u) ⊗[A] k)))
        ((1 : (Rj : Type u)) ⊗ₜ[A] c))
  refine ⟨𝔮, h𝔮, ((asIso (ι.stalkMap w)) ≪≫ Spec.stalkIso (CommRingCat.of T)
    w).commRingCatIsoToRingEquiv.trans e, hcomap,
    fun s => hcompat s, fun c => ?_⟩
  change e ((Spec.stalkIso (CommRingCat.of ((Rj : Type u) ⊗[A] k)) w).hom (ι.stalkMap w _)) = _
  exact (congrArg (fun t : Localization.AtPrime w.asIdeal => e t) (hK c)).trans
    (hcompatk c)
end AlgebraicGeometry
end ProofImplementation

end Src_DotTwoNeronPort285

section Src_DotTwoNeronPort305

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct

universe u

namespace Module


end Module
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
open Module
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u
namespace Module

variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S']

noncomputable def locTensorBaseChangeEquiv (M : Type*) [AddCommGroup M] [Module S M]
    (q' : PrimeSpectrum S')
    [Algebra (Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal) (Localization.AtPrime
      q'.asIdeal)]
    [IsScalarTower S (Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal)
      (Localization.AtPrime q'.asIdeal)] :
    (Localization.AtPrime q'.asIdeal) ⊗[S'] (S' ⊗[S] M) ≃ₗ[Localization.AtPrime q'.asIdeal]
      (Localization.AtPrime q'.asIdeal) ⊗[Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal]
        ((Localization.AtPrime (q'.comap (algebraMap S S')).asIdeal) ⊗[S] M) :=
  (AlgebraTensorModule.cancelBaseChange S S' (Localization.AtPrime q'.asIdeal)
    (Localization.AtPrime q'.asIdeal) M).trans
    (AlgebraTensorModule.cancelBaseChange S (Localization.AtPrime (q'.comap (algebraMap S
      S')).asIdeal)
      (Localization.AtPrime q'.asIdeal) (Localization.AtPrime q'.asIdeal) M).symm

theorem comap_notMem_support_of_notMem_support_baseChange [Module.Flat S S']
    (M : Type*) [AddCommGroup M] [Module S M]
    (q' : PrimeSpectrum S') (hq' : q' ∉ Module.support S' (S' ⊗[S] M)) :
    q'.comap (algebraMap S S') ∉ Module.support S M := by
  set q := q'.comap (algebraMap S S') with hq
  have : q'.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver q.asIdeal q'.asIdeal
  have : IsLocalHom (algebraMap (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal))
    :=
    Localization.isLocalHom_localRingHom q.asIdeal q'.asIdeal (algebraMap S S') Ideal.LiesOver.over
  have : Module.FaithfullyFlat (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [Module.notMem_support_iff] at hq' ⊢
  have e₁ := (LocalizedModule.equivTensorProduct q'.asIdeal.primeCompl (S' ⊗[S] M)).toEquiv
  have : Subsingleton ((Localization.AtPrime q'.asIdeal) ⊗[S'] (S' ⊗[S] M)) := e₁.symm.subsingleton
  have : Subsingleton ((Localization.AtPrime q'.asIdeal) ⊗[Localization.AtPrime q.asIdeal]
      ((Localization.AtPrime q.asIdeal) ⊗[S] M)) :=
    (locTensorBaseChangeEquiv M q').symm.toEquiv.subsingleton
  have : Subsingleton ((Localization.AtPrime q.asIdeal) ⊗[S] M) :=
    Module.FaithfullyFlat.lTensor_reflects_triviality (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q'.asIdeal) _
  exact (LocalizedModule.equivTensorProduct q.asIdeal.primeCompl M).toEquiv.subsingleton

theorem comap_mem_freeLocus_of_mem_freeLocus_baseChange [Module.Flat S S']
    (N : Type*) [AddCommGroup N] [Module S N] [Module.FinitePresentation S N]
    (q' : PrimeSpectrum S') (hq' : q' ∈ Module.freeLocus S' (S' ⊗[S] N)) :
    q'.comap (algebraMap S S') ∈ Module.freeLocus S N := by
  set q := q'.comap (algebraMap S S') with hq
  have : q'.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver q.asIdeal q'.asIdeal
  have : IsLocalHom (algebraMap (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal))
    :=
    Localization.isLocalHom_localRingHom q.asIdeal q'.asIdeal (algebraMap S S') Ideal.LiesOver.over
  have : Module.FaithfullyFlat (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime q'.asIdeal)] at hq'
  rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime q.asIdeal)]
  have := hq'
  have : Module.Free (Localization.AtPrime q'.asIdeal)
      ((Localization.AtPrime q'.asIdeal) ⊗[Localization.AtPrime q.asIdeal]
        ((Localization.AtPrime q.asIdeal) ⊗[S] N)) :=
    Module.Free.of_equiv (locTensorBaseChangeEquiv N q')
  have : Module.Flat (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[S] N) :=
    Module.Flat.of_flat_tensorProduct (Localization.AtPrime q.asIdeal) _ (Localization.AtPrime
      q'.asIdeal)
  exact Module.free_of_flat_of_isLocalRing

end Module
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u

namespace AlgebraicGeometry


namespace SmoothLocusBC

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u
namespace AlgebraicGeometry
namespace SmoothLocusBC

open Algebra.TensorProduct in
theorem flat_right_baseChange {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A'] [Algebra A
  B] [Algebra A A']
    [Module.Flat A A'] :
    let : Algebra B (A' ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    Module.Flat B (A' ⊗[A] B) := by
  intro sharedOwner1
  let e₀ := (Algebra.TensorProduct.comm A A' B).toLinearEquiv.toAddEquiv
  have hsmul : ∀ (b : B) (z : A' ⊗[A] B), e₀ (b • z) = b • e₀ z := by
    intro b z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t b₀ =>
      change (Algebra.TensorProduct.comm A A' B) (((1 : A') ⊗ₜ[A] b) * (t ⊗ₜ[A] b₀)) =
        b • (Algebra.TensorProduct.comm A A' B) (t ⊗ₜ[A] b₀)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  let e : (A' ⊗[A] B) ≃ₗ[B] (B ⊗[A] A') := { e₀ with map_smul' := hsmul }
  exact Module.Flat.of_linearEquiv e

theorem isSmoothAt_comap_of_isSmoothAt_baseChange
    {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A'] [Algebra A B] [Algebra A A']
    [Algebra.FinitePresentation A B] [Module.Flat A A']
    (q' : Ideal (A' ⊗[A] B)) [q'.IsPrime] (h : Algebra.IsSmoothAt A' q') :
    Algebra.IsSmoothAt A (q'.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A]
      B).toRingHom) := by
  let algB : Algebra B (A' ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat B (A' ⊗[A] B) := flat_right_baseChange
  let P' : PrimeSpectrum (A' ⊗[A] B) := ⟨q', inferInstance⟩
  have hP' : P' ∈ Algebra.smoothLocus A' (A' ⊗[A] B) := h
  rw [Algebra.smoothLocus_eq_compl_support_inter] at hP'
  obtain ⟨hH', hΩ'⟩ := hP'
  have halg : (algebraMap B (A' ⊗[A] B)) = (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A]
    B).toRingHom := rfl
  suffices hP : P'.comap (algebraMap B (A' ⊗[A] B)) ∈ Algebra.smoothLocus A B by
    exact hP
  rw [Algebra.smoothLocus_eq_compl_support_inter]
  refine ⟨?_, ?_⟩
  · let m : Algebra.H1Cotangent A B →ₗ[B] Algebra.H1Cotangent A' (A' ⊗[A] B) :=
      Algebra.H1Cotangent.map A A' B (A' ⊗[A] B)
    let eH : (A' ⊗[A] B) ⊗[B] Algebra.H1Cotangent A B →ₗ[A' ⊗[A] B] Algebra.H1Cotangent A' (A' ⊗[A]
      B) :=
      LinearMap.liftBaseChange (A' ⊗[A] B) m
    let c : A' ⊗[A] Algebra.H1Cotangent A B →ₗ[A] (A' ⊗[A] B) ⊗[B] Algebra.H1Cotangent A B :=
      TensorProduct.lift
        { toFun := fun t =>
            (TensorProduct.mk B (A' ⊗[A] B) (Algebra.H1Cotangent A B)
              (t ⊗ₜ[A] (1 : B))).restrictScalars A
          map_add' := fun t t' => by
            ext x
            exact (congrArg (fun y : A' ⊗[A] B => y ⊗ₜ[B] x)
              (TensorProduct.add_tmul t t' (1 : B))).trans
                (TensorProduct.add_tmul _ _ x)
          map_smul' := fun a t => by
            ext x
            simp only [LinearMap.coe_restrictScalars, TensorProduct.mk_apply, RingHom.id_apply,
              LinearMap.smul_apply]
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
    have hc : ∀ (t : A') (x : Algebra.H1Cotangent A B), c (t ⊗ₜ[A] x) = (t ⊗ₜ[A] (1 : B)) ⊗ₜ[B] x
      := fun t x => rfl
    have hcomp : ∀ w, eH (c w) = Algebra.tensorH1CotangentOfFlat A B A' w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | tmul t x =>
        rw [hc, Algebra.tensorH1CotangentOfFlat_tmul]
        change (t ⊗ₜ[A] (1 : B)) • m x = t • m x
        rw [show (t ⊗ₜ[A] (1 : B)) = algebraMap A' (A' ⊗[A] B) t from rfl, algebraMap_smul]
    have hcsurj : Function.Surjective c := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
      | tmul s x =>
        induction s using TensorProduct.inductionOn with
        | add s₁ s₂ h₁ h₂ =>
          obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
          exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.add_tmul]⟩
        | tmul t b =>
          refine ⟨t ⊗ₜ[A] (b • x), ?_⟩
          rw [hc, ← TensorProduct.smul_tmul]
          congr 1
          rw [Algebra.smul_def]
          change ((1 : A') ⊗ₜ[A] b) * (t ⊗ₜ[A] (1 : B)) = t ⊗ₜ[A] b
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hbij : Function.Bijective eH := by
      constructor
      · intro z₁ z₂ hz
        obtain ⟨w₁, rfl⟩ := hcsurj z₁
        obtain ⟨w₂, rfl⟩ := hcsurj z₂
        rw [hcomp, hcomp] at hz
        rw [(Algebra.tensorH1CotangentOfFlat A B A').injective hz]
      · intro y
        obtain ⟨w, rfl⟩ := (Algebra.tensorH1CotangentOfFlat A B A').surjective y
        exact ⟨c w, hcomp w⟩
    let eH' := LinearEquiv.ofBijective eH hbij
    have hsupp : P' ∉ Module.support (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] Algebra.H1Cotangent A B) := by
      intro hmem
      apply hH'
      exact Module.support_subset_of_injective eH'.toLinearMap eH'.injective hmem
    exact Module.comap_notMem_support_of_notMem_support_baseChange (Algebra.H1Cotangent A B) P'
      hsupp
  · let eΩ : (A' ⊗[A] B) ⊗[B] Ω[B⁄A] ≃ₗ[A' ⊗[A] B] Ω[(A' ⊗[A] B)⁄A'] :=
      KaehlerDifferential.tensorKaehlerEquiv A A' B (A' ⊗[A] B)
    have hfree : P' ∈ Module.freeLocus (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] Ω[B⁄A]) := by
      rw [Module.freeLocus_congr eΩ]
      exact hΩ'
    exact Module.comap_mem_freeLocus_of_mem_freeLocus_baseChange (Ω[B⁄A]) P' hfree

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u

namespace AlgebraicGeometry


namespace SmoothLocusBC

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u
namespace AlgebraicGeometry
namespace SmoothLocusBC

theorem formallySmooth_localRingHom_iff {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (q : Ideal B) [q.IsPrime] :
    (Localization.localRingHom (q.comap φ) q φ rfl).FormallySmooth ↔
      let := φ.toAlgebra; Algebra.FormallySmooth A (Localization.AtPrime q) := by
  let := φ.toAlgebra
  let alg1 : Algebra (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q) :=
    (Localization.localRingHom (q.comap φ) q φ rfl).toAlgebra
  have : IsScalarTower A (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply A B (Localization.AtPrime q),
      Localization.localRingHom_to_map]
    rfl
  change Algebra.FormallySmooth (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q) ↔
    Algebra.FormallySmooth A (Localization.AtPrime q)
  constructor
  · intro h
    have : Algebra.FormallySmooth A (Localization.AtPrime (q.comap φ)) :=
      Algebra.FormallySmooth.of_isLocalization (q.comap φ).primeCompl
    exact Algebra.FormallySmooth.comp A (Localization.AtPrime (q.comap φ)) (Localization.AtPrime q)
  · intro h
    exact Algebra.FormallySmooth.localization_base (q.comap φ).primeCompl

theorem mem_smoothLocus_SpecMap_iff {A B : CommRingCat.{u}} (φ : A ⟶ B)
    [LocallyOfFinitePresentation (Spec.map φ)] (q : PrimeSpectrum B) :
    (q : ↥(Spec B)) ∈ (Spec.map φ).smoothLocus ↔ letI := φ.hom.toAlgebra; Algebra.IsSmoothAt A
      q.asIdeal := by
  have : (RingHom.toMorphismProperty (fun f => RingHom.FormallySmooth f)).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.FormallySmooth.respectsIso
  refine Scheme.Hom.mem_smoothLocus.trans ?_
  refine ((RingHom.toMorphismProperty (fun f => RingHom.FormallySmooth f)).arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso φ q)).trans ?_
  exact formallySmooth_localRingHom_iff φ.hom q.asIdeal

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u

namespace AlgebraicGeometry


namespace SmoothLocusBC

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u
namespace AlgebraicGeometry
namespace SmoothLocusBC

open Algebra TensorProduct.Algebra in
theorem isSmoothAt_congr {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p q : Ideal A}
    [p.IsPrime] [q.IsPrime] (h : p = q) : Algebra.IsSmoothAt R p ↔ Algebra.IsSmoothAt R q := by
  subst h; exact Iff.rfl

theorem isSmoothAt_comap_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (Q : Ideal B) [Q.IsPrime]
    (h : Algebra.IsSmoothAt R Q) : Algebra.IsSmoothAt R (Q.comap e.toRingHom) := by
  have H : (Q.comap e.toRingHom).primeCompl.map e.toRingEquiv.toMonoidHom = Q.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩
  let re : Localization.AtPrime (Q.comap e.toRingHom) ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Q.comap e.toRingHom))
      (Localization.AtPrime Q)
      e.toRingEquiv H
  let ae : Localization.AtPrime (Q.comap e.toRingHom) ≃ₐ[R] Localization.AtPrime Q :=
    AlgEquiv.ofRingEquiv (f := re) fun r => by
      rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime (Q.comap e.toRingHom)),
        IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q)]
      simp only [re]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      exact congrArg (algebraMap B (Localization.AtPrime Q)) (e.commutes r)
  have : Algebra.FormallySmooth R (Localization.AtPrime Q) := h
  exact Algebra.FormallySmooth.of_equiv ae.symm

theorem isSmoothAt_comap_of_isSmoothAt_of_isPushout
    {A B A' C : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing C]
    [Algebra A B] [Algebra A A'] [Algebra A' C] [Algebra B C] [Algebra A C]
    [IsScalarTower A A' C] [IsScalarTower A B C] [Algebra.IsPushout A A' B C]
    [Algebra.FinitePresentation A B] [Module.Flat A A']
    (Q : Ideal C) [Q.IsPrime] (h : Algebra.IsSmoothAt A' Q) :
    Algebra.IsSmoothAt A (Q.comap (algebraMap B C)) := by
  let e : A' ⊗[A] B ≃ₐ[A'] C := Algebra.IsPushout.equiv A A' B C
  have h1 : Algebra.IsSmoothAt A' (Q.comap e.toRingHom) := isSmoothAt_comap_algEquiv e Q h
  have h2 := isSmoothAt_comap_of_isSmoothAt_baseChange (A := A) (B := B) (A' := A')
    (Q.comap e.toRingHom) h1
  have heq : (Q.comap e.toRingHom).comap
      (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom = Q.comap (algebraMap B C)
        := by
    rw [Ideal.comap_comap]
    congr 1
    ext b
    simp [e, Algebra.IsPushout.equiv_tmul]
  exact (isSmoothAt_congr heq).mp h2

theorem smoothLocus_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] : f.smoothLocus = g.smoothLocus
      := by
  subst e; rfl

theorem smoothLocus_comp_of_isOpenImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (k : Y ⟶ Z)
    [LocallyOfFinitePresentation f] [IsOpenImmersion k] :
    (f ≫ k).smoothLocus = f.smoothLocus := by
  ext x
  change ((f ≫ k).stalkMap x).hom.FormallySmooth ↔ (f.stalkMap x).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso (k.stalkMap (f.base x)) (f.stalkMap x)

theorem smoothLocus_le_preimage_of_isPullback_of_isAffine
    {X Y X' Y' : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Y']
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (h : IsPullback g' f' f g) [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f']
      [Flat g] :
    f'.smoothLocus ≤ g' ⁻¹ᵁ f.smoothLocus := by
  intro x' hx'
  have : IsAffine X' := .of_isPullback h
  let algB := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let algA' := (g.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let algC := (f'.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let algBC := (g'.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let algAC : Algebra Γ(Y, ⊤) Γ(X', ⊤) := (f.appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have : IsScalarTower Γ(Y, ⊤) Γ(X, ⊤) Γ(X', ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have hPO : IsPushout f.appTop g.appTop g'.appTop f'.appTop := isPushout_appTop_of_isPullback h
  have eT : ∀ {S T : Scheme.{u}} (k : S ⟶ T), k.appLE ⊤ ⊤ le_top = k.appTop :=
    fun k => (Scheme.Hom.app_eq_appLE k).symm
  have hw : f.appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ ⊤ le_top = g.appLE ⊤ ⊤ le_top ≫ f'.appLE ⊤ ⊤ le_top :=
    by
    simp only [eT]; exact hPO.w
  have : IsScalarTower Γ(Y, ⊤) Γ(Y', ⊤) Γ(X', ⊤) :=
    IsScalarTower.of_algebraMap_eq' (by
      change (f.appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ ⊤ le_top).hom = _
      rw [hw]; rfl)
  have : Algebra.IsPushout Γ(Y, ⊤) Γ(Y', ⊤) Γ(X, ⊤) Γ(X', ⊤) := by
    refine Algebra.IsPushout.symm ?_
    refine CommRingCat.isPushout_iff_isPushout.mp ?_
    change IsPushout (f.appLE ⊤ ⊤ le_top) (g.appLE ⊤ ⊤ le_top) (g'.appLE ⊤ ⊤ le_top) (f'.appLE ⊤ ⊤
      le_top)
    simpa only [eT] using hPO
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) :=
    f.finitePresentation_appLE (isAffineOpen_top Y) (isAffineOpen_top X) le_top
  have : Module.Flat Γ(Y, ⊤) Γ(Y', ⊤) := g.flat_appLE (isAffineOpen_top Y) (isAffineOpen_top Y')
    le_top
  have hs := (formallySmooth_stalkMap_iff (f := f') ⊤ (isAffineOpen_top Y') ⊤ (isAffineOpen_top X')
    le_top
    (Set.mem_univ x')).mp hx'
  have key := isSmoothAt_comap_of_isSmoothAt_of_isPushout (A := Γ(Y, ⊤)) (B := Γ(X, ⊤)) (A' :=
    Γ(Y', ⊤))
    (C := Γ(X', ⊤)) (((isAffineOpen_top X').primeIdealOf ⟨x', Set.mem_univ x'⟩).asIdeal) hs
  apply (formallySmooth_stalkMap_iff (f := f) ⊤ (isAffineOpen_top Y) ⊤ (isAffineOpen_top X) le_top
    (Set.mem_univ _)).mpr
  have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := g') ⊤ (isAffineOpen_top X) ⊤
    (isAffineOpen_top X')
    le_top (Set.mem_univ x')
  exact (isSmoothAt_congr (congrArg PrimeSpectrum.asIdeal hcomap)).mp key

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Schemes
open AlgebraicCurves.Geometry.Schemes.Proofs
open AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u
open AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_Hom_smoothLocus_le_preimage_of_isPullback.AlgebraicGeometry
open AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_Hom_smoothLocus_le_preimage_of_isPullback.AlgebraicGeometry.SmoothLocusBC
theorem AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (h : IsPullback g' f' f g) [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f']
      [Flat g] :
    f'.smoothLocus ≤ g' ⁻¹ᵁ f.smoothLocus := by
  intro x' hx'
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base (g'.base x'))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show g'.base x' ∈ f ⁻¹ᵁ U from hyU)
      (U.2.preimage f.continuous)
  have hy' : g.base (f'.base x') ∈ U := by
    have := (congrArg (fun zq => zq.base x') h.w)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rwa [← this]
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hU'U⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (show f'.base x' ∈ g ⁻¹ᵁ U from hy')
      (U.2.preimage g.continuous)
  have hU'U_le : U' ≤ g ⁻¹ᵁ U := hU'U
  have hVU_le : V ≤ f ⁻¹ᵁ U := hVU
  have hsq := Scheme.Hom.isPullback_resLE h hU'U_le hVU_le (UY := g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U') rfl
  have : IsAffine U := hU
  have : IsAffine V := hV
  have : IsAffine U' := hU'
  have hxW : x' ∈ g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U' := ⟨hxV, hxU'⟩
  have key := smoothLocus_le_preimage_of_isPullback_of_isAffine hsq
  have h1 : (⟨x', hxW⟩ : ↥(g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U')) ∈
      (f'.resLE U' (g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U') inf_le_right).smoothLocus := by
    rw [← smoothLocus_comp_of_isOpenImmersion _ (Scheme.Opens.ι _),
      smoothLocus_congr (Scheme.Hom.resLE_comp_ι ..), ← Scheme.Hom.preimage_smoothLocus_eq]
    exact hx'
  have h2 := key h1
  rw [← smoothLocus_comp_of_isOpenImmersion _ (Scheme.Opens.ι _),
    smoothLocus_congr (Scheme.Hom.resLE_comp_ι ..), ← Scheme.Hom.preimage_smoothLocus_eq,
    ← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_preimage] at h2
  exact h2

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u
namespace AlgebraicGeometry
namespace SmoothLocusBC

end SmoothLocusBC
end AlgebraicGeometry
end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicCurves
namespace Geometry
namespace Schemes
namespace Proofs
namespace Scheme_Hom_smoothLocus_le_preimage_of_isPullback
universe u

end Scheme_Hom_smoothLocus_le_preimage_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
end
end ProofImplementation

end Src_DotTwoNeronPort305
