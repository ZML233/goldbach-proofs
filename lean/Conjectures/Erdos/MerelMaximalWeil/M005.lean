import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.ColimitsOver
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

section Src_DotTwoNeronPort105

section

namespace AbelianVarieties
namespace NOSProofs
namespace ValuationInertia
open scoped Pointwise

end ValuationInertia
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ValuationInertia
open scoped Pointwise
theorem Ideal.mem_inertia_iff_smul_valuationSubring_eq_and_forall_smul_sub_mem_nonunits
    {B : Type*} [CommRing B] {F : Type*} [Field F] {G : Type*} [Group G]
    [MulSemiringAction G B] [MulSemiringAction G F]
    (ρ : B →+* F) (hρ : ∀ (g : G) (b : B), g • ρ b = ρ (g • b))
    (𝔶 : Ideal B) (P : ValuationSubring F)
    (hP : ∀ b : B, ρ b ∈ P) (hPy : ∀ b : B, ρ b ∈ P.nonunits ↔ b ∈ 𝔶)
    (huniq : ∀ P' : ValuationSubring F,
      (∀ b : B, ρ b ∈ P') → (∀ b : B, ρ b ∈ P'.nonunits ↔ b ∈ 𝔶) → P' = P)
    (hres : ∀ e : ↥P, ∃ b : B, (e : F) - ρ b ∈ P.nonunits)
    (g : G) :
    g ∈ 𝔶.inertia G ↔ (g • P = P ∧ ∀ e : ↥P, g • (e : F) - e ∈ P.nonunits) := by
  have hnu : ∀ (h : G) (x : F), x ∈ (h • P).nonunits ↔ h⁻¹ • x ∈ P.nonunits := by
    intro h x
    simp only [ValuationSubring.mem_nonunits_iff_or,
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      smul_inv'', smul_eq_zero_iff_eq]
  have hmem : ∀ {h : G}, h ∈ 𝔶.inertia G → ∀ b : B, h • b ∈ 𝔶 ↔ b ∈ 𝔶 := by
    intro h hh b
    have hb := hh b
    constructor
    · intro h1
      simpa only [sub_sub_self] using 𝔶.sub_mem h1 hb
    · intro h1
      simpa only [sub_add_cancel] using 𝔶.add_mem hb h1
  constructor
  · intro hg
    have hstab : g • P = P := by
      apply huniq
      · intro b
        rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hρ]
        exact hP _
      · intro b
        rw [hnu, hρ, hPy]
        exact hmem (inv_mem hg) b
    refine ⟨hstab, fun e => ?_⟩
    obtain ⟨b, hb⟩ := hres e
    have h1 : g • ((e : F) - ρ b) ∈ P.nonunits := by
      have : g • ((e : F) - ρ b) ∈ (g • P).nonunits := by
        rw [hnu, inv_smul_smul]; exact hb
      rwa [hstab] at this
    have h2 : g • ρ b - ρ b ∈ P.nonunits := by
      rw [hρ, ← map_sub]; exact (hPy _).mpr (hg b)
    have h3 : ρ b - (e : F) ∈ P.nonunits := by
      have := P.nonunits.neg_mem hb
      rwa [neg_sub] at this
    have : g • (e : F) - e = g • ((e : F) - ρ b) + (g • ρ b - ρ b) + (ρ b - e) := by
      rw [smul_sub]; ring
    rw [this]
    exact P.nonunits.add_mem (P.nonunits.add_mem h1 h2) h3
  · rintro ⟨-, hres'⟩ b
    have h := hres' ⟨ρ b, hP b⟩
    change g • ρ b - ρ b ∈ P.nonunits at h
    rw [hρ, ← map_sub] at h
    exact (hPy _).mp h
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace UnramifiedCriterion
open IsLocalRing

universe u v

namespace ResidueFields

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

noncomputable def quotEquiv (p : Ideal R) [p.IsMaximal] : (R ⧸ p) ≃+* p.ResidueField :=
  RingEquiv.ofBijective (algebraMap (R ⧸ p) p.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField p)

theorem quotEquiv_mk (p : Ideal R) [p.IsMaximal] (r : R) :
    quotEquiv p (Ideal.Quotient.mk p r) = algebraMap R p.ResidueField r := by
  change algebraMap (R ⧸ p) p.ResidueField (algebraMap R (R ⧸ p) r) = _
  rw [← IsScalarTower.algebraMap_apply]

theorem main [IsDedekindDomain S] [Algebra.EssFiniteType R S]
    (p : Ideal R) [p.IsMaximal] (P : Ideal S) [P.IsPrime] [P.LiesOver p] (hP : P ≠ ⊥)
    (he : p.ramificationIdx' P = 1)
    [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] : Algebra.IsUnramifiedAt R P := by
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver p P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  rw [Algebra.isUnramifiedAt_iff_map_eq R p P]
  refine ⟨?_, (Ideal.IsDedekindDomain.ramificationIdx'_eq_one_iff hP ?_).mp he⟩
  · refine Algebra.IsSeparable.of_equiv_equiv (A₁ := R ⧸ p) (B₁ := S ⧸ P) (A₂ := p.ResidueField)
      (B₂ := P.ResidueField) (quotEquiv p) (quotEquiv P) ?_
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp only [RingHom.comp_apply]
    change algebraMap p.ResidueField P.ResidueField (quotEquiv p (Ideal.Quotient.mk p r)) =
      quotEquiv P (algebraMap (R ⧸ p) (S ⧸ P) (Ideal.Quotient.mk p r))
    rw [quotEquiv_mk]
    have h1 : algebraMap (R ⧸ p) (S ⧸ P) (Ideal.Quotient.mk p r) =
        Ideal.Quotient.mk P (algebraMap R S r) := rfl
    rw [h1, quotEquiv_mk, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S]
  · rw [Ideal.map_le_iff_le_comap]
    exact le_of_eq (Ideal.LiesOver.over (p := p) (P := P))

end ResidueFields

end UnramifiedCriterion
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.UnramifiedCriterion
open IsLocalRing
universe u v
theorem Algebra.isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain S] [Algebra.EssFiniteType R S]
    (p : Ideal R) [p.IsMaximal] (P : Ideal S) [P.IsPrime] [P.LiesOver p] (hP : P ≠ ⊥)
    (he : p.ramificationIdx' P = 1) [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Algebra.IsUnramifiedAt R P :=
  ResidueFields.main p P hP he
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace InertiaTriviality
open scoped Pointwise

namespace P2mInertiaTrivial

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  {p : Ideal A} (P : Ideal B)

theorem ramificationIdxIn_mul_inertiaDegIn_eq_card_stabilizer [p.IsMaximal]
    [P.IsMaximal] [P.LiesOver p] :
    p.ramificationIdxIn B * p.inertiaDegIn B = Nat.card (MulAction.stabilizer G P) := by
  have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  have h2 : (p.primesOver B).ncard * Nat.card (MulAction.stabilizer G P) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
    simpa only [Nat.card_prod, Nat.card_coe_set_eq]
      using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)
  have hr : (p.primesOver B).ncard ≠ 0 := IsDedekindDomain.primesOver_ncard_ne_zero p B
  exact mul_left_cancel₀ hr (h1.trans h2.symm)

omit [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B] in
theorem card_stabilizer_eq_card_inertia_mul_card_aut [p.IsMaximal] [P.IsMaximal] [P.LiesOver p] :
    Nat.card (MulAction.stabilizer G P) =
      Nat.card (P.inertia G) * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
  have hq : Nat.card (MulAction.stabilizer G P ⧸ (P.inertia G).subgroupOf (MulAction.stabilizer G
      P))
      = Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) :=
    Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv G p P).toEquiv
  rw [← hq, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (Ideal.inertia_le_stabilizer (M := G) P)).toEquiv, mul_comm]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup _

theorem inertia_eq_bot_iff (hpb : p ≠ ⊥) [p.IsMaximal] [P.IsMaximal] [P.LiesOver p] :
    P.inertia G = ⊥ ↔ p.ramificationIdxIn B = 1 ∧ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  have hef := ramificationIdxIn_mul_inertiaDegIn_eq_card_stabilizer G P (p := p)
  have hDI := card_stabilizer_eq_card_inertia_mul_card_aut G P (p := p)
  have hf : p.inertiaDegIn B = Module.finrank (A ⧸ p) (B ⧸ P) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p P G, Ideal.inertiaDeg_eq_of_isMaximal p P]
  have he0 : p.ramificationIdxIn B ≠ 0 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
      ← Ideal.ramificationIdx'_eq_ramificationIdx p P hpb]
    exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P hpb
  have hfpos : 0 < Module.finrank (A ⧸ p) (B ⧸ P) := Module.finrank_pos
  have haut_le : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) ≤ Module.finrank (A ⧸ p) (B ⧸ P) := by
    have h := AlgEquiv.card_le (F := A ⧸ p) (K := B ⧸ P)
    rwa [← Nat.card_eq_fintype_card] at h
  have hnormal : Normal (A ⧸ p) (B ⧸ P) := Ideal.Quotient.normal (A := A) G p P
  constructor
  · intro hI
    have hI1 : Nat.card (P.inertia G) = 1 := by rw [hI, Subgroup.card_bot]
    rw [hI1, one_mul] at hDI
    have hle : p.ramificationIdxIn B * Module.finrank (A ⧸ p) (B ⧸ P) ≤
        1 * Module.finrank (A ⧸ p) (B ⧸ P) := by
      rw [one_mul, ← hf, hef, hDI, hf]; exact haut_le
    have he1 : p.ramificationIdxIn B ≤ 1 := Nat.le_of_mul_le_mul_right hle hfpos
    have he : p.ramificationIdxIn B = 1 := by omega
    refine ⟨he, ?_⟩
    have hcard : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) = Module.finrank (A ⧸ p) (B ⧸ P) := by
      rw [← hDI, ← hef, he, one_mul, hf]
    have : IsGalois (A ⧸ p) (B ⧸ P) := IsGalois.of_card_aut_eq_finrank _ _ hcard
    infer_instance
  · rintro ⟨he, hsep⟩
    have : IsGalois (A ⧸ p) (B ⧸ P) := ⟨⟩
    have hcard : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) = Module.finrank (A ⧸ p) (B ⧸ P) :=
      IsGalois.card_aut_eq_finrank _ _
    have h : Nat.card (P.inertia G) * Module.finrank (A ⧸ p) (B ⧸ P) =
        1 * Module.finrank (A ⧸ p) (B ⧸ P) := by
      rw [← hcard, ← hDI, ← hef, he, hf, hcard]
    have h1 : Nat.card (P.inertia G) = 1 := Nat.eq_of_mul_eq_mul_right hfpos h
    exact Subgroup.eq_bot_of_card_eq (P.inertia G) h1

end P2mInertiaTrivial

end InertiaTriviality
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.InertiaTriviality
open scoped Pointwise
theorem Ideal.inertia_eq_bot_iff_ramificationIdxIn_eq_one_and_isSeparable
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    {p : Ideal A} (hpb : p ≠ ⊥) [p.IsMaximal] (P : Ideal B) [P.IsMaximal] [P.LiesOver p] :
    P.inertia G = ⊥ ↔ p.ramificationIdxIn B = 1 ∧ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) :=
  P2mInertiaTrivial.inertia_eq_bot_iff G P hpb
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace UnramifiedSplitting
universe u

namespace P2mEtaleSplitting

open IntermediateField

section PiFactor

variable (K : Type*) [Field K] {I : Type u} [Finite I] (Ai : I → Type u) [∀ i, Field (Ai i)]
  [∀ i, Algebra K (Ai i)] {Ω : Type*} [Field Ω] [Algebra K Ω]

noncomputable def factorHom [DecidableEq I] (φ : (Π i, Ai i) →ₐ[K] Ω) (i : I)
    (hi : φ (Pi.single i 1) = 1) : Ai i →ₐ[K] Ω where
  toFun a := φ (Pi.single i a)
  map_one' := hi
  map_mul' a b := by rw [← map_mul, ← Pi.single_mul]
  map_zero' := by rw [Pi.single_zero, map_zero]
  map_add' a b := by rw [← map_add, ← Pi.single_add]
  commutes' k := by
    rw [Algebra.algebraMap_eq_smul_one, show (Pi.single i (k • (1 : Ai i)) : Π j, Ai j) =
        k • Pi.single i (1 : Ai i) from Pi.single_smul i k (1 : Ai i), map_smul, hi,
      Algebra.algebraMap_eq_smul_one]

omit [Finite I] in
theorem factorHom_apply [DecidableEq I] (φ : (Π i, Ai i) →ₐ[K] Ω) (i : I)
    (hi : φ (Pi.single i 1) = 1) (a : Ai i) : factorHom K Ai φ i hi a = φ (Pi.single i a) := rfl

theorem exists_eq_comp_evalAlgHom (φ : (Π i, Ai i) →ₐ[K] Ω) :
    ∃ (i : I) (ψ : Ai i →ₐ[K] Ω), ∀ x, φ x = ψ (x i) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype I
  have hsum : ∑ i, φ (Pi.single i (1 : Ai i)) = 1 := by
    rw [← map_sum, Finset.univ_sum_single (fun _ => (1 : _))]
    exact map_one φ
  have hex : ∃ i, φ (Pi.single i (1 : Ai i)) ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero (fun i _ => h i)] at hsum
    exact zero_ne_one hsum
  obtain ⟨i, hi0⟩ := hex
  have hidem : φ (Pi.single i (1 : Ai i)) * φ (Pi.single i (1 : Ai i)) =
      φ (Pi.single i (1 : Ai i)) := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have hi : φ (Pi.single i (1 : Ai i)) = 1 := by
    have h := hidem
    rwa [mul_left_eq_self₀, or_iff_left hi0] at h
  refine ⟨i, factorHom K Ai φ i hi, fun x => ?_⟩
  rw [factorHom_apply]
  have hx : x = Pi.single i (x i) + x * (1 - Pi.single i 1) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        Pi.single_eq_same, sub_self, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        Pi.single_eq_of_ne hj, sub_zero, mul_one, zero_add]
  conv_lhs => rw [hx]
  rw [map_add, map_mul, map_sub, map_one, hi, sub_self, mul_zero, add_zero]

end PiFactor

theorem exists_isGalois_forall_algHom_apply_mem
    (K : Type u) [Field K] (E : Type u) [CommRing E] [Algebra K E]
    [Module.Finite K E] [Algebra.FormallyUnramified K E]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Normal K Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ (φ : E →ₐ[K] Ω) (e : E), φ e ∈ L := by
  classical
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_formallyUnramified_of_field K E
  obtain ⟨I, hI, Ai, hF, hA, iso, hsep⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K E).mp inferInstance
  have hfin : ∀ i, FiniteDimensional K (Ai i) := fun i =>
    Module.Finite.of_surjective ((LinearMap.proj i).comp iso.toLinearMap)
      ((Function.surjective_eval i).comp iso.surjective)
  let N : I → IntermediateField K Ω := fun i => normalClosure K (Ai i) Ω
  refine ⟨⨆ i, N i, ?_, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_iSup_of_finite
  · have : Normal K (⨆ i, N i : IntermediateField K Ω) :=
      IntermediateField.normal_iSup (F := K) (K := Ω) N
    have : ∀ i, Algebra.IsSeparable K (N i) := by
      intro i
      rw [← le_separableClosure_iff]
      refine (normalClosure_le_iff).mpr fun ψ => ?_
      rintro _ ⟨a, rfl⟩
      rw [mem_separableClosure_iff]
      change IsSeparable K (ψ a)
      rw [IsSeparable, minpoly.algHom_eq ψ ψ.injective]
      exact Algebra.IsSeparable.isSeparable K a
    have : Algebra.IsSeparable K (⨆ i, N i : IntermediateField K Ω) :=
      IntermediateField.isSeparable_iSup K Ω
    exact ⟨⟩
  · intro φ e
    obtain ⟨i, ψ, hψ⟩ := exists_eq_comp_evalAlgHom K Ai (φ.comp iso.symm.toAlgHom)
    have hφ : φ e = ψ (iso e i) := by
      have h := hψ (iso e)
      simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.symm_apply_apply] using h
    rw [hφ]
    have hle : N i ≤ ⨆ j, N j := le_iSup N i
    apply hle
    exact AlgHom.fieldRange_le_normalClosure ψ ⟨iso e i, rfl⟩

end P2mEtaleSplitting

end UnramifiedSplitting
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.UnramifiedSplitting
universe u
theorem Algebra.FormallyUnramified.exists_isGalois_forall_algHom_apply_mem
    (K : Type u) [Field K] (E : Type u) [CommRing E] [Algebra K E]
    [Module.Finite K E] [Algebra.FormallyUnramified K E]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Normal K Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ (φ : E →ₐ[K] Ω) (e : E), φ e ∈ L :=
  P2mEtaleSplitting.exists_isGalois_forall_algHom_apply_mem K E Ω
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace DVRBirationalFlatness
open IsLocalRing

end DVRBirationalFlatness
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.DVRBirationalFlatness
open IsLocalRing
theorem IsDiscreteValuationRing.bijective_algebraMap_of_flat_of_isLocalHom_of_isFractionRing
    {O' O F : Type*} [CommRing O'] [IsNoetherianRing O'] [IsLocalRing O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O' O] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F]
    [IsFractionRing O F] [IsFractionRing O' F]
    [IsLocalHom (algebraMap O' O)] [Module.Flat O' O]
    (hinj : Function.Injective (algebraMap O' O))
    (π : O') (hπ0 : π ≠ 0) (hπ : (Ideal.span {π}).IsPrime) :
    Function.Bijective (algebraMap O' O) := by
  classical
  have : IsDomain O' := Function.Injective.isDomain (algebraMap O' O) hinj
  have : (Ideal.span {π} : Ideal O').IsPrime := hπ
  have hπu : ¬ IsUnit π := by
    intro hu
    apply hπ.ne_top
    rw [Ideal.eq_top_iff_one]
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have : v * π ∈ Ideal.span {π} := Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rwa [hv] at this
  have hπm : π ∈ maximalIdeal O' := (mem_maximalIdeal π).mpr (mem_nonunits_iff.mpr hπu)
  have hnf : ¬ IsField O' := fun hF => by
    have h := isField_iff_maximalIdeal_eq.mp hF
    rw [h, Ideal.mem_bot] at hπm
    exact hπ0 hπm
  have hunder : (maximalIdeal O).under O' = maximalIdeal O' := by
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff,
        mem_nonunits_iff,
      isUnit_map_iff]
  have : (maximalIdeal O).LiesOver (maximalIdeal O') := ⟨hunder.symm⟩
  have hle : Ideal.span {π} ≤ maximalIdeal O' := (Ideal.span_singleton_le_iff_mem _).mpr hπm
  obtain ⟨P, hPle, hPprime, hPover⟩ := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal O) hle
  have hPne : P ≠ ⊥ := by
    intro hP
    have h1 : (P.under O') = Ideal.span {π} := hPover.over.symm
    rw [hP, Ideal.under_def, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
        hinj] at h1
    exact hπ0 (Ideal.span_singleton_eq_bot.mp h1.symm)
  have hPmax : P = maximalIdeal O := by
    have : P.IsPrime := hPprime
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal hPprime hPne)
  have hmax : maximalIdeal O' = Ideal.span {π} := by
    rw [← hunder, ← hPmax]; exact hPover.over.symm
  have hprinc : (maximalIdeal O').IsPrincipal := ⟨⟨π, by rw [hmax]⟩⟩
  have : ValuationRing O' := ((IsDiscreteValuationRing.TFAE O' hnf).out 5 2).mp hprinc
  refine ⟨hinj, fun x => ?_⟩
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  have hinjO : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  rcases ValuationRing.isInteger_or_isInteger O' (algebraMap O F x) with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨a, hinjO ?_⟩
    rw [← IsScalarTower.algebraMap_apply]; exact ha
  · have hx' : algebraMap O F x ≠ 0 := fun h => hx (hinjO (by rw [h, map_zero]))
    have hmul : algebraMap O' O a * x = 1 := by
      apply hinjO
      rw [map_mul, map_one, ← IsScalarTower.algebraMap_apply, ha, inv_mul_cancel₀ hx']
    have hau : IsUnit a := (isUnit_map_iff (algebraMap O' O) a).mp (IsUnit.of_mul_eq_one _ hmul)
    obtain ⟨u, rfl⟩ := hau
    refine ⟨(u⁻¹ : O'ˣ), ?_⟩
    have : algebraMap O' O (u : O') * algebraMap O' O (↑u⁻¹ : O') = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc algebraMap O' O (↑u⁻¹ : O') = algebraMap O' O (↑u⁻¹ : O') * (algebraMap O' O (u : O') * x)
        := by rw [hmul, mul_one]
      _ = (algebraMap O' O (u : O') * algebraMap O' O (↑u⁻¹ : O')) * x := by ring
      _ = x := by rw [this, one_mul]
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace UnramifiedDVRExtension
universe u v

open Polynomial

namespace UnramifiedExtensionOfDVR

theorem key
    (R : Type u) [CommRing R] [IsLocalRing R] (F : R[X]) :
    ∀ p : R[X], AdjoinRoot.quotEquivQuotMap F (IsLocalRing.maximalIdeal R)
        (Ideal.Quotient.mk _ (AdjoinRoot.mk F p)) = AdjoinRoot.mk (F.map (IsLocalRing.residue R))
            (p.map (IsLocalRing.residue R)) :=
  fun p => AdjoinRoot.quotEquivQuotMap_apply_mk F p (IsLocalRing.maximalIdeal R)

end UnramifiedExtensionOfDVR

end UnramifiedDVRExtension
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.UnramifiedDVRExtension
universe u v
open Polynomial
theorem
    IsDiscreteValuationRing.exists_finite_etale_dvr_map_maximalIdeal_eq_residueField_algEquiv
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (k' : Type v) [Field k'] [Algebra (IsLocalRing.ResidueField R) k'] [FiniteDimensional
        (IsLocalRing.ResidueField R) k']
    [Algebra.IsSeparable (IsLocalRing.ResidueField R) k'] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
        Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R')),
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' ∧
      Nonempty (k' ≃ₐ[IsLocalRing.ResidueField R] IsLocalRing.ResidueField R') := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable (IsLocalRing.ResidueField R) k'
  have hint : IsIntegral (IsLocalRing.ResidueField R) pb.gen := IsIntegral.of_finite _ _
  set g : (IsLocalRing.ResidueField R)[X] := minpoly (IsLocalRing.ResidueField R) pb.gen with hg
  have hgm : g.Monic := minpoly.monic hint
  have hgi : Irreducible g := minpoly.irreducible hint
  have hgs : g.Separable := Algebra.IsSeparable.isSeparable (IsLocalRing.ResidueField R) pb.gen
  have hgdeg : 0 < g.degree := minpoly.degree_pos hint
  obtain ⟨F, hFg, hFdeg, hFm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts g).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective g)) hgm
  have hFdeg0 : F.degree ≠ 0 := by rw [hFdeg]; exact ne_of_gt hgdeg
  have : Nontrivial (AdjoinRoot F) := AdjoinRoot.nontrivial F hFdeg0
  have : Module.Finite R (AdjoinRoot F) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hFm).basis
  have : Module.Free R (AdjoinRoot F) := Module.Free.of_basis (AdjoinRoot.powerBasis' hFm).basis
  have : Module.FaithfullyFlat R (AdjoinRoot F) := inferInstance
  have hfact : Fact (Irreducible (F.map (IsLocalRing.residue R))) := ⟨by rw [hFg]; exact hgi⟩
  set 𝔪' : Ideal (AdjoinRoot F) := Ideal.map (algebraMap R (AdjoinRoot F))
      (IsLocalRing.maximalIdeal R) with h𝔪'
  have h𝔪'of : 𝔪' = Ideal.map (AdjoinRoot.of F) (IsLocalRing.maximalIdeal R) := by
    rw [h𝔪', AdjoinRoot.algebraMap_eq]
  let θ₀ : (AdjoinRoot F ⧸ 𝔪') ≃+* AdjoinRoot (F.map (IsLocalRing.residue R)) :=
    (Ideal.quotEquivOfEq h𝔪'of).trans (AdjoinRoot.quotEquivQuotMap F (IsLocalRing.maximalIdeal
        R)).toRingEquiv
  have hθ₀ : ∀ p : R[X], θ₀ (Ideal.Quotient.mk 𝔪' (AdjoinRoot.mk F p)) =
      AdjoinRoot.mk (F.map (IsLocalRing.residue R)) (p.map (IsLocalRing.residue R)) := by
    intro p
    change AdjoinRoot.quotEquivQuotMap F (IsLocalRing.maximalIdeal R)
      (Ideal.quotEquivOfEq h𝔪'of (Ideal.Quotient.mk 𝔪' (AdjoinRoot.mk F p))) = _
    rw [Ideal.quotEquivOfEq_mk]
    exact UnramifiedExtensionOfDVR.key R F p
  have hfield : IsField (AdjoinRoot F ⧸ 𝔪') :=
    MulEquiv.isField (Field.toIsField (AdjoinRoot (F.map (IsLocalRing.residue R)))) θ₀.toMulEquiv
  have hmax : 𝔪'.IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
  have : Algebra.IsIntegral R (AdjoinRoot F) := Algebra.IsIntegral.of_finite R _
  have hloc : IsLocalRing (AdjoinRoot F) := by
    refine IsLocalRing.of_unique_max_ideal ⟨𝔪', hmax, fun M hM => ?_⟩
    have : M.IsMaximal := hM
    have hc : (M.comap (algebraMap R (AdjoinRoot F))) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) M)
    have hle : 𝔪' ≤ M := by
      rw [h𝔪', ← hc]; exact Ideal.map_comap_le
    exact (hmax.eq_of_le hM.ne_top hle).symm
  have hmR' : IsLocalRing.maximalIdeal (AdjoinRoot F) = 𝔪' := (IsLocalRing.eq_maximalIdeal
      hmax).symm
  have hlh : IsLocalHom (algebraMap R (AdjoinRoot F)) :=
    ((IsLocalRing.local_hom_tfae (algebraMap R (AdjoinRoot F))).out 1 3).mpr (by
      rw [← h𝔪', hmR'])
  have hunit : ∀ p : R[X], AdjoinRoot.mk (F.map (IsLocalRing.residue R)) (p.map
      (IsLocalRing.residue R)) ≠ 0 →
      IsUnit (AdjoinRoot.mk F p) := by
    intro p hp
    by_contra hnu
    have hmem : AdjoinRoot.mk F p ∈ IsLocalRing.maximalIdeal (AdjoinRoot F) :=
      (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hnu)
    rw [hmR'] at hmem
    have h0 : Ideal.Quotient.mk 𝔪' (AdjoinRoot.mk F p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
    apply hp
    rw [← hθ₀ p, h0, map_zero]
  have hderiv : IsUnit (AdjoinRoot.mk F (derivative F)) := by
    apply hunit
    rw [← Polynomial.derivative_map]
    have hfs : (F.map (IsLocalRing.residue R)).Separable := by rw [hFg]; exact hgs
    obtain ⟨a, b, hab⟩ := hfs
    intro h0
    have h1 : AdjoinRoot.mk (F.map (IsLocalRing.residue R))
        (a * F.map (IsLocalRing.residue R) + b * derivative (F.map (IsLocalRing.residue R))) = 1
            := by
      rw [hab, map_one]
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hFi : Irreducible F := by
    apply hFm.irreducible_of_irreducible_map (IsLocalRing.residue R) F
    rw [hFg]
    exact hgi
  have hdom : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hFi.prime
  have : IsNoetherianRing (AdjoinRoot F) := Algebra.FiniteType.isNoetherianRing R (AdjoinRoot F)
  obtain ⟨ϖ, hϖ⟩ := (inferInstance : (IsLocalRing.maximalIdeal R).IsPrincipal)
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    apply IsDiscreteValuationRing.not_a_field R
    rw [hϖ]
    exact Submodule.span_zero_singleton R
  have hgen : IsLocalRing.maximalIdeal (AdjoinRoot F) = Ideal.span {algebraMap R (AdjoinRoot F) ϖ}
      := by
    rw [hmR', h𝔪', hϖ]
    change Ideal.map (algebraMap R (AdjoinRoot F)) (Ideal.span {ϖ}) = _
    rw [Ideal.map_span, Set.image_singleton]
  have hnf : ¬ IsField (AdjoinRoot F) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hgen, Ideal.span_singleton_eq_bot,
        AdjoinRoot.algebraMap_eq]
    intro h
    exact hϖ0 (AdjoinRoot.of.injective_of_degree_ne_zero hFdeg0 (by rw [h, map_zero]))
  have hpr : (IsLocalRing.maximalIdeal (AdjoinRoot F)).IsPrincipal := ⟨⟨algebraMap R (AdjoinRoot F)
      ϖ, hgen⟩⟩
  have hdvr : IsDiscreteValuationRing (AdjoinRoot F) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot F) hnf).out 1 5).mpr hpr
  obtain ⟨u, hu⟩ := hderiv.exists_right_inv
  obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective u
  have hdvd : F ∣ derivative F * p₁ - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, hu, map_one, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  let P : StandardEtalePair R :=
    ⟨F, hFm, 1, p₁, -q, 0, by rw [pow_zero, mul_neg, ← hq]; ring⟩
  have hP1 : Submonoid.powers (AdjoinRoot.mk P.f P.g) ≤ IsUnit.submonoid (AdjoinRoot F) := by
    refine Submonoid.powers_le.2 ?_
    change IsUnit (AdjoinRoot.mk F 1)
    rw [map_one]; exact isUnit_one
  let e₁ : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk P.f P.g) := P.equivAwayAdjoinRoot
  let e₂ : AdjoinRoot F ≃ₐ[AdjoinRoot F] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    IsLocalization.atUnits (AdjoinRoot F) (Submonoid.powers (AdjoinRoot.mk P.f P.g)) hP1
  let e : P.Ring ≃ₐ[R] AdjoinRoot F := e₁.trans (e₂.restrictScalars R).symm
  have : Algebra.IsStandardEtale R (AdjoinRoot F) := Algebra.IsStandardEtale.of_equiv e
  have het : Algebra.Etale R (AdjoinRoot F) := inferInstance
  have hθ : ∀ x : IsLocalRing.ResidueField R,
      ((Ideal.quotEquivOfEq hmR').trans θ₀) (algebraMap (IsLocalRing.ResidueField R)
          (IsLocalRing.ResidueField (AdjoinRoot F)) x) =
        algebraMap (IsLocalRing.ResidueField R) (AdjoinRoot (F.map (IsLocalRing.residue R))) x := by
    intro x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    rw [IsLocalRing.ResidueField.algebraMap_residue, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.algebraMap_eq]
    change θ₀ (Ideal.quotEquivOfEq hmR' (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (AdjoinRoot
        F)) (AdjoinRoot.mk F (C r)))) =
      AdjoinRoot.mk (F.map (IsLocalRing.residue R)) (C (IsLocalRing.residue R r))
    rw [Ideal.quotEquivOfEq_mk, hθ₀, Polynomial.map_C]
  let θ : IsLocalRing.ResidueField (AdjoinRoot F) ≃ₐ[IsLocalRing.ResidueField R] AdjoinRoot (F.map
      (IsLocalRing.residue R)) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hmR').trans θ₀) hθ
  have h₁ : aeval (AdjoinRoot.root (F.map (IsLocalRing.residue R))) (minpoly
      (IsLocalRing.ResidueField R) pb.gen) = 0 := by
    rw [← hg, ← hFg, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h₂ : aeval pb.gen (F.map (IsLocalRing.residue R)) = 0 := by
    rw [hFg]; exact minpoly.aeval _ _
  let e₃ : AdjoinRoot (F.map (IsLocalRing.residue R)) ≃ₐ[IsLocalRing.ResidueField R] k' :=
      AdjoinRoot.equiv' _ pb h₁ h₂
  exact ⟨AdjoinRoot F, inferInstance, hdom, hdvr, inferInstance, inferInstance, het, inferInstance,
      hlh,
    by rw [← h𝔪', hmR'], ⟨(θ.trans e₃).symm⟩⟩
end
end

end Src_DotTwoNeronPort105

section Src_DotTwoNeronPort127

universe w t u

noncomputable section

open CategoryTheory Limits Opposite TensorProduct

section

namespace CategoryTheory

variable {C : Type*} [Category C] (P Q : MorphismProperty C) [Q.IsMultiplicative]
  [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange]

def MorphismProperty.Over.pullbackId [HasPullbacks C] (X : C) :
    MorphismProperty.Over.pullback P Q (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun A ↦ MorphismProperty.Over.isoMk
      (Comma.leftIso (CategoryTheory.Over.pullbackId.app <| A.toComma))
      (CategoryTheory.Over.w
        (CategoryTheory.Over.pullbackId.hom.app A.toComma)))
    (by
      intro A B f
      ext
      exact congrArg CommaMorphism.left
        (CategoryTheory.Over.pullbackId.hom.naturality f.hom))

def MorphismProperty.Over.pullbackIso [HasPullbacks C] {X Y : C} (e : X ≅ Y) :
    P.Over Q X ≌ P.Over Q Y :=
  Equivalence.mk
    (MorphismProperty.Over.pullback P Q e.inv)
    (MorphismProperty.Over.pullback P Q e.hom)
    ((MorphismProperty.Over.pullbackId P Q _).symm ≪≫
      MorphismProperty.Over.pullbackCongr e.hom_inv_id.symm ≪≫
      MorphismProperty.Over.pullbackComp e.hom e.inv)
    ((MorphismProperty.Over.pullbackComp e.inv e.hom).symm ≪≫
      MorphismProperty.Over.pullbackCongr e.inv_hom_id ≪≫
      (MorphismProperty.Over.pullbackId P Q _))

end CategoryTheory

end

section

variable {C : Type*} [Category C]

instance MorphismProperty.top_isStableUnderBaseChange :
    (⊤ : MorphismProperty C).IsStableUnderBaseChange where
  of_isPullback _ _ := trivial

instance (P : MorphismProperty C) : (⊤ : MorphismProperty C).HasOfPostcompProperty P where
  of_postcomp _ _ _ _ := trivial

end

namespace AlgebraicGeometry

section

variable {P Q : MorphismProperty Scheme.{u}} [Q.IsMultiplicative] [P.IsStableUnderBaseChange]
  [Q.IsStableUnderBaseChange] [P.IsMultiplicative]
variable {S : Scheme.{u}} {J : Type t} [Category J] (D : J ⥤ P.Over ⊤ S)
  {𝒰 : Scheme.OpenCover.{w} S} [Small.{u} 𝒰.I₀] [Category 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
  [𝒰.LocallyDirected]
variable (d : 𝒰.ColimitGluingData D)

variable [∀ (i j : 𝒰.I₀) (hij : i ⟶ j),
  PreservesColimitsOfShape J (MorphismProperty.Over.pullback P ⊤ (𝒰.trans hij))]
variable [IsZariskiLocalAtTarget P]

@[simp]
lemma Scheme.Cover.ColimitGluingData.pullbackGluedIso_hom (i : 𝒰.I₀) :
    (d.pullbackGluedIso i).hom.left ≫ colimit.ι d.relativeGluingData.functor i =
      pullback.fst _ _ := by
  let e :
      ((MorphismProperty.Over.pullback P ⊤ (𝒰.f i)).obj d.glued).left ≅
        (d.cocone i).pt.left :=
    (MorphismProperty.Over.forget P ⊤ _ ⋙ Over.forget _).mapIso
      (d.pullbackGluedIso i)
  change e.hom ≫ colimit.ι d.relativeGluingData.functor i =
    pullback.fst d.glued.hom (𝒰.f i)
  rw [← d.pullbackGluedIso_inv_fst i]
  exact e.hom_inv_id_assoc (pullback.fst d.glued.hom (𝒰.f i))

def Scheme.Cover.ColimitGluingData.mapCoconePullback (i : 𝒰.I₀) :
    (MorphismProperty.Over.pullback P ⊤ (𝒰.f i)).mapCocone
      d.gluedCocone ≅ d.cocone i := by
  refine Cocone.ext (d.pullbackGluedIso i) ?_
  intro j
  ext : 1
  let q : (D.obj j).left ⟶ S := (D.obj j).hom
  let u : (D.obj j).left ⟶ d.glued.left :=
    (d.gluedCocone.ι.app j).left
  let a : pullback q (𝒰.f i) ⟶ pullback d.glued.hom (𝒰.f i) :=
    (((MorphismProperty.Over.pullback P ⊤ (𝒰.f i)).mapCocone
      d.gluedCocone).ι.app j).left
  let b : pullback q (𝒰.f i) ⟶ (d.cocone i).pt.left :=
    ((d.cocone i).ι.app j).left
  change a ≫ (d.pullbackGluedIso i).hom.left = b
  let k := colimit.ι d.relativeGluingData.functor i
  let p : pullback d.glued.hom (𝒰.f i) ⟶ d.glued.left :=
    pullback.fst d.glued.hom (𝒰.f i)
  let qfst : pullback q (𝒰.f i) ⟶ (D.obj j).left :=
    pullback.fst q (𝒰.f i)
  have ha : a ≫ p = qfst ≫ u := by
    change (pullback.lift (pullback.fst q (𝒰.f i) ≫ u)
      (pullback.snd q (𝒰.f i)) _) ≫
        pullback.fst d.glued.hom (𝒰.f i) =
      pullback.fst q (𝒰.f i) ≫ u
    exact pullback.lift_fst _ _ _
  have hk : (d.pullbackGluedIso i).hom.left ≫ k = p :=
    Scheme.Cover.ColimitGluingData.pullbackGluedIso_hom
      (D := D) (𝒰 := 𝒰) d i
  have hglue : qfst ≫ u = b ≫ k :=
    d.fst_gluedCocone_ι j i
  have hab : a ≫ p = b ≫ k := ha.trans hglue
  apply (cancel_mono k).1
  exact (Category.assoc a (d.pullbackGluedIso i).hom.left k).trans
    ((congrArg (fun z ↦ a ≫ z) hk).trans hab)

end

section

variable {X Y S : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine S] {f : X ⟶ S} {g : Y ⟶ S}

lemma Γ_isPushout {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} (h : IsPullback fst snd f g) :
    IsPushout (f.app ⊤) (g.app ⊤) (fst.app ⊤) (snd.app ⊤) := by
  have : IsAffine (pullback f g) := inferInstance
  let iso : P ≅ pullback f g := h.isoPullback
  have : IsAffine P := .of_isIso iso.hom
  let h' : IsPullback (AffineScheme.ofHom fst) (AffineScheme.ofHom snd)
      (AffineScheme.ofHom f) (AffineScheme.ofHom g) := by
    apply IsPullback.of_map (F := AffineScheme.forgetToScheme.{u}) (ObjectProperty.hom_ext _ h.w)
    exact h
  have h'' := AffineScheme.Γ.rightOp.map_isPullback h'
  have h2 := h''.unop
  exact h2.flip

variable (f g)

def ΓpullbackIsoPushout : Γ(pullback f g, ⊤) ≅ pushout f.appTop g.appTop :=
  IsPushout.isoPushout (Γ_isPushout (f := f) (g := g) <| IsPullback.of_hasPullback f g)

@[simp]
lemma inl_ΓpullbackIsoPushout_inv :
    pushout.inl f.appTop g.appTop ≫ (ΓpullbackIsoPushout f g).inv = (pullback.fst f g).appTop := by
  exact (Γ_isPushout (f := f) (g := g) <| IsPullback.of_hasPullback f g).inl_isoPushout_inv

@[simp]
lemma inl_ΓpullbackIsoPushout_inv_assoc {W : CommRingCat.{u}} (h : Γ(pullback f g, ⊤) ⟶ W) :
    pushout.inl f.appTop g.appTop ≫ (ΓpullbackIsoPushout f g).inv ≫ h =
      (pullback.fst f g).appTop ≫ h := by
  simpa only [Category.assoc] using eq_whisker (inl_ΓpullbackIsoPushout_inv f g) h

@[simp]
lemma inr_ΓpullbackIsoPushout_inv :
    pushout.inr f.appTop g.appTop ≫ (ΓpullbackIsoPushout f g).inv = (pullback.snd f g).appTop := by
  exact (Γ_isPushout (f := f) (g := g) <| IsPullback.of_hasPullback f g).inr_isoPushout_inv

@[simp]
lemma inr_ΓpullbackIsoPushout_inv_assoc {W : CommRingCat.{u}} (h : Γ(pullback f g, ⊤) ⟶ W) :
    pushout.inr f.appTop g.appTop ≫ (ΓpullbackIsoPushout f g).inv ≫ h =
      (pullback.snd f g).appTop ≫ h := by
  simpa only [Category.assoc] using eq_whisker (inr_ΓpullbackIsoPushout_inv f g) h

@[simp]
lemma app_fst_ΓpullbackIsoPushout_hom :
     (pullback.fst f g).appTop ≫ (ΓpullbackIsoPushout f g).hom =
        pushout.inl f.appTop g.appTop := by
  exact (Γ_isPushout (f := f) (g := g) <| IsPullback.of_hasPullback f g).inl_isoPushout_hom

@[simp]
lemma app_fst_ΓpullbackIsoPushout_hom_assoc {W : CommRingCat.{u}} (h : pushout f.appTop g.appTop ⟶ W) :
    (pullback.fst f g).appTop ≫ (ΓpullbackIsoPushout f g).hom ≫ h =
      pushout.inl f.appTop g.appTop ≫ h := by
  simpa only [Category.assoc] using eq_whisker (app_fst_ΓpullbackIsoPushout_hom f g) h

@[simp]
lemma app_snd_ΓpullbackIsoPushout_hom :
     (pullback.snd f g).appTop ≫ (ΓpullbackIsoPushout f g).hom =
        pushout.inr f.appTop g.appTop := by
  exact (Γ_isPushout (f := f) (g := g) <| IsPullback.of_hasPullback f g).inr_isoPushout_hom

@[simp]
lemma app_snd_ΓpullbackIsoPushout_hom_assoc {W : CommRingCat.{u}} (h : pushout f.appTop g.appTop ⟶ W) :
    (pullback.snd f g).appTop ≫ (ΓpullbackIsoPushout f g).hom ≫ h =
      pushout.inr f.appTop g.appTop ≫ h := by
  simpa only [Category.assoc] using eq_whisker (app_snd_ΓpullbackIsoPushout_hom f g) h

end

variable (S : Scheme.{u})

section General

variable (A : CommRingCat.{u})

def Over.Spec : Over (op A) ⥤ Over (Spec A) :=
  Over.post Scheme.Spec

def Over.Γ : (Over S)ᵒᵖ ⥤ Under Γ(S, ⊤) :=
  (Under.opEquivOpOver S).inverse ⋙ Under.post Scheme.Γ

end General

def Affine : Type _ := MorphismProperty.Over @IsAffineHom ⊤ S

variable {S} in

abbrev Affine.mk {X : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] : Affine S :=
  MorphismProperty.Over.mk ⊤ f inferInstance

instance : Category (Affine S) := by
  unfold Affine
  exact MorphismProperty.Comma.instCategory
    (Functor.id Scheme) (Functor.fromPUnit S) @IsAffineHom ⊤ ⊤

instance (X : Affine S) : IsAffineHom X.hom := X.prop

namespace Affine

local instance affineHomOverCategory (S : Scheme.{u}) :
    Category (MorphismProperty.Over
      (@IsAffineHom : MorphismProperty Scheme.{u})
      (⊤ : MorphismProperty Scheme.{u}) S) :=
  instCategoryAffine S

local instance affineHomHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong
      (@IsAffineHom : MorphismProperty Scheme.{u}) f :=
  ⟨fun _ _ ↦ inferInstance⟩

local instance affineHomIsStableUnderBaseChangeAlong
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong
      (@IsAffineHom : MorphismProperty Scheme.{u}) f :=
  ⟨fun h hf ↦ isAffineHom_isStableUnderBaseChange.of_isPullback h hf⟩

local instance affineHomIsStableUnderComposition :
    MorphismProperty.IsStableUnderComposition
      (@IsAffineHom : MorphismProperty Scheme.{u}) :=
  ⟨fun _ _ hf hg ↦ by
    let _ := hf
    let _ := hg
    infer_instance⟩

local instance affineHomHasAffineProperty :
    HasAffineProperty
      (@IsAffineHom : MorphismProperty Scheme.{u})
      (fun X _ _ _ ↦ IsAffine X) :=
  AlgebraicGeometry.instHasAffinePropertyIsAffineHomIsAffine

local instance affineHomIsZariskiLocalAtTarget :
    IsZariskiLocalAtTarget
      (@IsAffineHom : MorphismProperty Scheme.{u}) :=
  (HasAffineProperty.iff.mp affineHomHasAffineProperty).1

section

variable {S} {T : Scheme.{u}}

abbrev pullback (f : T ⟶ S) : Affine S ⥤ Affine T := by
  unfold AlgebraicGeometry.Affine
  exact MorphismProperty.Over.pullback
    (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
    (Q := (⊤ : MorphismProperty Scheme.{u})) (f := f)

variable (f : T ⟶ S)

abbrev map [IsAffineHom f] : Affine T ⥤ Affine S := by
  unfold AlgebraicGeometry.Affine
  exact MorphismProperty.Over.map
    (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
    (f := f) (⊤ : MorphismProperty Scheme.{u})
    (show IsAffineHom f from inferInstance)

abbrev mapPullbackAdjunction [IsAffineHom f] :
    map (f := f) ⊣ Affine.pullback f := by
  unfold AlgebraicGeometry.Affine
  exact MorphismProperty.Over.mapPullbackAdj
    (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
    (Q := (⊤ : MorphismProperty Scheme.{u})) (f := f)
    (show IsAffineHom f from inferInstance) trivial

instance [IsAffineHom f] : (map (f := f)).IsLeftAdjoint :=
  ⟨Affine.pullback f, ⟨mapPullbackAdjunction (f := f)⟩⟩

instance [IsAffineHom f] : (Affine.pullback f).IsRightAdjoint :=
  ⟨map (f := f), ⟨mapPullbackAdjunction (f := f)⟩⟩

end

section AffineBase

variable [IsAffine S]

instance (X : Affine S) : IsAffine ((Functor.fromPUnit S).obj X.right) := ‹IsAffine S›

instance (X : Affine S) : IsAffine X.left := by
  exact @isAffine_of_isAffineHom X.left S X.hom X.prop ‹IsAffine S›

instance (X : Affine S) : IsAffine ((𝟭 Scheme).obj X.left) := inferInstanceAs <| IsAffine X.left

def toAffine : Affine S ⥤ Over (AffineScheme.mk S inferInstance) :=
  { obj := fun X ↦ Over.mk (AffineScheme.ofHom X.hom)
    map := fun {X Y} f ↦ Over.homMk (AffineScheme.ofHom f.left) <| by
      apply ObjectProperty.hom_ext
      exact CategoryTheory.Over.w f.1 }

noncomputable
def fromAffine : Over (AffineScheme.mk S inferInstance) ⥤ Affine S :=
  { obj := fun X ↦
      let hHom : IsAffineHom X.hom.hom :=
        @isAffineHom_of_isAffine X.left.obj S X.hom.hom
          (isAffine_affineScheme X.left) ‹IsAffine S›
      MorphismProperty.Over.mk (⊤ : MorphismProperty Scheme.{u}) X.hom.hom hHom
    map := fun {X Y} f ↦ MorphismProperty.Over.homMk f.left.hom <| by
      exact congrArg
        (fun k : X.left ⟶ AffineScheme.mk S inferInstance ↦ k.hom)
        (CategoryTheory.Over.w f) }

lemma toAffine_fromAffine : toAffine S ⋙ fromAffine S = 𝟭 _ := rfl
lemma fromAffine_toAffine : fromAffine S ⋙ toAffine S = 𝟭 _ := rfl

def toAffineEquiv : Affine S ≌ Over (AffineScheme.mk S inferInstance) :=
  CategoryTheory.Equivalence.mk (toAffine S) (fromAffine S)
    (eqToIso (toAffine_fromAffine S).symm)
    (eqToIso (fromAffine_toAffine S))

instance : (toAffine S).IsEquivalence := (toAffineEquiv S).isEquivalence_functor
instance : (fromAffine S).IsEquivalence := (toAffineEquiv S).isEquivalence_inverse

def Over.AffineΓ : Over (AffineScheme.mk S inferInstance) ⥤ (Under Γ(S, ⊤))ᵒᵖ :=
  Over.post AffineScheme.Γ.rightOp ⋙ (Over.opEquivOpUnder _).functor

instance : (Over.AffineΓ S).IsEquivalence := inferInstanceAs <|
  (Over.post AffineScheme.Γ.rightOp ⋙ (Over.opEquivOpUnder _).functor).IsEquivalence

def Γ : (Affine S)ᵒᵖ ⥤ Under Γ(S, ⊤) :=
  (toAffine S ⋙ Over.AffineΓ S).leftOp

instance : (Γ S).IsEquivalence :=
  inferInstanceAs <| (toAffine S ⋙ Over.AffineΓ S).leftOp.IsEquivalence

section

variable {T : Scheme.{u}} (f : T ⟶ S) [IsAffine T]

variable {S}

def pullbackIsoPushout (X : (Affine S)ᵒᵖ) :
    (Γ T).obj (op ((Affine.pullback f).obj X.unop)) ≅
      Under.mk (pushout.inr ((Γ S).obj X).hom (f.app ⊤)) :=
  have hXHom : IsAffineHom X.unop.hom := X.unop.prop
  have hX : IsAffine X.unop.left :=
    @isAffine_of_isAffineHom X.unop.left S X.unop.hom hXHom inferInstance
  have : IsAffine ((Functor.id Scheme).obj X.unop.left) := hX
  have : IsAffine ((Functor.fromPUnit S).obj X.unop.right) :=
    inferInstanceAs (IsAffine S)
  Under.isoMk
    (ΓpullbackIsoPushout (X := X.unop.left) (Y := T) (S := S)
      (X.unop.hom : X.unop.left ⟶ S) f) <| by
        change (Limits.pullback.snd X.unop.hom f).appTop ≫
          (ΓpullbackIsoPushout X.unop.hom f).hom =
            pushout.inr X.unop.hom.appTop f.appTop
        exact app_snd_ΓpullbackIsoPushout_hom X.unop.hom f

def pullbackΓIso : (Affine.pullback f).op ⋙ Γ T ≅
    Γ S ⋙ Under.pushout (f.app ⊤) :=
  NatIso.ofComponents (pullbackIsoPushout f) <| by
    intro X Y g
    ext : 1
    have hXHom : IsAffineHom X.unop.hom := X.unop.prop
    have hYHom : IsAffineHom Y.unop.hom := Y.unop.prop
    have hX : IsAffine X.unop.left :=
      @isAffine_of_isAffineHom X.unop.left S X.unop.hom hXHom inferInstance
    have hY : IsAffine Y.unop.left :=
      @isAffine_of_isAffineHom Y.unop.left S Y.unop.hom hYHom inferInstance
    have : IsAffine ((Functor.id Scheme).obj X.unop.left) := hX
    have : IsAffine ((Functor.id Scheme).obj Y.unop.left) := hY
    have : IsAffine ((Functor.fromPUnit S).obj X.unop.right) :=
      inferInstanceAs (IsAffine S)
    have : IsAffine ((Functor.fromPUnit S).obj Y.unop.right) :=
      inferInstanceAs (IsAffine S)
    let eX : Γ(((Affine.pullback f).obj X.unop).left, ⊤) ≅
        pushout X.unop.hom.appTop f.appTop :=
      ΓpullbackIsoPushout X.unop.hom f
    let eY : Γ(((Affine.pullback f).obj Y.unop).left, ⊤) ≅
        pushout Y.unop.hom.appTop f.appTop :=
      ΓpullbackIsoPushout Y.unop.hom f
    let m : ((Affine.pullback f).obj Y.unop).left ⟶
        ((Affine.pullback f).obj X.unop).left :=
      ((Affine.pullback f).map g.unop).left
    let gm : Y.unop.left ⟶ X.unop.left := g.unop.left
    let pX : ((Affine.pullback f).obj X.unop).left ⟶ X.unop.left :=
      Limits.pullback.fst X.unop.hom f
    let pY : ((Affine.pullback f).obj Y.unop).left ⟶ Y.unop.left :=
      Limits.pullback.fst Y.unop.hom f
    let sX : ((Affine.pullback f).obj X.unop).left ⟶ T :=
      Limits.pullback.snd X.unop.hom f
    let sY : ((Affine.pullback f).obj Y.unop).left ⟶ T :=
      Limits.pullback.snd Y.unop.hom f
    have hgm : gm ≫ X.unop.hom = Y.unop.hom :=
      CategoryTheory.Over.w g.unop.hom
    have hpY : pY ≫ Y.unop.hom = sY ≫ f :=
      Limits.pullback.condition
    let l : ((Affine.pullback f).obj Y.unop).left ⟶
        ((Affine.pullback f).obj X.unop).left :=
      Limits.pullback.lift (pY ≫ gm) sY <| by
        exact (congrArg (fun z ↦ pY ≫ z) hgm).trans hpY
    have hm : m = l := rfl
    have hl_fst : l ≫ pX = pY ≫ gm :=
      Limits.pullback.lift_fst _ _ _
    have hl_snd : l ≫ sX = sY :=
      Limits.pullback.lift_snd _ _ _
    have hm_fst : m ≫ pX = pY ≫ gm :=
      (congrArg (fun z ↦ z ≫ pX) hm).trans hl_fst
    have hm_snd : m ≫ sX = sY :=
      (congrArg (fun z ↦ z ≫ sX) hm).trans hl_snd
    let mΓ := m.appTop
    let gmΓ := gm.appTop
    let pXΓ := pX.appTop
    let pYΓ := pY.appTop
    let sXΓ := sX.appTop
    let sYΓ := sY.appTop
    let iX := pushout.inl X.unop.hom.appTop f.appTop
    let iY := pushout.inl Y.unop.hom.appTop f.appTop
    let rX := pushout.inr X.unop.hom.appTop f.appTop
    let rY := pushout.inr Y.unop.hom.appTop f.appTop
    have hm_fstΓ : pXΓ ≫ mΓ = gmΓ ≫ pYΓ :=
      congrArg Scheme.Hom.appTop hm_fst
    have hm_sndΓ : sXΓ ≫ mΓ = sYΓ :=
      congrArg Scheme.Hom.appTop hm_snd
    have hgmΓ :
        X.unop.hom.appTop ≫ gmΓ = Y.unop.hom.appTop :=
      congrArg Scheme.Hom.appTop hgm
    have hinlX :
        iX ≫ eX.inv = pXΓ :=
      inl_ΓpullbackIsoPushout_inv X.unop.hom f
    have hinrX :
        rX ≫ eX.inv = sXΓ :=
      inr_ΓpullbackIsoPushout_inv X.unop.hom f
    have hfstY :
        pYΓ ≫ eY.hom = iY :=
      app_fst_ΓpullbackIsoPushout_hom Y.unop.hom f
    have hsndY :
        sYΓ ≫ eY.hom = rY :=
      app_snd_ΓpullbackIsoPushout_hom Y.unop.hom f
    have hcompat :
        X.unop.hom.appTop ≫ (gmΓ ≫ iY) = f.appTop ≫ rY := by
      calc
        X.unop.hom.appTop ≫ (gmΓ ≫ iY) =
            (X.unop.hom.appTop ≫ gmΓ) ≫ iY :=
          (Category.assoc _ _ _).symm
        _ = Y.unop.hom.appTop ≫ iY :=
          congrArg (fun z ↦ z ≫ iY) hgmΓ
        _ = f.appTop ≫ rY := pushout.condition
    have hinlDesc :
        iX ≫ pushout.desc (gmΓ ≫ iY) rY hcompat = gmΓ ≫ iY :=
      pushout.inl_desc _ _ _
    have hinrDesc :
        rX ≫ pushout.desc (gmΓ ≫ iY) rY hcompat = rY :=
      pushout.inr_desc _ _ _
    change mΓ ≫ eY.hom =
      eX.hom ≫
        pushout.desc (gmΓ ≫ iY) rY hcompat
    apply (cancel_epi eX.inv).1
    rw [eX.inv_hom_id_assoc]
    apply pushout.hom_ext
    · exact calc
        iX ≫ eX.inv ≫ mΓ ≫ eY.hom =
            (iX ≫ eX.inv) ≫ (mΓ ≫ eY.hom) :=
          (Category.assoc _ _ _).symm
        _ = pXΓ ≫ (mΓ ≫ eY.hom) :=
          congrArg (fun z ↦ z ≫ (mΓ ≫ eY.hom)) hinlX
        _ = (pXΓ ≫ mΓ) ≫ eY.hom :=
          (Category.assoc _ _ _).symm
        _ = (gmΓ ≫ pYΓ) ≫ eY.hom :=
          congrArg (fun z ↦ z ≫ eY.hom) hm_fstΓ
        _ = gmΓ ≫ (pYΓ ≫ eY.hom) :=
          Category.assoc _ _ _
        _ = gmΓ ≫ iY :=
          congrArg (fun z ↦ gmΓ ≫ z) hfstY
        _ = iX ≫ pushout.desc (gmΓ ≫ iY) rY hcompat :=
          hinlDesc.symm
    · exact calc
        rX ≫ eX.inv ≫ mΓ ≫ eY.hom =
            (rX ≫ eX.inv) ≫ (mΓ ≫ eY.hom) :=
          (Category.assoc _ _ _).symm
        _ = sXΓ ≫ (mΓ ≫ eY.hom) :=
          congrArg (fun z ↦ z ≫ (mΓ ≫ eY.hom)) hinrX
        _ = (sXΓ ≫ mΓ) ≫ eY.hom :=
          (Category.assoc _ _ _).symm
        _ = sYΓ ≫ eY.hom :=
          congrArg (fun z ↦ z ≫ eY.hom) hm_sndΓ
        _ = rY := hsndY
        _ = rX ≫ pushout.desc (gmΓ ≫ iY) rY hcompat :=
          hinrDesc.symm

end

variable {J : Type t} [Category J] [UnivLE.{t, u}]

instance : HasLimitsOfShape J (Affine S)ᵒᵖ :=
  Adjunction.hasLimitsOfShape_of_equivalence (Γ S)

instance hasColimitsOfShape_of_isAffine : HasColimitsOfShape J (Affine S) :=
  Limits.hasColimitsOfShape_of_hasLimitsOfShape_op

instance : HasColimitsOfShape J (MorphismProperty.Over @IsAffineHom ⊤ S) :=
  hasColimitsOfShape_of_isAffine _

variable (T : Scheme.{u}) [IsAffine T] (f : T ⟶ S)

instance [Flat f] : PreservesFiniteLimits (Under.pushout (f.app ⊤)) := by
  apply CommRingCat.Under.preservesFiniteLimits_of_flat (Scheme.Hom.app f ⊤)
  apply HasRingHomProperty.appTop (P := @Flat)
  infer_instance

instance preservesColimitsOfShapePullback
    [hpush : PreservesLimitsOfShape Jᵒᵖ (Under.pushout (f.app ⊤))] :
    PreservesColimitsOfShape J (Affine.pullback f) := by
  have hcomp : PreservesLimitsOfShape Jᵒᵖ (Γ S ⋙ Under.pushout (f.app ⊤)) :=
    CategoryTheory.Limits.comp_preservesLimitsOfShape (Γ S) (Under.pushout (f.app ⊤))
  let : PreservesLimitsOfShape Jᵒᵖ ((Affine.pullback f).op ⋙ Γ T) :=
    (preservesLimitsOfShape_iff_of_natIso (J := Jᵒᵖ) (pullbackΓIso f).symm).mp hcomp
  let : PreservesLimitsOfShape Jᵒᵖ (Affine.pullback f).op :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Γ T)
  exact preservesColimitsOfShape_of_op J (Affine.pullback f)

instance [Flat f] : PreservesFiniteColimits (Affine.pullback f) where
  preservesFiniteColimits _ := inferInstance

instance [Flat f] :
    PreservesFiniteColimits (MorphismProperty.Over.pullback @IsAffineHom ⊤ f) :=
  inferInstanceAs <| PreservesFiniteColimits (Affine.pullback f)

end AffineBase

section

variable {J : Type t} [UnivLE.{t, u}] [SmallCategory J] [FinCategory J] (D : J ⥤ Affine S)

instance (i) : IsAffine (S.directedAffineCover.X i) :=
  i.2

variable {S} in

def colimitGluingData : S.directedAffineCover.ColimitGluingData D where
  cocone _ := colimit.cocone _
  isColimit _ := colimit.isColimit _
  prop_trans := by
    intro i j hij
    have hhom : (homOfLE (leOfHom hij) : i ⟶ j) = hij :=
      homOfLE_leOfHom hij
    have h₁ :
        Scheme.Cover.trans S.directedAffineCover hij =
          Scheme.Cover.trans S.directedAffineCover
            (homOfLE (leOfHom hij) : i ⟶ j) :=
      congrArg
        (fun k : i ⟶ j ↦ Scheme.Cover.trans S.directedAffineCover k)
        hhom.symm
    have h₂ :
        Scheme.Cover.trans S.directedAffineCover
            (homOfLE (leOfHom hij) : i ⟶ j) =
          S.homOfLE (leOfHom hij) :=
      Scheme.directedAffineCover_trans (X := S) (leOfHom hij)
    have htrans :
        Scheme.Cover.trans S.directedAffineCover hij =
          S.homOfLE (leOfHom hij) :=
      Eq.trans h₁ h₂
    have hi : IsAffine (S.directedAffineCover.X i) := i.2
    have hj : IsAffine (S.directedAffineCover.X j) := j.2
    have hAffine : IsAffineHom (S.homOfLE (leOfHom hij)) :=
      @isAffineHom_of_isAffine
        (S.directedAffineCover.X i) (S.directedAffineCover.X j)
        (S.homOfLE (leOfHom hij)) hi hj
    exact htrans.symm ▸ hAffine

instance : HasColimit D where
  exists_colimit := by
    have hmap {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
        PreservesColimitsOfShape J (map (S.homOfLE hUV)) :=
      inferInstance
    have hpb {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
        PreservesColimitsOfShape J (Affine.pullback (S.homOfLE hUV)) :=
      inferInstance
    let _ : ∀ {i j : S.directedAffineCover.I₀} (hij : i ⟶ j),
        PreservesColimitsOfShape J
          (MorphismProperty.Over.pullback
            (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
            (S.directedAffineCover.trans hij)) :=
      fun {i j} hij ↦ by
        have hhom : (homOfLE (leOfHom hij) : i ⟶ j) = hij :=
          homOfLE_leOfHom hij
        have h₁ :
            Scheme.Cover.trans S.directedAffineCover hij =
              Scheme.Cover.trans S.directedAffineCover
                (homOfLE (leOfHom hij) : i ⟶ j) :=
          congrArg
            (fun k : i ⟶ j ↦ Scheme.Cover.trans S.directedAffineCover k)
            hhom.symm
        have h₂ :
            Scheme.Cover.trans S.directedAffineCover
                (homOfLE (leOfHom hij) : i ⟶ j) =
              S.homOfLE (leOfHom hij) :=
          Scheme.directedAffineCover_trans (X := S) (leOfHom hij)
        have htrans :
            Scheme.Cover.trans S.directedAffineCover hij =
              S.homOfLE (leOfHom hij) :=
          Eq.trans h₁ h₂
        have hraw : PreservesColimitsOfShape J
            (MorphismProperty.Over.pullback
              (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
              (S.homOfLE (leOfHom hij))) :=
          hpb (leOfHom hij)
        exact htrans.symm ▸ hraw
    use (colimitGluingData D).gluedCocone
    exact (colimitGluingData D).isColimitGluedCocone

end

instance : HasFiniteColimits (Affine S) where
  out J _ _ := { }

instance {U : Scheme.{u}} (f : U ⟶ S) [IsOpenImmersion f] [IsAffine U] :
    PreservesFiniteColimits (Affine.pullback f) := by
  wlog h : ∃ (V : S.Opens) (h : U = V), IsAffineOpen V ∧ h ▸ f = V.ι
  · let V : S.Opens := f.opensRange
    have _ : IsAffineOpen V := isAffineOpen_opensRange f
    let e : U ≅ V := f.isoOpensRange
    have heq : f = e.hom ≫ V.ι := by simp [e, V]
    rw [heq]
    let iso := MorphismProperty.Over.pullbackComp
      (P := @IsAffineHom)
      (Q := ⊤) e.hom V.ι
    constructor
    intro J _ _
    let eq : Affine U ≌ Affine V := MorphismProperty.Over.pullbackIso _ _ e
    have heq : Affine.pullback e.hom = eq.inverse := rfl
    let recurse := this
    let : PreservesColimitsOfShape J (Affine.pullback e.hom) := by
      rw [heq]
      infer_instance
    let : IsAffine V := ‹_›
    let : PreservesFiniteColimits (Affine.pullback V.ι) :=
      recurse _ _ ⟨_, rfl, isAffineOpen_opensRange f, rfl⟩
    let : PreservesColimitsOfShape J (Affine.pullback V.ι) := inferInstance
    have hcomp : PreservesColimitsOfShape J
        (Affine.pullback V.ι ⋙ Affine.pullback e.hom) :=
      CategoryTheory.Limits.comp_preservesColimitsOfShape
        (Affine.pullback V.ι) (Affine.pullback e.hom)
    exact (preservesColimitsOfShape_iff_of_natIso iso.symm).mp hcomp
  obtain ⟨V, rfl, hV, rfl⟩ := h
  constructor
  intro J _ _
  constructor
  intro D
  have hmap {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
      PreservesColimitsOfShape J (map (S.homOfLE hUV)) :=
    inferInstance
  have hpb {U V : S.affineOpens} (hUV : U.1 ≤ V.1) :
      PreservesColimitsOfShape J (Affine.pullback (S.homOfLE hUV)) :=
    inferInstance
  let _ : ∀ {i j : S.directedAffineCover.I₀} (hij : i ⟶ j),
      PreservesColimitsOfShape J
        (MorphismProperty.Over.pullback
          (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
          (S.directedAffineCover.trans hij)) :=
    fun {i j} hij ↦ by
      have hhom : (homOfLE (leOfHom hij) : i ⟶ j) = hij :=
        homOfLE_leOfHom hij
      have h₁ :
          Scheme.Cover.trans S.directedAffineCover hij =
            Scheme.Cover.trans S.directedAffineCover
              (homOfLE (leOfHom hij) : i ⟶ j) :=
        congrArg
          (fun k : i ⟶ j ↦ Scheme.Cover.trans S.directedAffineCover k)
          hhom.symm
      have h₂ :
          Scheme.Cover.trans S.directedAffineCover
              (homOfLE (leOfHom hij) : i ⟶ j) =
            S.homOfLE (leOfHom hij) :=
        Scheme.directedAffineCover_trans (X := S) (leOfHom hij)
      have htrans :
          Scheme.Cover.trans S.directedAffineCover hij =
            S.homOfLE (leOfHom hij) :=
        Eq.trans h₁ h₂
      have hraw : PreservesColimitsOfShape J
          (MorphismProperty.Over.pullback
            (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
            (S.homOfLE (leOfHom hij))) :=
        hpb (leOfHom hij)
      exact htrans.symm ▸ hraw
  change PreservesColimit D
    (MorphismProperty.Over.pullback
      (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ V.ι)
  have hc := (colimitGluingData D).isColimitGluedCocone
  apply CategoryTheory.Limits.preservesColimit_of_preserves_colimit_cocone hc
  let iso := (colimitGluingData D).mapCoconePullback D ⟨V, hV⟩
  have hsource :
      @IsColimit J _
        (MorphismProperty.Over (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
          (S.directedAffineCover.X ⟨V, hV⟩))
        (MorphismProperty.Comma.instCategory
          (Functor.id Scheme) (Functor.fromPUnit (S.directedAffineCover.X ⟨V, hV⟩))
          (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ ⊤)
        (D ⋙ MorphismProperty.Over.pullback
          (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
          (S.directedAffineCover.f ⟨V, hV⟩))
        ((MorphismProperty.Over.pullback
          (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤
          (S.directedAffineCover.f ⟨V, hV⟩)).mapCocone
            (colimitGluingData D).gluedCocone) :=
    ((colimitGluingData D).isColimit ⟨V, hV⟩).ofIsoColimit iso.symm
  have hX :
      S.directedAffineCover.X ⟨V, hV⟩ = (V : Scheme) :=
    Scheme.directedAffineCover_X (X := S) ⟨V, hV⟩
  cases hX
  have hf :
      S.directedAffineCover.f ⟨V, hV⟩ = V.ι :=
    Scheme.directedAffineCover_f (X := S) ⟨V, hV⟩
  cases hf
  exact hsource

end Affine

end AlgebraicGeometry

end

end Src_DotTwoNeronPort127

section Src_DotTwoNeronPort128

section

namespace AbelianVarieties
namespace NOSProofs
namespace DirectedFlatDescent
open scoped TensorProduct

universe u v w

end DirectedFlatDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.DirectedFlatDescent
open scoped TensorProduct
universe u v w
theorem Subalgebra.faithfullyFlat_of_directed_of_forall_faithfullyFlat
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    {ι : Type w} [Nonempty ι] (F : ι → Subalgebra k H) (hdir : Directed (· ≤ ·) F)
    (hle : ∀ i, F i ≤ K) (hcov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (hff : ∀ i, Module.FaithfullyFlat ↥(F i) H) :
    Module.FaithfullyFlat ↥K H := by
  classical
  have hfin : ∀ (n : ℕ) (g : Fin n → ↥K), ∃ i, ∀ a, ((g a : ↥K) : H) ∈ F i := by
    intro n g
    choose j hj using fun a => hcov _ (g a).2
    obtain ⟨i, hi⟩ := hdir.finset_le (Finset.univ.image j)
    exact ⟨i, fun a => hi (j a) (Finset.mem_image_of_mem j (Finset.mem_univ a)) (hj a)⟩
  have hfin' : ∀ {α : Type _} [Fintype α] (g : α → ↥K), ∃ i, ∀ a, ((g a : ↥K) : H) ∈ F i := by
    intro α _ g
    obtain ⟨i, hi⟩ := hfin _ (g ∘ (Fintype.equivFin α).symm)
    refine ⟨i, ?_⟩
    intro a
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi (Fintype.equivFin α a)
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨?_, ?_⟩
  · rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
    intro I hI
    obtain ⟨S, hS⟩ := hI
    let g : ↥S → ↥K := fun s => s.1
    have hgI : ∀ s : ↥S, g s ∈ I := fun s => hS ▸ Ideal.subset_span s.2
    obtain ⟨i, hi⟩ := hfin' g
    have : Module.FaithfullyFlat ↥(F i) H := hff i
    have hsurj : ∀ z : ↥I ⊗[↥K] H, ∃ h : ↥S → H, z = ∑ s, (⟨g s, hgI s⟩ : ↥I) ⊗ₜ[↥K] h s := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul m h =>
          have hm : (m : ↥K) ∈ Submodule.span ↥K (Set.range g) := by
            have hr : Set.range g = (↑S : Set ↥K) := by
              ext x; constructor
              · rintro ⟨s, rfl⟩; exact s.2
              · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
            rw [hr]
            change (m : ↥K) ∈ Ideal.span (↑S : Set ↥K)
            rw [hS]; exact m.2
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥K).mp hm
          refine ⟨fun s => c s • h, ?_⟩
          have hm' : m = ∑ s, c s • (⟨g s, hgI s⟩ : ↥I) := by
            apply Subtype.ext
            rw [← hc]
            simp only [Submodule.coe_sum, Submodule.coe_smul]
          rw [hm', TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun s _ => by rw [TensorProduct.smul_tmul]
      | add z₁ z₂ h₁ h₂ =>
          obtain ⟨f₁, rfl⟩ := h₁
          obtain ⟨f₂, rfl⟩ := h₂
          refine ⟨f₁ + f₂, ?_⟩
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by rw [Pi.add_apply, TensorProduct.tmul_add]
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨h, rfl⟩ := hsurj z
    have hrel : ∑ s, ((g s : ↥K) : H) * h s = 0 := by
      rw [map_sum] at hz
      change (∑ s, ((g s : ↥K) : H) * h s) = 0 at hz
      exact hz
    let g' : ↥S → ↥(F i) := fun s => ⟨(g s : H), hi s⟩
    let J : Ideal ↥(F i) := Ideal.span (Set.range g')
    have hJ : J.FG := ⟨Finset.univ.image g', by
      simp only [J, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
    have hinjJ := Module.Flat.iff_lift_lsmul_comp_subtype_injective.mp
      (inferInstance : Module.Flat ↥(F i) H) hJ
    let z' : ↥J ⊗[↥(F i)] H := ∑ s, (⟨g' s, Ideal.subset_span ⟨s, rfl⟩⟩ : ↥J) ⊗ₜ[↥(F i)] h s
    have hz' : z' = 0 := by
      apply hinjJ
      rw [map_zero, map_sum]
      change (∑ s, ((g s : ↥K) : H) * h s) = 0
      exact hrel
    have hJI : ∀ j : ↥(F i), j ∈ J → (Subalgebra.inclusion (hle i) j) ∈ I := by
      intro j hj
      induction hj using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨s, rfl⟩ := hx
          have : Subalgebra.inclusion (hle i) (g' s) = g s := Subtype.ext rfl
          rw [this]; exact hgI s
      | zero => rw [map_zero]; exact I.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact I.add_mem hx hy
      | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hx
    let θ₀ : ↥J →+ H →+ ↥I ⊗[↥K] H :=
      { toFun := fun j =>
          { toFun := fun x => (⟨Subalgebra.inclusion (hle i) (j : ↥(F i)), hJI _ j.2⟩ : ↥I) ⊗ₜ[↥K] x
            map_zero' := TensorProduct.tmul_zero _ _
            map_add' := fun x y => TensorProduct.tmul_add _ x y }
        map_zero' := by
          ext x
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
          have : (⟨Subalgebra.inclusion (hle i) ((0 : ↥J) : ↥(F i)), hJI _ (0 : ↥J).2⟩ : ↥I) = 0 :=
            Subtype.ext (map_zero _)
          rw [this, TensorProduct.zero_tmul]
        map_add' := fun j j' => by
          ext x
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, ←
              TensorProduct.add_tmul]
          congr 1 }
    let θ : ↥J ⊗[↥(F i)] H →+ ↥I ⊗[↥K] H := TensorProduct.liftAddHom θ₀ (by
      intro r j x
      change (⟨Subalgebra.inclusion (hle i) ((r • j : ↥J) : ↥(F i)), _⟩ : ↥I) ⊗ₜ[↥K] x
        = (⟨Subalgebra.inclusion (hle i) (j : ↥(F i)), _⟩ : ↥I) ⊗ₜ[↥K] (r • x)
      have e1 : (⟨Subalgebra.inclusion (hle i) ((r • j : ↥J) : ↥(F i)), hJI _ (r • j).2⟩ : ↥I)
          = (Subalgebra.inclusion (hle i) r) • (⟨Subalgebra.inclusion (hle i) (j : ↥(F i)), hJI _
              j.2⟩ : ↥I) := by
        apply Subtype.ext
        change Subalgebra.inclusion (hle i) (r * (j : ↥(F i))) = Subalgebra.inclusion (hle i) r * _
        exact map_mul _ _ _
      rw [e1, TensorProduct.smul_tmul]
      rfl)
    have hθ : ∀ s, θ ((⟨g' s, Ideal.subset_span ⟨s, rfl⟩⟩ : ↥J) ⊗ₜ[↥(F i)] h s)
        = (⟨g s, hgI s⟩ : ↥I) ⊗ₜ[↥K] h s := by
      intro s
      rw [TensorProduct.liftAddHom_tmul]
      change (⟨Subalgebra.inclusion (hle i) (g' s), _⟩ : ↥I) ⊗ₜ[↥K] h s = _
      congr 1
    calc (∑ s, (⟨g s, hgI s⟩ : ↥I) ⊗ₜ[↥K] h s) = θ z' := by
          rw [map_sum]; exact Finset.sum_congr rfl fun s _ => (hθ s).symm
      _ = 0 := by rw [hz', map_zero]
  · intro I hI1
    have h1 : (1 : H) ∈ I.map (algebraMap ↥K H) := by
      have : (1 : H) ∈ I • (⊤ : Submodule ↥K H) := by rw [hI1]; exact Submodule.mem_top
      rw [Ideal.smul_top_eq_map] at this
      exact this
    obtain ⟨n, x, m₀, hsum⟩ := Submodule.mem_span_set'.mp h1
    have hm₀ : ∀ t, ∃ m ∈ I, (m₀ t : H) = algebraMap ↥K H m := fun t => by
      obtain ⟨m, hm, hmt⟩ := (m₀ t).2
      exact ⟨m, hm, hmt.symm⟩
    choose m hmI hm using hm₀
    obtain ⟨i, hi⟩ := hfin n m
    have : Module.FaithfullyFlat ↥(F i) H := hff i
    let m' : Fin n → ↥(F i) := fun t => ⟨(m t : H), hi t⟩
    let J : Ideal ↥(F i) := Ideal.span (Set.range m')
    have hJ1 : J • (⊤ : Submodule ↥(F i) H) = ⊤ := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff, Ideal.eq_top_iff_one, ← hsum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [smul_eq_mul]
      refine Ideal.mul_mem_left _ _ ?_
      rw [hm t]
      have : algebraMap ↥K H (m t) = algebraMap ↥(F i) H (m' t) := rfl
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, rfl⟩)
    have hJ : J = ⊤ := ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top _ _).mp (hff i)).2 J
        hJ1
    have h1J : (1 : ↥(F i)) ∈ J := by rw [hJ]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1J
    rw [Ideal.eq_top_iff_one]
    have : (1 : ↥K) = ∑ t, Subalgebra.inclusion (hle i) (c t) * m t := by
      apply Subtype.ext
      have := congrArg (fun y : ↥(F i) => (y : H)) hc
      simp only [Subalgebra.coe_one] at this
      rw [Subalgebra.coe_one, ← this]
      change (F i).val (∑ t, c t * m' t) =
        K.val (∑ t, Subalgebra.inclusion (hle i) (c t) * m t)
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [this]
    exact I.sum_mem fun t _ => I.mul_mem_left _ (hmI t)
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace BaseChangeFlatDescent
open scoped TensorProduct

universe u v w

namespace S17Ta

universe u₁ u₂ u₃

section Descent

variable (R : Type u₁) [CommRing R] (S : Type u₂) [CommRing S] [Algebra R S]
variable (M : Type u₃) [AddCommGroup M] [Module R M]

noncomputable def cancelIso (N : Type*) [AddCommGroup N] [Module R N] :
    (S ⊗[R] M) ⊗[S] (S ⊗[R] N) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S (S ⊗[R] M) N).trans
    (TensorProduct.AlgebraTensorModule.assoc R R S S M N)

theorem cancelIso_tmul {N : Type*} [AddCommGroup N] [Module R N] (s s' : S) (m : M) (n : N) :
    cancelIso R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (s' ⊗ₜ[R] n)) = (s' * s) ⊗ₜ[R] (m ⊗ₜ[R] n) := by
  simp only [cancelIso, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.assoc_tmul, TensorProduct.smul_tmul', smul_eq_mul]

theorem cancelIso_naturality {N : Type*} [AddCommGroup N] [Module R N] {N' : Type*} [AddCommGroup
    N'] [Module R N']
    (f : N →ₗ[R] N') (z : (S ⊗[R] M) ⊗[S] (S ⊗[R] N)) :
    cancelIso R S M N' (((f.baseChange S).lTensor (S ⊗[R] M)) z)
      = (f.lTensor M).lTensor S (cancelIso R S M N z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul s m =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul s' n =>
              rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, cancelIso_tmul, cancelIso_tmul,
                LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]

theorem faithfullyFlat_of_faithfullyFlat_baseChange [Module.FaithfullyFlat R S]
    [Module.FaithfullyFlat S (S ⊗[R] M)] : Module.FaithfullyFlat R M := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  constructor
  · rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S]
    have hfS : Function.Injective (f.baseChange S) :=
        Module.Flat.lTensor_preserves_injective_linearMap f hf
    have hg : Function.Injective ((f.baseChange S).lTensor (S ⊗[R] M)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hfS
    have hcomp : ((f.lTensor M).lTensor S : S ⊗[R] (M ⊗[R] N) → S ⊗[R] (M ⊗[R] N'))
        = (cancelIso R S M N') ∘ ((f.baseChange S).lTensor (S ⊗[R] M)) ∘ (cancelIso R S M N).symm
            := by
      funext z
      simp only [Function.comp_apply]
      rw [cancelIso_naturality, LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact (cancelIso R S M N').injective.comp (hg.comp (cancelIso R S M N).symm.injective)
  · intro I hI hIM
    let J : Ideal S := I.map (algebraMap R S)
    have hJ : J ≠ ⊤ := by
      intro hJ
      have h1 := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp inferInstance).2 I hI
      apply h1
      have hJ' : Ideal.map (algebraMap R S) I = ⊤ := hJ
      rw [Ideal.smul_top_eq_map, hJ']
      rfl
    have h2 := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal S (S ⊗[R] M)).mp inferInstance).2
        J hJ
    apply h2
    have hone : ∀ m : M, (1 : S) ⊗ₜ[R] m ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
      intro m
      have hm : m ∈ I • (⊤ : Submodule R M) := by rw [hIM]; exact Submodule.mem_top
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro i hi n _
        have : (1 : S) ⊗ₜ[R] (i • n) = (algebraMap R S i) • ((1 : S) ⊗ₜ[R] n) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [this]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hi) Submodule.mem_top
      · intro x y hx hy
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hx hy
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul s m =>
        have : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by rw [TensorProduct.smul_tmul', smul_eq_mul,
            mul_one]
        rw [this]
        exact Submodule.smul_mem _ s (hone m)

end Descent

end S17Ta

namespace S17Ta

section Plumbing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
variable (k' : Type w) [Field k'] [Algebra k k']

noncomputable abbrev φ : k' ⊗[k] ↥K →ₐ[k'] k' ⊗[k] H := Algebra.TensorProduct.map (AlgHom.id k' k')
    K.val

noncomputable abbrev K' : Subalgebra k' (k' ⊗[k] H) := (φ K k').range

theorem φ_tmul (c : k') (x : ↥K) : φ K k' (c ⊗ₜ[k] x) = c ⊗ₜ[k] (x : H) := by
  rw [Algebra.TensorProduct.map_tmul]; rfl

theorem tmul_mem (c : k') {y : H} (hy : y ∈ K) : c ⊗ₜ[k] y ∈ K' K k' :=
  ⟨c ⊗ₜ[k] ⟨y, hy⟩, φ_tmul K k' c ⟨y, hy⟩⟩

noncomputable def ι : ↥K →ₐ[k] ↥(K' K k') :=
  (((φ K k').rangeRestrict).restrictScalars k).comp Algebra.TensorProduct.includeRight

theorem ι_apply_coe (x : ↥K) : ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) = (1 : k') ⊗ₜ[k] (x : H) := by
  change φ K k' ((1 : k') ⊗ₜ[k] x) = _
  exact φ_tmul K k' 1 x

end Plumbing

end S17Ta

end BaseChangeFlatDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.BaseChangeFlatDescent
open scoped TensorProduct
universe u v w
open S17Ta in
theorem Subalgebra.faithfullyFlat_of_faithfullyFlat_range_baseChange
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    (k' : Type w) [Field k'] [Algebra k k']
    (hff : Module.FaithfullyFlat
      ↥((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) (k' ⊗[k] H)) :
    Module.FaithfullyFlat ↥K H := by
  classical
  have : Module.FaithfullyFlat ↥(K' K k') (k' ⊗[k] H) := hff
  let algKK' : Algebra ↥K ↥(K' K k') := (ι K k').toRingHom.toAlgebra
  have hsmulK' : ∀ (x : ↥K) (κ : ↥(K' K k')), x • κ = ι K k' x * κ := fun _ _ => rfl
  have towerk : IsScalarTower k ↥K ↥(K' K k') := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    apply Subtype.ext
    change algebraMap k (k' ⊗[k] H) c = ((ι K k' (algebraMap k ↥K c) : ↥(K' K k')) : k' ⊗[k] H)
    rw [ι_apply_coe, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let g : ↥K →ₗ[↥K] k' →ₗ[k] ↥(K' K k') :=
    LinearMap.mk₂' ↥K k (fun x c => ⟨c ⊗ₜ[k] (x : H), tmul_mem K k' c x.2⟩)
      (fun x y c => Subtype.ext (by
        change c ⊗ₜ[k] ((x + y : ↥K) : H) = c ⊗ₜ[k] (x : H) + c ⊗ₜ[k] (y : H)
        rw [Subalgebra.coe_add, TensorProduct.tmul_add]))
      (fun y x c => Subtype.ext (by
        change c ⊗ₜ[k] ((y • x : ↥K) : H) = ((ι K k' y * ⟨c ⊗ₜ[k] (x : H), tmul_mem K k' c x.2⟩ :
            ↥(K' K k')) : k' ⊗[k] H)
        rw [Subalgebra.coe_mul, ι_apply_coe, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            smul_eq_mul,
          Subalgebra.coe_mul]))
      (fun x c₁ c₂ => Subtype.ext (by
        change (c₁ + c₂) ⊗ₜ[k] (x : H) = c₁ ⊗ₜ[k] (x : H) + c₂ ⊗ₜ[k] (x : H)
        rw [TensorProduct.add_tmul]))
      (fun a x c => Subtype.ext (by
        change (a • c) ⊗ₜ[k] (x : H) = a • (c ⊗ₜ[k] (x : H))
        rw [TensorProduct.smul_tmul']))
  let f : ↥K ⊗[k] k' →ₗ[↥K] ↥(K' K k') := TensorProduct.AlgebraTensorModule.lift g
  have hf : ∀ (x : ↥K) (c : k'), f (x ⊗ₜ[k] c) = ⟨c ⊗ₜ[k] (x : H), tmul_mem K k' c x.2⟩ := fun x c
      => by
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
  have hfsurj : Function.Surjective f := by
    have key : ∀ t : k' ⊗[k] ↥K, ∃ s, f s = ⟨φ K k' t, t, rfl⟩ := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul c x => exact ⟨x ⊗ₜ[k] c, by rw [hf]; exact Subtype.ext (φ_tmul K k' c x).symm⟩
      | add t₁ t₂ h₁ h₂ =>
          obtain ⟨s₁, hs₁⟩ := h₁
          obtain ⟨s₂, hs₂⟩ := h₂
          exact ⟨s₁ + s₂, by
            rw [map_add, hs₁, hs₂]
            exact Subtype.ext (show φ K k' t₁ + φ K k' t₂ = φ K k' (t₁ + t₂) by rw [map_add])⟩
    rintro ⟨y, t, rfl⟩
    obtain ⟨s, hs⟩ := key t
    exact ⟨s, hs⟩
  have hfval : ∀ s, ((f s : ↥(K' K k')) : k' ⊗[k] H)
      = (K.val.toLinearMap.lTensor k') (TensorProduct.comm k ↥K k' s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, Subalgebra.coe_add, hx, hy, map_add, map_add]
    | tmul x c => rw [hf, TensorProduct.comm_tmul, LinearMap.lTensor_tmul]; rfl
  have hfinj : Function.Injective f := by
    intro s₁ s₂ h
    have h' : ((f s₁ : ↥(K' K k')) : k' ⊗[k] H) = f s₂ := congrArg Subtype.val h
    rw [hfval, hfval] at h'
    exact (TensorProduct.comm k ↥K k').injective
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective h')
  let e : ↥K ⊗[k] k' ≃ₗ[↥K] ↥(K' K k') := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  have : Module.FaithfullyFlat ↥K ↥(K' K k') := Module.FaithfullyFlat.of_linearEquiv ↥K (↥K ⊗[k]
      k') e.symm
  let modKH' : Module ↥K (k' ⊗[k] H) := Module.compHom (k' ⊗[k] H) (ι K k').toRingHom
  have hsmulH' : ∀ (x : ↥K) (z : k' ⊗[k] H), x • z = ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) * z :=
      fun _ _ => rfl
  have : IsScalarTower ↥K ↥(K' K k') (k' ⊗[k] H) :=
    ⟨fun x κ z => by
      change (((ι K k' x * κ : ↥(K' K k')) : k' ⊗[k] H)) * z = ((ι K k' x : ↥(K' K k')) : k' ⊗[k]
          H) * ((κ : k' ⊗[k] H) * z)
      rw [Subalgebra.coe_mul, mul_assoc]⟩
  let g' : ↥(K' K k') →ₗ[↥(K' K k')] H →ₗ[↥K] (k' ⊗[k] H) :=
    LinearMap.mk₂' ↥(K' K k') ↥K (fun κ h => (κ : k' ⊗[k] H) * ((1 : k') ⊗ₜ[k] h))
      (fun κ₁ κ₂ h => by rw [Subalgebra.coe_add, add_mul])
      (fun κ' κ h => by
        change ((κ' * κ : ↥(K' K k')) : k' ⊗[k] H) * _ = (κ' : k' ⊗[k] H) * ((κ : k' ⊗[k] H) * _)
        rw [Subalgebra.coe_mul, mul_assoc])
      (fun κ h₁ h₂ => by rw [TensorProduct.tmul_add, mul_add])
      (fun x κ h => by
        change (κ : k' ⊗[k] H) * ((1 : k') ⊗ₜ[k] ((x : H) * h)) = ((ι K k' x : ↥(K' K k')) : k'
            ⊗[k] H) * ((κ : k' ⊗[k] H) * _)
        rw [ι_apply_coe, ← mul_one (1 : k'), ← Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        ring)
  let Φ₀ : ↥(K' K k') ⊗[↥K] H →ₗ[↥(K' K k')] (k' ⊗[k] H) := TensorProduct.AlgebraTensorModule.lift
      g'
  have hΦ₀ : ∀ (κ : ↥(K' K k')) (h : H), Φ₀ (κ ⊗ₜ[↥K] h) = (κ : k' ⊗[k] H) * ((1 : k') ⊗ₜ[k] h) :=
      fun κ h => by
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
  have hΦ₀surj : Function.Surjective Φ₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro z -
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul c h =>
        refine ⟨(⟨c ⊗ₜ[k] (1 : H), tmul_mem K k' c K.one_mem⟩ : ↥(K' K k')) ⊗ₜ[↥K] h, ?_⟩
        rw [hΦ₀]
        change (c ⊗ₜ[k] (1 : H)) * ((1 : k') ⊗ₜ[k] h) = c ⊗ₜ[k] h
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let cK : k' → ↥(K' K k') := fun c => ⟨c ⊗ₜ[k] (1 : H), tmul_mem K k' c K.one_mem⟩
  have cK_zero : cK 0 = 0 := Subtype.ext (TensorProduct.zero_tmul _ (1 : H))
  have cK_add : ∀ c₁ c₂, cK (c₁ + c₂) = cK c₁ + cK c₂ := fun c₁ c₂ => Subtype.ext
      (TensorProduct.add_tmul c₁ c₂ (1 : H))
  let ψ₂ : k' →+ H →+ (↥(K' K k') ⊗[↥K] H) :=
    { toFun := fun c => (TensorProduct.mk ↥K ↥(K' K k') H (cK c)).toAddMonoidHom
      map_zero' := by
        ext h
        change cK 0 ⊗ₜ[↥K] h = 0
        rw [cK_zero, TensorProduct.zero_tmul]
      map_add' := fun c₁ c₂ => by
        ext h
        change cK (c₁ + c₂) ⊗ₜ[↥K] h = cK c₁ ⊗ₜ[↥K] h + cK c₂ ⊗ₜ[↥K] h
        rw [cK_add, TensorProduct.add_tmul] }
  have cK_smul : ∀ (a : k) (c : k'), (algebraMap k ↥K a) • cK c = cK (a • c) := by
    intro a c
    apply Subtype.ext
    change ((ι K k' (algebraMap k ↥K a) : ↥(K' K k')) : k' ⊗[k] H) * (c ⊗ₜ[k] (1 : H)) = (a • c)
        ⊗ₜ[k] (1 : H)
    rw [TensorProduct.smul_tmul, ι_apply_coe, Subalgebra.coe_algebraMap,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.algebraMap_eq_smul_one]
  let Ψ : k' ⊗[k] H →+ (↥(K' K k') ⊗[↥K] H) := TensorProduct.liftAddHom ψ₂ (fun a c h => by
    change cK (a • c) ⊗ₜ[↥K] h = cK c ⊗ₜ[↥K] (a • h)
    have e1 : ((algebraMap k ↥K a) • cK c) ⊗ₜ[↥K] h = cK c ⊗ₜ[↥K] ((algebraMap k ↥K a) • h) :=
      TensorProduct.smul_tmul _ _ _
    have e2 : (algebraMap k ↥K a) • h = a • h := algebraMap_smul (↥K) a h
    rw [← e2, ← e1, cK_smul])
  have hΨ : ∀ (c : k') (h : H), Ψ (c ⊗ₜ[k] h) = cK c ⊗ₜ[↥K] h := fun c h =>
    TensorProduct.liftAddHom_tmul _ _ _ _
  have hL : ∀ (t : k' ⊗[k] ↥K) (h : H),
      Ψ (φ K k' t * ((1 : k') ⊗ₜ[k] h)) = (⟨φ K k' t, t, rfl⟩ : ↥(K' K k')) ⊗ₜ[↥K] h := by
    intro t h
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
        have h1 : (⟨φ K k' (c ⊗ₜ[k] x), c ⊗ₜ[k] x, rfl⟩ : ↥(K' K k')) = x • cK c := by
          apply Subtype.ext
          change φ K k' (c ⊗ₜ[k] x) = ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) * (c ⊗ₜ[k] (1 : H))
          rw [φ_tmul, ι_apply_coe, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [h1, φ_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hΨ, TensorProduct.smul_tmul]
        rfl
    | add t₁ t₂ h₁ h₂ =>
        have h2 : (⟨φ K k' (t₁ + t₂), t₁ + t₂, rfl⟩ : ↥(K' K k'))
            = ⟨φ K k' t₁, t₁, rfl⟩ + ⟨φ K k' t₂, t₂, rfl⟩ := Subtype.ext (map_add _ _ _)
        rw [h2, TensorProduct.add_tmul, map_add, add_mul, map_add, h₁, h₂]
  have hΨΦ : ∀ w, Ψ (Φ₀ w) = w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul κ h =>
        obtain ⟨t, ht⟩ := κ.2
        have hκ : κ = ⟨φ K k' t, t, rfl⟩ := Subtype.ext ht.symm
        rw [hκ, hΦ₀]
        exact hL t h
  have hΦ₀inj : Function.Injective Φ₀ := fun w₁ w₂ h => by
    rw [← hΨΦ w₁, ← hΨΦ w₂, h]
  let Φ : ↥(K' K k') ⊗[↥K] H ≃ₗ[↥(K' K k')] (k' ⊗[k] H) := LinearEquiv.ofBijective Φ₀ ⟨hΦ₀inj,
      hΦ₀surj⟩
  have : Module.FaithfullyFlat ↥(K' K k') (↥(K' K k') ⊗[↥K] H) :=
    Module.FaithfullyFlat.of_linearEquiv ↥(K' K k') (k' ⊗[k] H) Φ
  exact faithfullyFlat_of_faithfullyFlat_baseChange ↥K ↥(K' K k') H
end
end

section

namespace AbelianVarieties
open Module
namespace NOSProofs
namespace FaithfullyFlatDescent
open TensorProduct
namespace Module
namespace Flat
open Flat
end Module.Flat

theorem Module.Flat.of_flat_of_faithfullyFlat_right_aux (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  rw [← LinearMap.baseChange_eq_lTensor,
    ← Module.FaithfullyFlat.lTensor_injective_iff_injective S T]
  have key : ∀ x, TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P
      (((f.baseChange S).lTensor T) x) =
      f.lTensor T (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t y =>
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul s n =>
        simp only [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
  have hT : Function.Injective (f.lTensor T) := Module.Flat.lTensor_preserves_injective_linearMap f
      hf
  have : Function.Injective (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P ∘
      ((f.baseChange S).lTensor T)) := by
    rw [show (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P ∘
        ((f.baseChange S).lTensor T) : _ → _) =
        f.lTensor T ∘ TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N from funext key]
    exact hT.comp (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N).injective
  exact this.of_comp

end FaithfullyFlatDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FaithfullyFlatDescent
open TensorProduct
theorem Module.Flat.of_flat_of_faithfullyFlat_right (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S :=
  Module.Flat.of_flat_of_faithfullyFlat_right_aux R S T
end
end

end Src_DotTwoNeronPort128

section Src_DotTwoTamePort097

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Subalgebra_isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite

namespace KrullAkizukiLa

open Module

def smulRange {A : Type*} [CommRing A] (a : A) (M : Type*) [AddCommGroup M] [Module A M] :
    Submodule A M :=
  LinearMap.range (DistribSMul.toLinearMap A M a)

theorem mem_smulRange_iff {A : Type*} [CommRing A] {a : A} {M : Type*} [AddCommGroup M] [Module A M]
    (x : M) : x ∈ smulRange a M ↔ ∃ y : M, a • y = x := by
  simp [smulRange, DistribSMul.toLinearMap_apply]

theorem smul_mem_smulRange {A : Type*} [CommRing A] (a : A) {M : Type*} [AddCommGroup M]
    [Module A M]
    (x : M) : a • x ∈ smulRange a M :=
  (mem_smulRange_iff (a := a) (a • x)).mpr ⟨x, rfl⟩

theorem le_of_forall_mul_le {x y c : ℕ∞} (hy : y ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ k : ℕ, (k : ℕ∞) * x ≤ (k : ℕ∞) * y + c) : x ≤ y := by
  have hx : x ≠ ⊤ := by
    intro hx
    have h1 := h 1
    rw [hx, Nat.cast_one, one_mul, one_mul] at h1
    exact (WithTop.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hy, lt_top_iff_ne_top.mpr hc⟩).ne
      (top_le_iff.mp h1)
  lift x to ℕ using hx
  lift y to ℕ using hy
  lift c to ℕ using hc
  by_contra hxy
  have hxy' : y + 1 ≤ x := by
    have : ¬ (x ≤ y) := fun h' => hxy (by exact_mod_cast h')
    omega
  have h2 := h (c + 1)
  have h3 : ((c + 1 : ℕ) : ℕ∞) * (x : ℕ∞) ≤ ((c + 1 : ℕ) : ℕ∞) * (y : ℕ∞) + (c : ℕ∞) := h2
  have h4 : (c + 1) * x ≤ (c + 1) * y + c := by exact_mod_cast h3
  have h5 : (c + 1) * (y + 1) ≤ (c + 1) * x := Nat.mul_le_mul_left _ hxy'
  nlinarith

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]

omit [IsDomain A] in
theorem isArtinianRing_quotient_span_singleton {d : A} (hd : d ≠ 0) :
    IsArtinianRing (A ⧸ Ideal.span {d}) := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨inferInstance, ?_⟩
  rw [Ring.krullDimLE_zero_iff]
  intro P hP
  set Q : Ideal A := P.comap (Ideal.Quotient.mk (Ideal.span {d})) with hQdef
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hdQ : d ∈ Q := by
    have h0 : (Ideal.Quotient.mk (Ideal.span {d})) d = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))
    rw [hQdef, Ideal.mem_comap, h0]
    exact P.zero_mem
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h] at hdQ
    exact hd ((Submodule.mem_bot A).mp hdQ)
  have hQmax : Q.IsMaximal := hQ.isMaximal hQne
  have hPQ : P = Q.map (Ideal.Quotient.mk (Ideal.span {d})) := by
    rw [hQdef, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {d}))
      Ideal.Quotient.mk_surjective hQmax with h | h
  · exact absurd (hPQ ▸ h) hP.ne_top
  · exact hPQ ▸ h
omit [IsDomain A] in
theorem length_ne_top_of_isTorsionBy {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {d : A} (hd : d ≠ 0) (hM : ∀ m : M, d • m = 0) : Module.length A M ≠ ⊤ := by
  have hI : Module.IsTorsionBySet A M (Ideal.span {d} : Set A) := by
    rw [Module.isTorsionBySet_span_singleton_iff]
    intro m
    exact hM m
  let _ : Module (A ⧸ Ideal.span {d}) M := hI.module
  let _ : IsScalarTower A (A ⧸ Ideal.span {d}) M :=
    hI.isScalarTower (S := A)
  let _ := isArtinianRing_quotient_span_singleton hd
  let _ : Module.Finite (A ⧸ Ideal.span {d}) M := Module.Finite.of_restrictScalars_finite A _ _
  let _ : IsArtinian (A ⧸ Ideal.span {d}) M := inferInstance
  let _ : IsNoetherian (A ⧸ Ideal.span {d}) M := inferInstance
  rw [Module.length_eq_of_surjective (S := A) (R := A ⧸ Ideal.span {d})
      Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

end Domain

section Filtration

variable {A : Type*} [CommRing A]

theorem pow_smul_injective {M : Type*} [AddCommGroup M] [Module A M] {a : A}
    (hinj : ∀ m : M, a • m = 0 → m = 0) (k : ℕ) (m : M) (h : a ^ k • m = 0) : m = 0 := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
      rw [pow_succ, mul_smul] at h
      exact hinj m (ih (a • m) h)

theorem smulRange_pow_succ_le {M : Type*} [AddCommGroup M] [Module A M] (a : A) (k : ℕ) :
    smulRange (a ^ (k + 1)) M ≤ smulRange (a ^ k) M := by
  rintro x hx
  obtain ⟨y, rfl⟩ := (mem_smulRange_iff x).mp hx
  exact (mem_smulRange_iff _).mpr ⟨a • y, by rw [pow_succ, mul_smul]⟩

theorem length_quot_pow {M : Type*} [AddCommGroup M] [Module A M] (a : A)
    (hinj : ∀ m : M, a • m = 0 → m = 0) (k : ℕ) :
    Module.length A (M ⧸ smulRange (a ^ k) M) = k * Module.length A (M ⧸ smulRange a M) := by
  induction k with
  | zero =>
      have htop : smulRange ((a : A) ^ 0) M = ⊤ := by
        rw [eq_top_iff]
        rintro x -
        exact (mem_smulRange_iff x).mpr ⟨x, by rw [pow_zero, one_smul]⟩
      rw [htop, Nat.cast_zero, zero_mul]
      exact Module.length_eq_zero
  | succ k ih =>
      set q1 : Submodule A M := smulRange a M
      set qk : Submodule A M := smulRange (a ^ k) M
      set qk1 : Submodule A M := smulRange (a ^ (k + 1)) M
      have hf_wd : q1 ≤ LinearMap.ker (qk1.mkQ ∘ₗ DistribSMul.toLinearMap A M (a ^ k)) := by
        rintro x hx
        obtain ⟨y, rfl⟩ := (mem_smulRange_iff x).mp hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
          Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact (mem_smulRange_iff _).mpr ⟨y, by rw [← mul_smul, ← pow_succ]⟩
      set f : (M ⧸ q1) →ₗ[A] (M ⧸ qk1) :=
        q1.liftQ (qk1.mkQ ∘ₗ DistribSMul.toLinearMap A M (a ^ k)) hf_wd
      have hf_apply : ∀ m : M, f (Submodule.Quotient.mk m) = Submodule.Quotient.mk (a ^ k • m) := by
        intro m
        rfl
      have hg_wd : qk1 ≤ qk.comap (LinearMap.id : M →ₗ[A] M) := by
        rw [Submodule.comap_id]
        exact smulRange_pow_succ_le a k
      set g : (M ⧸ qk1) →ₗ[A] (M ⧸ qk) := qk1.mapQ qk LinearMap.id hg_wd
      have hg_apply : ∀ m : M, g (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by
        intro m
        rfl
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        induction x using Submodule.Quotient.induction_on with
        | H m =>
          rw [LinearMap.mem_ker, hf_apply, Submodule.Quotient.mk_eq_zero] at hx
          obtain ⟨y, hy⟩ := (mem_smulRange_iff _).mp hx
          rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
          have h0 : a ^ k • (m - a • y) = 0 := by
            rw [smul_sub, ← hy, ← mul_smul, ← pow_succ, sub_self]
          have := pow_smul_injective hinj k _ h0
          rw [sub_eq_zero] at this
          rw [this]
          exact smul_mem_smulRange a y
      have hg_surj : Function.Surjective g := by
        intro x
        induction x using Submodule.Quotient.induction_on with
        | H m => exact ⟨Submodule.Quotient.mk m, hg_apply m⟩
      have hexact : Function.Exact f g := by
        intro x
        induction x using Submodule.Quotient.induction_on with
        | H m =>
          rw [hg_apply, Submodule.Quotient.mk_eq_zero]
          constructor
          · intro hm
            obtain ⟨y, rfl⟩ := (mem_smulRange_iff _).mp hm
            exact ⟨Submodule.Quotient.mk y, hf_apply y⟩
          · rintro ⟨z, hz⟩
            induction z using Submodule.Quotient.induction_on with
            | H y =>
              rw [hf_apply, Submodule.Quotient.eq] at hz
              have h1 : a ^ k • y - m ∈ qk := smulRange_pow_succ_le a k hz
              have h2 : a ^ k • y ∈ qk := smul_mem_smulRange _ y
              have := qk.sub_mem h2 h1
              rwa [sub_sub_cancel] at this
      rw [Module.length_eq_add_of_exact f g hf_inj hg_surj hexact, ih, Nat.cast_succ, add_mul,
        one_mul, add_comm]

theorem length_quot_le {M : Type*} [AddCommGroup M] [Module A M] (E : Submodule A M) (b : A) :
    Module.length A (M ⧸ smulRange b M) ≤
      Module.length A (E ⧸ smulRange b E) + Module.length A (M ⧸ E) := by
  set q : Submodule A M := smulRange b M
  set N' : Submodule A (M ⧸ q) := E.map q.mkQ
  have hsplit : Module.length A (M ⧸ q) = Module.length A N' + Module.length A ((M ⧸ q) ⧸ N') :=
    Module.length_eq_add_of_exact N'.subtype N'.mkQ (Submodule.injective_subtype N')
        (Submodule.mkQ_surjective N')
      (LinearMap.exact_subtype_mkQ N')
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have hcod : ∀ e : E, (q.mkQ ∘ₗ E.subtype) e ∈ N' := fun e => ⟨e, e.2, rfl⟩
    set g₀ : E →ₗ[A] N' := LinearMap.codRestrict N' (q.mkQ ∘ₗ E.subtype) hcod
    have hwd : smulRange b E ≤ LinearMap.ker g₀ := by
      rintro x hx
      obtain ⟨y, rfl⟩ := (mem_smulRange_iff x).mp hx
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change (q.mkQ ∘ₗ E.subtype) (b • y) = 0
      rw [LinearMap.comp_apply, map_smul, Submodule.subtype_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact smul_mem_smulRange b (y : M)
    refine Module.length_le_of_surjective ((smulRange b E).liftQ g₀ hwd) ?_
    rintro ⟨x, hx⟩
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨Submodule.Quotient.mk ⟨e, he⟩, rfl⟩
  · have hwd : E ≤ LinearMap.ker (N'.mkQ ∘ₗ q.mkQ) := by
      intro e he
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨e, he, rfl⟩
    refine Module.length_le_of_surjective (E.liftQ (N'.mkQ ∘ₗ q.mkQ) hwd) ?_
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      induction y using Submodule.Quotient.induction_on with
      | H m => exact ⟨Submodule.Quotient.mk m, rfl⟩

theorem length_quot_smulRange_eq_of_equiv {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (a : A) :
    Module.length A (M ⧸ smulRange a M) = Module.length A (N ⧸ smulRange a N) := by
  refine (Submodule.Quotient.equiv (smulRange a M) (smulRange a N) e ?_).length_eq
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (mem_smulRange_iff x).mp hx
    exact (mem_smulRange_iff _).mpr ⟨e y, (e.map_smul a y).symm⟩
  · rintro x hx
    obtain ⟨y, rfl⟩ := (mem_smulRange_iff x).mp hx
    exact ⟨a • e.symm y, smul_mem_smulRange a _,
      (e.map_smul a (e.symm y)).trans
        (congrArg (fun z : N => a • z) (e.apply_symm_apply y))⟩

end Filtration

section Core

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]

theorem length_quot_le_of_fg {P : Type*} [AddCommGroup P] [Module A P]
    (htf : ∀ a : A, a ≠ 0 → ∀ p : P, a • p = 0 → p = 0)
    (E : Submodule A P) (hEd : ∀ p : P, ∃ d : A, d ≠ 0 ∧ d • p ∈ E)
    {a : A} (ha : a ≠ 0) (M₁ : Submodule A P) (hM₁ : M₁.FG) (hEM₁ : E ≤ M₁) :
    Module.length A (M₁ ⧸ smulRange a M₁) ≤ Module.length A (E ⧸ smulRange a E) := by
  classical
  set E' : Submodule A M₁ := E.comap M₁.subtype
  have eE : E' ≃ₗ[A] E := Submodule.comapSubtypeEquivOfLe hEM₁
  let _ : Module.Finite A M₁ := Module.Finite.iff_fg.mpr hM₁
  obtain ⟨s, hs⟩ := hM₁
  have hgen : ∀ g : P, ∃ d : A, d ≠ 0 ∧ d • g ∈ E := hEd
  choose dg hdg0 hdgE using hgen
  set d : A := ∏ g ∈ s, dg g with hd_def
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hdg0 g
  have hdmem : ∀ m ∈ M₁, d • m ∈ E := by
    intro m hm
    rw [← hs] at hm
    induction hm using Submodule.span_induction with
    | mem g hg =>
        have : d = (∏ g' ∈ s.erase g, dg g') * dg g := by
          rw [hd_def, ← Finset.prod_erase_mul _ _ hg]
        rw [this, mul_smul]
        exact E.smul_mem _ (hdgE g)
    | zero => rw [smul_zero]; exact E.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact E.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact E.smul_mem c hx
  have hc : Module.length A (M₁ ⧸ E') ≠ ⊤ := by
    apply length_ne_top_of_isTorsionBy hd0
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      change (M₁.subtype (d • m)) ∈ E
      rw [map_smul]
      exact hdmem _ m.2
  let _ : Module.Finite A E := Module.Finite.of_injective eE.symm.toLinearMap eE.symm.injective
  have hy : Module.length A (E ⧸ smulRange a E) ≠ ⊤ := by
    apply length_ne_top_of_isTorsionBy ha
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H e =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact smul_mem_smulRange a e
  have hinjM : ∀ m : M₁, a • m = 0 → m = 0 := by
    intro m hm
    apply Subtype.ext
    exact htf a ha m (by exact_mod_cast congrArg Subtype.val hm)
  have hinjE : ∀ e : E', a • e = 0 → e = 0 := by
    intro e he
    apply Subtype.ext
    exact hinjM e (by exact_mod_cast congrArg Subtype.val he)
  refine le_of_forall_mul_le hy hc fun k => ?_
  have hak : a ^ k ≠ 0 := pow_ne_zero k ha
  calc (k : ℕ∞) * Module.length A (M₁ ⧸ smulRange a M₁)
        = Module.length A (M₁ ⧸ smulRange (a ^ k) M₁) := (length_quot_pow a hinjM k).symm
    _ ≤ Module.length A (E' ⧸ smulRange (a ^ k) E') + Module.length A (M₁ ⧸ E') :=
      length_quot_le E' (a ^ k)
    _ = (k : ℕ∞) * Module.length A (E' ⧸ smulRange a E') + Module.length A (M₁ ⧸ E') := by
          rw [length_quot_pow a hinjE k]
    _ = (k : ℕ∞) * Module.length A (E ⧸ smulRange a E) + Module.length A (M₁ ⧸ E') := by
          rw [length_quot_smulRange_eq_of_equiv eE a]

theorem length_le_of_fg_quot {P : Type*} [AddCommGroup P] [Module A P]
    (htf : ∀ a : A, a ≠ 0 → ∀ p : P, a • p = 0 → p = 0)
    (E : Submodule A P) (hE : E.FG) (hEd : ∀ p : P, ∃ d : A, d ≠ 0 ∧ d • p ∈ E)
    {a : A} (ha : a ≠ 0) (N' : Submodule A (P ⧸ smulRange a P)) (hN' : N'.FG) :
    Module.length A N' ≤ Module.length A (E ⧸ smulRange a E) := by
  classical
  obtain ⟨s, hs⟩ := hN'
  have hlift : ∀ x : P ⧸ smulRange a P, ∃ p : P, Submodule.Quotient.mk p = x :=
    fun x => Submodule.mkQ_surjective (smulRange a P) x
  choose lift hlift using hlift
  set M₁ : Submodule A P := E ⊔ Submodule.span A (lift '' (s : Set (P ⧸ smulRange a P)))
  have hM₁fg : M₁.FG := hE.sup (Submodule.fg_span ((s.finite_toSet).image lift))
  have hEM₁ : E ≤ M₁ := le_sup_left
  have hN'le : N' ≤ M₁.map (smulRange a P).mkQ := by
    rw [← hs, Submodule.span_le]
    intro x hx
    refine ⟨lift x, ?_, hlift x⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hcod : ∀ m : M₁, ((smulRange a P).mkQ ∘ₗ M₁.subtype) m ∈ M₁.map (smulRange a P).mkQ :=
    fun m => ⟨m, m.2, rfl⟩
  set g₀ : M₁ →ₗ[A] (M₁.map (smulRange a P).mkQ) :=
    LinearMap.codRestrict (M₁.map (smulRange a P).mkQ) ((smulRange a P).mkQ ∘ₗ M₁.subtype) hcod
  have hwd : smulRange a M₁ ≤ LinearMap.ker g₀ := by
    rintro x hx
    obtain ⟨y, rfl⟩ := (mem_smulRange_iff x).mp hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change ((smulRange a P).mkQ ∘ₗ M₁.subtype) (a • y) = 0
    rw [LinearMap.comp_apply, map_smul, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact smul_mem_smulRange a (y : P)
  have hsurj : Function.Surjective ((smulRange a M₁).liftQ g₀ hwd) := by
    rintro ⟨x, hx⟩
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨Submodule.Quotient.mk ⟨m, hm⟩, rfl⟩
  calc Module.length A N'
        ≤ Module.length A (M₁.map (smulRange a P).mkQ) :=
          Module.length_le_of_injective (Submodule.inclusion hN'le)
            (Submodule.inclusion_injective hN'le)
    _ ≤ Module.length A (M₁ ⧸ smulRange a M₁) := Module.length_le_of_surjective _ hsurj
    _ ≤ Module.length A (E ⧸ smulRange a E) := length_quot_le_of_fg htf E hEd ha M₁ hM₁fg hEM₁
omit [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A] in
theorem length_ne_top_of_forall_fg_le {Q : Type*} [AddCommGroup Q] [Module A Q] {y : ℕ∞}
    (hy : y ≠ ⊤)
    (h : ∀ N : Submodule A Q, N.FG → Module.length A N ≤ y) : Module.length A Q ≠ ⊤ := by
  classical
  set S : Set ℕ := {n : ℕ | ∃ N : Submodule A Q, N.FG ∧ Module.length A N = n} with hS
  have hS0 : (0 : ℕ) ∈ S := ⟨⊥, Submodule.fg_bot, by rw [Module.length_bot]; rfl⟩
  have hSne : S.Nonempty := ⟨0, hS0⟩
  have hbdd : BddAbove S := by
    refine ⟨y.toNat, ?_⟩
    rintro n ⟨N, hN, hn⟩
    have h1 : (n : ℕ∞) ≤ y := hn ▸ h N hN
    rw [← ENat.natCast_toNat hy] at h1
    exact_mod_cast h1
  obtain ⟨N₀, hN₀fg, hN₀⟩ := Nat.sSup_mem hSne hbdd
  set m : ℕ := sSup S
  have hmax : ∀ N : Submodule A Q, N.FG → Module.length A N ≤ m := by
    intro N hN
    have hne : Module.length A N ≠ ⊤ := ne_top_of_le_ne_top hy (h N hN)
    have hmem : (Module.length A N).toNat ∈ S := ⟨N, hN, (ENat.natCast_toNat hne).symm⟩
    have := le_csSup hbdd hmem
    rw [← ENat.natCast_toNat hne]
    exact_mod_cast this
  have htop : N₀ = ⊤ := by
    rw [eq_top_iff]
    intro q _
    by_contra hq
    set N₁ : Submodule A Q := N₀ ⊔ Submodule.span A {q}
    have hN₁fg : N₁.FG := hN₀fg.sup (Submodule.fg_span (Set.finite_singleton q))
    have h01 : N₀ ≤ N₁ := le_sup_left
    have hlen1 : Module.length A N₁ = m := by
      apply le_antisymm (hmax N₁ hN₁fg)
      rw [← hN₀]
      exact Module.length_le_of_injective (Submodule.inclusion h01)
        (Submodule.inclusion_injective h01)
    have hfl : IsFiniteLength A N₁ := by
      rw [← Module.length_ne_top_iff, hlen1]
      exact ENat.natCast_ne_top m
    obtain ⟨hnoeth, hart⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfl
    set N₀' : Submodule A N₁ := N₀.comap N₁.subtype
    have hne : N₀' ≠ ⊤ := by
      intro h'
      have hq1 : q ∈ N₁ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)
      have : (⟨q, hq1⟩ : N₁) ∈ N₀' := by rw [h']; trivial
      exact hq this
    have hlt := Submodule.length_lt (R := A) (M := N₁) hne
    rw [(Submodule.comapSubtypeEquivOfLe h01).length_eq, hN₀, hlen1] at hlt
    exact lt_irrefl _ hlt
  rw [← Submodule.topEquiv.length_eq, ← htop, hN₀]
  exact ENat.natCast_ne_top m

theorem core {P : Type*} [AddCommGroup P] [Module A P]
    (htf : ∀ a : A, a ≠ 0 → ∀ p : P, a • p = 0 → p = 0)
    (E : Submodule A P) (hE : E.FG) (hEd : ∀ p : P, ∃ d : A, d ≠ 0 ∧ d • p ∈ E)
    {a : A} (ha : a ≠ 0) :
    Module.length A (P ⧸ smulRange a P) ≠ ⊤ := by
  let _ : Module.Finite A E := Module.Finite.iff_fg.mpr hE
  have hy : Module.length A (E ⧸ smulRange a E) ≠ ⊤ := by
    apply length_ne_top_of_isTorsionBy ha
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H e =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact smul_mem_smulRange a e
  exact length_ne_top_of_forall_fg_le hy fun N hN => length_le_of_fg_quot htf E hE hEd ha N hN

end Core

section Lattice

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem exists_smul_mem_span {V : Type*} [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower A K V]
    (S : Set V) {x : V} (hx : x ∈ Submodule.span K S) :
    ∃ d : A, d ≠ 0 ∧ d • x ∈ Submodule.span A S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
      obtain ⟨d₁, hd₁, h₁⟩ := hx
      obtain ⟨d₂, hd₂, h₂⟩ := hy
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [smul_add, mul_comm d₁ d₂, mul_smul, mul_comm d₂ d₁, mul_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  | smul c x _ hx =>
      obtain ⟨d, hd, h⟩ := hx
      obtain ⟨n, m, hm, rfl⟩ := IsFractionRing.div_surjective (A := A) c
      have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
      have hmK : algebraMap A K m ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm
      refine ⟨m * d, mul_ne_zero hm0 hd, ?_⟩
      have : (m * d) • ((algebraMap A K n / algebraMap A K m) • x) = n • (d • x) := by
        rw [← IsScalarTower.algebraMap_smul K (m * d), smul_smul, map_mul, mul_assoc,
          mul_comm (algebraMap A K d),
          ← mul_assoc, mul_div_cancel₀ _ hmK, ← map_mul, IsScalarTower.algebraMap_smul, mul_smul]
      rw [this]
      exact Submodule.smul_mem _ _ h

theorem exists_lattice {V P : Type*} [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower A K V]
    [FiniteDimensional K V] [AddCommGroup P] [Module A P]
    (f : P →ₗ[A] V) (hf : Function.Injective f) :
    ∃ E : Submodule A P, E.FG ∧ ∀ p : P, ∃ d : A, d ≠ 0 ∧ d • p ∈ E := by
  classical
  set W : Submodule K V := Submodule.span K (Set.range f)
  let b := Module.finBasis K W
  have h1 : ∀ i, ∃ p : P, ∃ d : A, d ≠ 0 ∧ f p = d • ((b i : W) : V) := by
    intro i
    obtain ⟨d, hd, hmem⟩ := exists_smul_mem_span (A := A) (K := K) (Set.range f) (b i).2
    have hrange : Submodule.span A (Set.range f) = LinearMap.range f := by
      rw [← LinearMap.coe_range, Submodule.span_eq]
    rw [hrange] at hmem
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, d, hd, hp⟩
  choose p d hd hp using h1
  refine ⟨Submodule.span A (Set.range p), Submodule.fg_span (Set.finite_range p), fun x => ?_⟩
  have hW : W ≤ Submodule.span K (Set.range fun i => f (p i)) := by
    have hb : ∀ i, ((b i : W) : V) ∈ Submodule.span K (Set.range fun i => f (p i)) := by
      intro i
      have : ((b i : W) : V) = (algebraMap A K (d i))⁻¹ • f (p i) := by
        rw [hp i, ← IsScalarTower.algebraMap_smul K (d i), smul_smul,
          inv_mul_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero (hd i))), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro w hw
    have hw' : (⟨w, hw⟩ : W) ∈ Submodule.span K (Set.range b) := b.mem_span _
    have hwmap : W.subtype ⟨w, hw⟩ ∈ (Submodule.span K (Set.range b)).map W.subtype :=
      Submodule.mem_map_of_mem hw'
    have hmap : (Submodule.span K (Set.range b)).map W.subtype ≤
        Submodule.span K (Set.range fun i => f (p i)) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hb i
    exact hmap hwmap
  have hx : f x ∈ Submodule.span K (Set.range fun i => f (p i)) :=
    hW (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨d', hd', hmem'⟩ := exists_smul_mem_span (A := A) (K := K) _ hx
  have hspan : Submodule.span A (Set.range fun i => f (p i)) =
      (Submodule.span A (Set.range p)).map f := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hspan] at hmem'
  obtain ⟨e, he, hfe⟩ := hmem'
  refine ⟨d', hd', ?_⟩
  have : f (d' • x) = f e := by rw [map_smul, hfe]
  rw [hf this]
  exact he

end Lattice

section Main

theorem main {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (B : Subalgebra A L) :
    IsNoetherianRing B ∧ Ring.DimensionLEOne B ∧
      ∀ J : Ideal B, J ≠ ⊥ → IsFiniteLength A (B ⧸ J) := by
  classical
  let _ : Ring.DimensionLEOne A :=
    ⟨fun {p} hp hP => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance p hp hP⟩
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp hAK
  have hAB : Function.Injective (algebraMap A B) := by
    intro x y hxy
    apply hAL
    have := congrArg (fun b : B => (b : L)) hxy
    simpa using this
  have htf : ∀ a : A, a ≠ 0 → ∀ b : B, a • b = 0 → b = 0 := by
    intro a ha b hb
    rw [Algebra.smul_def] at hb
    exact (mul_eq_zero.mp hb).resolve_left ((map_ne_zero_iff _ hAB).mpr ha)
  obtain ⟨E, hEfg, hEd⟩ := exists_lattice (A := A) (K := K) (V := L) (B.val.toLinearMap)
    (fun x y h => Subtype.ext h)
  have hcore : ∀ a : A, a ≠ 0 → Module.length A (B ⧸ smulRange a B) ≠ ⊤ :=
    fun a ha => core htf E hEfg hEd ha
  have halgL : Algebra.IsAlgebraic A L := by
    let _ : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
    let _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    exact Algebra.IsAlgebraic.trans A K L
  have hJ : ∀ J : Ideal B, J ≠ ⊥ → ∃ a : A, a ≠ 0 ∧ algebraMap A B a ∈ J := by
    intro J hJne
    obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJne
    have hb : IsAlgebraic A b :=
      (isAlgebraic_algHom_iff B.val (fun x y h => Subtype.ext h)).mp (halgL.isAlgebraic (b : L))
    have hne := Ideal.under_ne_bot_of_algebraic_mem hb0 hbJ hb
    obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨a, ha0, haJ⟩
  have h3 : ∀ J : Ideal B, J ≠ ⊥ → IsFiniteLength A (B ⧸ J) := by
    intro J hJne
    obtain ⟨a, ha, haJ⟩ := hJ J hJne
    have hle : smulRange a B ≤ (J.restrictScalars A).comap (LinearMap.id : B →ₗ[A] B) := by
      rintro x hx
      obtain ⟨b, rfl⟩ := (mem_smulRange_iff x).mp hx
      change a • b ∈ J
      rw [Algebra.smul_def]
      exact J.mul_mem_right _ haJ
    set φ : (B ⧸ smulRange a B) →ₗ[A] (B ⧸ J) :=
      (Submodule.Quotient.restrictScalarsEquiv A J).toLinearMap ∘ₗ
        (smulRange a B).mapQ (J.restrictScalars A) LinearMap.id hle
    have hφ : Function.Surjective φ := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H b => exact ⟨Submodule.Quotient.mk b, rfl⟩
    rw [← Module.length_ne_top_iff]
    exact ne_top_of_le_ne_top (hcore a ha) (Module.length_le_of_surjective φ hφ)
  have hI : ∀ {a : A}, a ≠ 0 → (Ideal.span {algebraMap A B a} : Ideal B) ≠ ⊥ := by
    intro a ha h
    rw [Ideal.span_singleton_eq_bot] at h
    exact (map_ne_zero_iff _ hAB).mpr ha h
  refine ⟨?_, ?_, h3⟩
  · rw [isNoetherianRing_iff, isNoetherian_def]
    intro J
    by_cases hJ0 : J = ⊥
    · rw [hJ0]; exact Submodule.fg_bot
    obtain ⟨a, ha, haJ⟩ := hJ J hJ0
    set I : Ideal B := Ideal.span {algebraMap A B a}
    have hIJ : I ≤ J := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact haJ
    let _ : IsNoetherian A (B ⧸ I) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (h3 I (hI ha))).1
    let _ : IsNoetherian B (B ⧸ I) := isNoetherian_of_tower A inferInstance
    apply Submodule.fg_of_fg_map_of_fg_inf_ker I.mkQ
    · exact IsNoetherian.noetherian _
    · rw [Submodule.ker_mkQ, inf_eq_right.mpr hIJ]
      exact ⟨{algebraMap A B a}, by simp [I]⟩
  · refine ⟨fun {p} hp0 hp => ?_⟩
    obtain ⟨a, ha, hap⟩ := hJ p hp0
    set I : Ideal B := Ideal.span {algebraMap A B a}
    have hIp : I ≤ p := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hap
    let _ : IsArtinian A (B ⧸ I) := (isFiniteLength_iff_isNoetherian_isArtinian.mp (h3 I (hI ha))).2
    let _ : IsArtinianRing (B ⧸ I) := isArtinian_of_tower A inferInstance
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ p := by
      rw [Ideal.mk_ker]
      exact hIp
    let _ : (p.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hmax : (p.map (Ideal.Quotient.mk I)).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
    have hcomap := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
      (K := p.map (Ideal.Quotient.mk I))
    have heq : (p.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
      rw [← RingHom.ker_eq_comap_bot]
      exact hker
    rwa [heq] at hcomap

end Main

end KrullAkizukiLa

end Subalgebra_isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Foundations
open AlgebraicCurves.Foundations.CommutativeAlgebra
open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Subalgebra_isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite
theorem Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite
    {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (B : Subalgebra A L) :
    IsNoetherianRing B ∧ Ring.DimensionLEOne B ∧
      ∀ J : Ideal B, J ≠ ⊥ → IsFiniteLength A (B ⧸ J) :=
  KrullAkizukiLa.main (K := K) B
end

end Src_DotTwoTamePort097
