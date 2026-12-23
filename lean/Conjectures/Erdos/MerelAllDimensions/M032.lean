import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M031

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Curve.Differential.Expansion
section
open WithZero
open scoped LaurentSeries PowerSeries
noncomputable section
section
namespace Curve.Place
end Curve.Place
open Curve Curve.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] (P : Place k K)
structure Curve.Place.IsExpansionAlong (t : K) (j : K →ₐ[k] k⸨X⸩) : Prop where
  valuation_map (f : K) : Valued.v (j f) = P.1 f
  startsWith : (j t).StartsWith 1 1
namespace Curve.Place.IsExpansionAlong
open LaurentSeries
variable {P} {t f : K} {j : K →ₐ[k] k⸨X⸩} (hj : P.IsExpansionAlong t j)
include hj
theorem order_map (f : K) : (j f).order = P.ord f := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  · simp [ord, Valuation.ord, ← hj.valuation_map, valuation_eq_exp_neg_order, ne]
theorem ord_eq : P.ord t = 1 :=
  (hj.order_map t).symm.trans (hj.startsWith.order_eq one_ne_zero)
theorem valuation_le_exp_iff_le_orderTop {N : ℤ} : P.1 f ≤ exp N ↔ (-N : ℤ) ≤ (j f).orderTop := by
  rw [le_orderTop_iff_valuation_le, neg_neg, hj.valuation_map]
theorem valuation_lt_exp_iff {N : ℤ} : P.1 f < exp N ↔ (-N + 1 : ℤ) ≤ (j f).orderTop := by
  rw [neg_add_eq_sub, ← neg_sub, ← hj.valuation_le_exp_iff_le_orderTop, lt_exp_iff_le_exp_sub_one]
theorem mem_ring_iff : f ∈ P.ring ↔ 0 ≤ (j f).orderTop := hj.valuation_le_exp_iff_le_orderTop
theorem coeff_eq_zero_of_neg (regular : f ∈ P.ring) {m : ℤ} (hm : m < 0) : (j f).coeff m = 0 :=
  le_orderTop_iff.1 (hj.mem_ring_iff.1 regular) m hm
theorem exists_zero_le_orderTop_sub {V : Submodule k K} (pole : ∀ n > 0, t⁻¹ ^ n ∈ V) (ξ : k⸨X⸩) :
    ∃ e ∈ V, 0 ≤ (ξ - j e).orderTop := by
  obtain ⟨e, mem, zero⟩ := exists_coeff_sub_eq_zero (Γ := .Ioi 0) V ξ
    (fun n hn ↦ ⟨_, pole n hn, by simpa using (hj.startsWith.inv one_ne_zero).pow n⟩)
    (by simp)
  refine ⟨e, mem, le_orderTop_iff.2 fun m hm ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Int.exists_eq_neg_ofNat hm.le
  exact zero i (by simpa using hm)
theorem startsWith_iff {m : ℤ} {c : k} : StartsWith (j f) m c ↔ P ∈ fibre k (f / t ^ m) c := by
  have monomial : StartsWith (j (t ^ m * algebraMap k K c)) m c := by
    simpa [mul_comm, smul_eq_algebraMap_mul] using (hj.startsWith.zpow m).smul c
  have size : P.1 (t ^ m) = exp (-m) := by
    simp [P.valuation_eq_exp_neg_one_of_ord_eq_one hj.ord_eq, ← exp_zsmul]
  calc _ ↔ P.1 (f - t ^ m * algebraMap k K c) < exp (-m) := by
        rw [hj.valuation_lt_exp_iff, map_sub, neg_neg, monomial.le_orderTop_sub_iff]
    _ ↔ _ := by
        rw [mem_fibre, div_sub' (P.ne_zero_of_valuation_eq size), map_div₀, size,
          div_lt_one₀ exp_pos]
theorem deg_eq_one : P.deg = 1 := by
  refine P.deg_eq_one_iff.2 fun f hf ↦ ⟨(j f).coeff 0, ?_⟩
  simpa using (hj.startsWith_iff (m := 0)).1 ⟨hj.mem_ring_iff.1 hf, rfl⟩
end Curve.Place.IsExpansionAlong
theorem Curve.Place.exists_isExpansionAlong_of_startsWith {t : K} {j : K →ₐ[k] k⸨X⸩}
    (start : (j t).StartsWith 1 1) : ∃ P : Place k K, P.IsExpansionAlong t j := by
  let v : Valuation K ℤᵐ⁰ := Valued.v.comap j.toRingHom
  have v_t : v t = exp (-1) := by
    simp [v, LaurentSeries.valuation_eq_exp_neg_order, start.ne_zero, start.order_eq]
  have v_surjective (γ : ℤᵐ⁰) : ∃ f, v f = γ :=
    γ.expRecOn ⟨0, map_zero v⟩ fun n ↦ ⟨t ^ (-n), by simp [v_t, ← exp_zsmul]⟩
  have v_const (a : k) (ha : a ≠ 0) : v (algebraMap k K a) = 1 := by
    simp [v, LaurentSeries.valuation_eq_exp_neg_order, ha, LaurentSeries.algebraMap_apply]
  exact ⟨⟨v, v_surjective, v_const⟩, fun _ ↦ rfl, start⟩
theorem Curve.Place.isExpansionAlong_of_zero_le_orderTop {t : K} {j : K →ₐ[k] k⸨X⸩}
    (start : (j t).StartsWith 1 1) (hj : ∀ f ∈ P.ring, 0 ≤ (j f).orderTop) :
    P.IsExpansionAlong t j := by
  obtain ⟨Q, hQ⟩ := exists_isExpansionAlong_of_startsWith start
  rwa [show P = Q from eq_of_ring_le fun f hf ↦ hQ.mem_ring_iff.2 (hj f hf)]
section Uniformizer
variable [IsFunctionField k K] [PerfectField k]
theorem Curve.Place.exists_algHom_laurentSeries {k' : Type*} [Field k'] [Algebra k k']
    (x : P.ResidueField →ₐ[k] k') {u : K} (hu : P.ord u = 1) :
    ∃ j : K →ₐ[k] k'⸨X⸩, j u = HahnSeries.single 1 1 ∧ ∀ f ∈ P.ring, 0 ≤ (j f).orderTop := by
  lift u to P.ring using P.mem_ring_of_ord_eq_one hu
  have vanishes : IsLocalRing.residue _ u = 0 :=
    (P.residue_eq_zero_iff u).2 (P.valuation_lt_one_of_ord_pos hu.ge)
  obtain ⟨τ, τ_u⟩ : ∃ τ : P.ring →ₐ[k] k'⟦X⟧, τ u = PowerSeries.X := by
    have etale : (MvPolynomial.aeval (R := k) fun _ : Unit ↦ u).toRingHom.FormallyEtale :=
      (P.isLocalCoordinates hu).formallyEtale
    obtain ⟨τ, taylor, -⟩ :=
      etale.formallySmooth.exists_taylor_expansion (x.comp (IsScalarTower.toAlgHom k _ _))
    exact ⟨τ, by simpa [vanishes] using! taylor ()⟩
  have τ_injective : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot τ).2 <| by
    by_contra ne
    have maximal := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime τ).isMaximal ne)
    simp [← maximal, τ_u, PowerSeries.X_ne_zero] at vanishes
  obtain ⟨j, hj⟩ : ∃ j : K →ₐ[k] k'⸨X⸩, ∀ f : P.ring, j f = (τ f : k'⟦X⟧) := by
    let ι : k'⟦X⟧ →ₐ[k] k'⸨X⸩ := ⟨HahnSeries.ofPowerSeries ℤ k', fun _ ↦ rfl⟩
    have injective : Function.Injective (ι.comp τ) :=
      HahnSeries.ofPowerSeries_injective.comp τ_injective
    exact ⟨IsFractionRing.liftAlgHom injective, fun f ↦ IsFractionRing.lift_algebraMap injective f⟩
  exact ⟨j, by rw [hj, τ_u, HahnSeries.ofPowerSeries_X],
    fun f hf ↦ hj ⟨f, hf⟩ ▸ LaurentSeries.zero_le_orderTop_coe _⟩
theorem Curve.Place.exists_isExpansionAlong (hP : P.deg = 1) {u : K} (hu : P.ord u = 1) :
    ∃ j : K →ₐ[k] k⸨X⸩, j u = HahnSeries.single 1 1 ∧ P.IsExpansionAlong u j := by
  let x : k ≃ₐ[k] P.ResidueField :=
    .ofBijective (Algebra.ofId ..) (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hP)
  obtain ⟨j, j_u, regular⟩ := P.exists_algHom_laurentSeries x.symm.toAlgHom hu
  exact ⟨j, j_u,
    P.isExpansionAlong_of_zero_le_orderTop (j_u ▸ LaurentSeries.startsWith_single 1 1) regular⟩
def Curve.Place.expansion (hP : P.deg = 1) {u : K} (hu : P.ord u = 1) : K →ₐ[k] k⸨X⸩ :=
  (P.exists_isExpansionAlong hP hu).choose
variable {P} {u : K}
theorem Curve.Place.expansion_self (hP : P.deg = 1) (hu : P.ord u = 1) :
    P.expansion hP hu u = HahnSeries.single 1 1 :=
  (P.exists_isExpansionAlong hP hu).choose_spec.1
theorem Curve.Place.isExpansionAlong_expansion (hP : P.deg = 1) (hu : P.ord u = 1) :
    P.IsExpansionAlong u (P.expansion hP hu) :=
  (P.exists_isExpansionAlong hP hu).choose_spec.2
end Uniformizer
variable {P}
def Curve.expandForm (j : K →ₐ[k] k⸨X⸩) : Ω[K⁄k] →ₛₗ[(j : K →+* k⸨X⸩)] k⸨X⸩ :=
  let := j.toAlgebra
  have : IsScalarTower k K k⸨X⸩ := .of_algebraMap_smul fun a y ↦
    show j (algebraMap k K a) * y = a • y by rw [j.commutes, LaurentSeries.smul_eq_algebraMap_mul]
  let d := (LaurentSeries.derivation (R := k)).compAlgebraMap K
  ⟨_, d.liftKaehlerDifferential.map_smul⟩
@[simp]
theorem Curve.expandForm_diff (j : K →ₐ[k] k⸨X⸩) (f : K) :
    expandForm j (diff k f) = LaurentSeries.derivative k (j f) := by
  simp [expandForm, diff]
  rfl
def Curve.formCoeff (j : K →ₐ[k] k⸨X⸩) (m : ℕ) : Module.Dual k Ω[K⁄k] :=
  IsLinearMap.mk' (fun ω ↦ (expandForm j ω).coeff (m - 1)) ⟨by simp, fun a ω ↦ by
    simp [← algebraMap_smul K a ω, ← LaurentSeries.smul_eq_algebraMap_mul, -algebraMap_smul]⟩
variable [IsFunctionField k K]
theorem Curve.map_derivation_mul_derivative (j : K →ₐ[k] k⸨X⸩) (f : K) {g : K}
    (hg : diff k g ≠ 0) :
    j (derivation k g f) * LaurentSeries.derivative k (j g) = LaurentSeries.derivative k (j f) := by
  simpa using congrArg (expandForm j) (derivation_smul_diff hg f)
end
end
end

-- Lib.Complex.Germ.Place
section
open LaurentSeries WithZero
noncomputable section
namespace meromorphicGerms
variable {φ : meromorphicGerms}
def place : Curve.Place ℂ meromorphicGerms :=
  (Curve.Place.exists_isExpansionAlong_of_startsWith (t := param) (j := meromorphicGerms.val)
    (startsWith_single 1 1)).choose
theorem isExpansionAlong_val : place.IsExpansionAlong param meromorphicGerms.val :=
  Exists.choose_spec (p := (Curve.Place.IsExpansionAlong · param meromorphicGerms.val)) _
@[simp] theorem ord_param : place.ord param = 1 := isExpansionAlong_val.ord_eq
@[simp] theorem place_param : place.1 param = exp (-1) :=
  place.valuation_eq_exp_neg_one_of_ord_eq_one ord_param
abbrev holomorphic : ValuationSubring meromorphicGerms := place.ring
theorem mem_holomorphic_iff : φ ∈ holomorphic ↔ 0 ≤ φ.val.orderTop :=
  isExpansionAlong_val.valuation_le_exp_iff_le_orderTop
end meromorphicGerms
end
end

-- Lib.Complex.Germ.Ultrapower
section
open Filter IsLocalRing Topology Ultrafilter.Ultraproduct
noncomputable section
namespace Ultrafilter
variable {κ : Type} (𝒰 : Ultrafilter κ) {a : κ → ℂ} {c : ℂ}
variable {𝒰} in
theorem classOf_mem_finiteNumbers : 𝒰.classOf a ∈ 𝒰.finiteNumbers ↔ ∃ c, Tendsto a 𝒰 (𝓝 c) :=
  classOf_mem_finiteNumbers_iff_norm_le.trans ⟨fun ⟨_, le⟩ ↦ ⟨_, 𝒰.tendsto_limUnder_of_norm_le le⟩,
    fun ⟨_, lim⟩ ↦ lim.norm.isBoundedUnder_le⟩
def toResidueField : ℂ →+* ResidueField (𝒰.finiteNumbers (K := fun _ ↦ ℂ)) :=
  (residue _).comp <| (𝒰.classOf.comp (Pi.constRingHom κ ℂ)).codRestrict _ fun c ↦
    classOf_mem_finiteNumbers.2 ⟨c, tendsto_const_nhds⟩
variable {𝒰}
theorem classOf_notMem_finiteNumbers :
    𝒰.classOf a ∉ 𝒰.finiteNumbers ↔ Tendsto a 𝒰 (Bornology.cobounded ℂ) := by
  simp [classOf_mem_finiteNumbers_iff_norm_le, ← tendsto_norm_atTop_iff_cobounded,
    atTop_basis_Ioi.tendsto_right_iff]
theorem valuation_classOf_lt_one_iff :
    𝒰.finiteNumbers.valuation (𝒰.classOf a) < 1 ↔ Tendsto a 𝒰 (𝓝 0) :=
  calc _ ↔ (∀ᶠ i in 𝒰, a i = 0) ∨ Tendsto a⁻¹ 𝒰 (Bornology.cobounded ℂ) := by
        rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
          classOf_eq_zero_iff, ← classOf_inv, classOf_notMem_finiteNumbers]
    _ ↔ Tendsto a 𝒰 (pure 0) ∨ Tendsto a 𝒰 (𝓝[≠] 0) :=
        or_congr tendsto_pure.symm ⟨fun lim ↦ inv_inv a ▸ tendsto_inv₀_cobounded'.comp lim,
          tendsto_inv₀_nhdsNE_zero.comp⟩
    _ ↔ Tendsto a 𝒰 (pure 0 ⊔ 𝓝[≠] 0) := (𝒰.map a).le_sup_iff.symm
    _ ↔ _ := by rw [pure_sup_nhdsNE]
theorem residue_eq_iff {b : 𝒰.finiteNumbers (K := fun _ ↦ ℂ)} (eq : b = 𝒰.classOf a) :
    residue _ b = 𝒰.toResidueField c ↔ Tendsto a 𝒰 (𝓝 c) := by
  rw [toResidueField, RingHom.comp_apply, ValuationSubring.residue_eq_iff_valuation_sub_lt_one, eq,
    ← tendsto_sub_nhds_zero_iff]
  exact valuation_classOf_lt_one_iff
theorem toResidueField_bijective : Function.Bijective 𝒰.toResidueField :=
  ⟨RingHom.injective _, residue_surjective.forall.2 fun b ↦
    have ⟨_, eq⟩ := classOf_surjective 𝒰 b.1
    (classOf_mem_finiteNumbers.1 (eq ▸ b.2)).imp fun _ lim ↦ ((residue_eq_iff eq.symm).2 lim).symm⟩
variable (𝒰) in
def limit : FunctionField.PlaceOver ℤ (𝒰.Product fun _ ↦ ℂ) ℂ where
  ring := 𝒰.finiteNumbers
  hom := (RingEquiv.ofBijective _ toResidueField_bijective).symm.toRingHom.comp (residue _)
  algebraMap_mem := by simp
  hom_algebraMap := map_intCast _
theorem tendsto_iff_limit : Tendsto a 𝒰 (𝓝 c) ↔
    𝒰.classOf a ∈ 𝒰.limit.ring ∧ 𝒰.limit.toSpecialization (𝒰.classOf a) = c := by
  rw [← and_iff_right_of_imp fun lim ↦ classOf_mem_finiteNumbers.2 ⟨c, lim⟩]
  refine and_congr_right fun mem ↦ ?_
  rw [𝒰.limit.toSpecialization_of_mem mem, ← residue_eq_iff (b := ⟨_, mem⟩) rfl]
  exact (RingEquiv.ofBijective _ toResidueField_bijective).symm_apply_eq.symm
theorem tendsto_pi_iff_limit {ι : Type*} {y : ι → κ → ℂ} {x : ι → ℂ} :
    Tendsto (fun p i ↦ y i p) 𝒰 (𝓝 x) ↔
      (∀ i, 𝒰.classOf (y i) ∈ 𝒰.limit.ring) ∧ 𝒰.limit.toSpecialization ∘ 𝒰.classOf ∘ y = x := by
  simp [tendsto_pi_nhds, tendsto_iff_limit, forall_and, funext_iff]
end Ultrafilter
open LaurentSeries meromorphicGerms in
theorem meromorphicGerms.exists_ringHom_ultrapower {κ : Type} {𝒰 : Ultrafilter κ} {s : κ → ℂ}
    (hs : Tendsto s 𝒰 (𝓝[≠] 0)) : ∃ ρ : meromorphicGerms →+* 𝒰.Product fun _ ↦ ℂ,
      𝒰.finiteNumbers.comap ρ = holomorphic ∧ ∀ φ, ρ φ = 𝒰.classOf (φ.val.eval ∘ s) := by
  have eq (φ : meromorphicGerms) {g} (hg : φ.val.HasSumNearZero g) :
      𝒰.classOf (φ.val.eval ∘ s) = 𝒰.classOf (g ∘ s) :=
    classOf_eq_iff.2 (hs hg.eval_eq)
  let ρ : meromorphicGerms →+* 𝒰.Product fun _ ↦ ℂ := .mk'
    { toFun φ := 𝒰.classOf (φ.val.eval ∘ s)
      map_one' := eq 1 (g := fun _ ↦ 1) (by simpa using hasSumNearZero_const 1)
      map_mul' φ ψ := eq (φ * ψ) ((hasSumNearZero_val φ).mul (hasSumNearZero_val ψ)) }
    fun φ ψ ↦ eq (φ + ψ) ((hasSumNearZero_val φ).add (hasSumNearZero_val ψ))
  have finite : holomorphic ≤ 𝒰.finiteNumbers.comap ρ := fun φ hφ ↦
    Ultrafilter.classOf_mem_finiteNumbers.2
      ⟨_, ((hasSumNearZero_val φ).tendsto_coeff_zero (mem_holomorphic_iff.1 hφ)).comp hs⟩
  have pole : ρ param⁻¹ ∉ 𝒰.finiteNumbers := by
    rw [show ρ param⁻¹ = _ from eq _ (hasSumNearZero_single 1 1).inv]
    simpa [Ultrafilter.classOf_notMem_finiteNumbers] using! tendsto_inv₀_nhdsNE_zero.comp hs
  exact ⟨ρ, (holomorphic.eq_of_le_of_ne_top finite fun top ↦ pole (top.ge trivial)).symm,
    fun _ ↦ rfl⟩
end
end

-- Lib.Birational.Canonical
section
section
namespace FunctionField
end FunctionField
open FunctionField
open IntermediateField Set Submodule
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
variable (k) in
noncomputable def FunctionField.canonicalOrder (z : σ → K) (O : ValuationSubring K) : ℤ :=
  -sInf {e | ∃ u : σ → K, (∀ i, u i ∈ O) ∧ jacobian (partials k z) u ≠ 0 ∧
    e = ord O (jacobian (partials k z) u)}
variable (k) in
open Classical in
noncomputable def FunctionField.logCanonicalOrder (z : σ → K) (Δ : Set (ValuationSubring K))
    (O : ValuationSubring K) : ℤ :=
  canonicalOrder k z O + if O ∈ Δ then 1 else 0
def FunctionField.IsTangentAt (Δ : Set (ValuationSubring K)) (O : ValuationSubring K)
    (δ : Derivation k K K) (T : Set K := univ) : Prop :=
  ∀ u ∈ T, (O ∉ Δ → O.valuation u = 1) → δ u / u ∈ O
theorem FunctionField.IsTangentAt.logDeriv_mem {Δ : Set (ValuationSubring K)} {O : ValuationSubring K}
    {δ : Derivation k K K} (h : IsTangentAt Δ O δ) (u : K) (boundary : O ∈ Δ := by trivial) :
    δ u / u ∈ O :=
  h u trivial (absurd boundary)
theorem FunctionField.IsTangentAt.mono {Δ Δ' : Set (ValuationSubring K)} {O : ValuationSubring K}
    {δ : Derivation k K K} {T T' : Set K} (h : IsTangentAt Δ O δ T) (on : O ∈ Δ' → O ∈ Δ)
    (le : T' ⊆ T) : IsTangentAt Δ' O δ T' :=
  fun u hu unit ↦ h u (le hu) (unit ∘ mt on)
variable (k) in
def FunctionField.formsAt (Δ : Set (ValuationSubring K)) (O : ValuationSubring K) (τ : σ → K) (m : ℕ)
    (T : Set K := univ) : Submodule O K where
  carrier := {g | ∀ δ : σ → Derivation k K K, (∀ s, IsTangentAt Δ O (δ s) T) →
    g * jacobian δ τ ^ m ∈ O}
  zero_mem' := (by simp); add_mem' hf hg δ hδ := by simpa [add_mul] using add_mem (hf δ hδ) (hg δ hδ)
  smul_mem' a _ hf δ hδ := mem_of_eq_of_mem (mul_assoc ..) (mul_mem a.2 (hf δ hδ))
variable (k) in
def FunctionField.pluriforms (τ : σ → K) (m : ℕ) (Δ : Set (ValuationSubring K) := ∅) : Submodule k K where
  carrier := {g | ∀ O, IsDivisorial k O → g ∈ formsAt k Δ O τ m}
  zero_mem' := (by simp); add_mem' := by simp +contextual [add_mem]
  smul_mem' c g hg O hO := Algebra.smul_def c g ▸ smul_mem _ ⟨_, hO.isOver c⟩ (hg O hO)
variable (k) in
def FunctionField.twistedPluriforms (z : σ → K) (m c : ℕ) (x : ι → K) : Submodule k K where
  carrier := {f | ∀ O, IsDivisorial k O →
    ∀ γ ∈ O, (∀ i, γ * x i ∈ O) → γ ^ c * f ∈ formsAt k ∅ O z m}
  zero_mem' := (by simp); add_mem' := by simp +contextual [mul_add, add_mem]
  smul_mem' a f hf O hO γ hγ hx := by
    simpa [Algebra.smul_def, mul_left_comm] using! smul_mem _ ⟨_, hO.isOver a⟩ (hf O hO γ hγ hx)
variable (k) in
def FunctionField.IsAlgebraicOverFormRatios (m : ℕ) (Δ : Set (ValuationSubring K)) (τ : σ → K) : Prop :=
  ∀ i, IsAlgebraic (fieldOfRatios k (pluriforms k τ m Δ : Set K)) (τ i)
variable (k K) in
structure FunctionField.HasBigPluricanonicalSystem (m : ℕ) (Δ : Set (ValuationSubring K) := ∅) : Prop where
  fg : Algebra.EssFiniteType k K
  isAlgebraic {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} (hz : IsTranscendenceBasis k z) :
    Algebra.IsAlgebraic (fieldOfRatios k (pluriforms k z m Δ : Set K)) K
variable (k K) in
def FunctionField.IsOfLogGeneralType (Δ : Set (ValuationSubring K) := ∅) : Prop :=
  ∃ m, HasBigPluricanonicalSystem k K m Δ
theorem FunctionField.IsOfLogGeneralType.fg (big : IsOfLogGeneralType k K) :
    Algebra.EssFiniteType k K := big.choose_spec.fg
variable {z : σ → K} {O : ValuationSubring K}
  {Δ : Set (ValuationSubring K)} {m : ℕ}
theorem FunctionField.logCanonicalOrder_of_mem (h : O ∈ Δ) :
    logCanonicalOrder k z Δ O = canonicalOrder k z O + 1 := by
  simp [logCanonicalOrder, h]
theorem FunctionField.formsAt_mono {Δ' : Set (ValuationSubring K)} (on : O ∈ Δ → O ∈ Δ') :
    formsAt k Δ O z m ≤ formsAt k Δ' O z m :=
  fun _ hf δ tangent ↦ hf δ fun s ↦ (tangent s).mono on subset_rfl
theorem FunctionField.pluriforms_mono {Δ' : Set (ValuationSubring K)} (le : Δ ⊆ Δ') :
    pluriforms k z m Δ ≤ pluriforms k z m Δ' :=
  fun _ hf O hO ↦ formsAt_mono (@le O) (hf O hO)
theorem FunctionField.formsAt_comp_equiv (e : τ ≃ σ) : formsAt k Δ O (z ∘ e) m = formsAt k Δ O z m := by
  simp only [formsAt, (e.injective.surjective_comp_right (γ := Derivation k K K)).forall,
    jacobian_comp_equiv, Function.comp_apply, e.surjective.forall]
theorem FunctionField.pluriforms_comp_equiv (e : τ ≃ σ) : pluriforms k (z ∘ e) m Δ = pluriforms k z m Δ := by
  simp only [pluriforms, formsAt_comp_equiv]
theorem FunctionField.twistedPluriforms_comp_equiv (e : τ ≃ σ) {x : ι → K} {c : ℕ} :
    twistedPluriforms k (z ∘ e) m c x = twistedPluriforms k z m c x := by
  simp only [twistedPluriforms, formsAt_comp_equiv]
theorem FunctionField.twistedPluriforms_mono {x : ι → K} {c c' : ℕ} (le : c ≤ c') :
    twistedPluriforms k z m c x ≤ twistedPluriforms k z m c' x := by
  intro f hf O hO γ hγ hx
  rw [← pow_sub_mul_pow γ le, mul_assoc]
  exact smul_mem _ ⟨_, pow_mem hγ (c' - c)⟩ (hf O hO γ hγ hx)
section
variable {δ : Derivation k K K} {T : Set K} (h : IsTangentAt Δ O δ T) {a w : K}
include h
theorem FunctionField.IsTangentAt.apply_mem (ha : a ∈ O) (tested : {a, 1 + a} ⊆ T := by simp) : δ a ∈ O := by
  obtain ⟨u, shift, unit⟩ := O.exists_valuation_add_eq_one ha
  have derivative : δ u = δ a := by obtain rfl | rfl := shift <;> simp
  simpa [unit, derivative] using O.logDeriv_mem_iff.1 (h u (tested shift) fun _ ↦ unit)
theorem FunctionField.IsTangentAt.sq_mul_apply_mem (tested : {a, 1 + a} ∪ {a⁻¹, 1 + a⁻¹} ⊆ T) (hw : w ∈ O)
    (clears : w * a ∈ O) : w ^ 2 * δ a ∈ O := by
  obtain (mem : a ∈ O) | (mem : a⁻¹ ∈ O) := O.mem_or_inv_mem a
  · exact mul_mem (pow_mem hw 2) (h.apply_mem mem (subset_union_left.trans tested))
  · have inverse : δ a = -a ^ 2 * δ a⁻¹ := by simpa using δ.leibniz_inv a⁻¹
    simpa [inverse, mul_pow, mul_assoc] using
      mul_mem (pow_mem clears 2) (h.apply_mem mem (subset_union_right.trans tested))
end
theorem FunctionField.isTangentAt_empty_iff {δ : Derivation k K K} : IsTangentAt ∅ O δ ↔ ∀ a ∈ O, δ a ∈ O := by
  refine ⟨fun h _ ↦ (h.apply_mem ·), fun keeps a _ unit ↦ ?_⟩
  rw [O.logDeriv_mem_iff, unit id, O.valuation_le_one_iff]
  exact keeps a (O.mem_of_valuation_le_one a (unit id).le)
theorem FunctionField.mem_formsAt_of_mem {a : K} (ha : a ∈ O) {u : σ → K} (hu : ∀ l, u l ∈ O) :
    a ∈ formsAt k Δ O u m :=
  fun _ tangent ↦ mul_mem ha (pow_mem (jacobian_mem fun i l ↦ (tangent l).apply_mem (hu i)) m)
theorem FunctionField.pow_mem_formsAt {γ : K} (hγ : γ ∈ O) {u : σ → K} (hu : ∀ i, γ * u i ∈ O) :
    γ ^ (2 * Fintype.card σ) ∈ formsAt k Δ O u 1 := by
  intro δ tangent
  have entry (i s) : (γ ^ 2 • δ s) (u i) ∈ O :=
    (tangent s).sq_mul_apply_mem (subset_univ _) hγ (hu i)
  simpa [jacobian_smul, pow_mul] using jacobian_mem entry
variable [CharZero k]
theorem FunctionField.IsLocalCoordinates.ord_jacobian_eq [IsDiscreteValuationRing O] {hO : O.IsOver k} {v : σ → K}
    (hv : IsLocalCoordinates hO.toSubalgebra v) (hz : IsTranscendenceBasis k z) :
    ord O (jacobian (partials k z) v) = -canonicalOrder k z O := by
  have ne : jacobian (partials k z) v ≠ 0 := (hz.jacobian_ne_zero_iff _).2 hv.basis
  rw [canonicalOrder, neg_neg, eq_comm]
  refine IsLeast.csInf_eq ⟨⟨v, hv.mem, ne, rfl⟩, ?_⟩
  rintro _ ⟨u, huO, hu, rfl⟩
  refine (div_mem_iff_ord_le ne).1 ?_ hu
  rw [hv.basis.jacobian_chain_rule _ u, mul_div_cancel_left₀ _ ne]
  exact jacobian_mem fun j l ↦ hv.partials_mem l (huO j)
section
variable [IsDiscreteValuationRing O] {hO : O.IsOver k} {u : ι → K}
  (hu : IsLocalCoordinates hO.toSubalgebra u) (off : (∀ j, O.valuation (u j) = 1) → O ∉ Δ)
include hu off
theorem FunctionField.IsLocalCoordinates.isTangentAt {R : Type} [Field R] [Algebra R K] {δ : Derivation R K K}
    (constants : ∀ c, δ (algebraMap k K c) ∈ O) (log : ∀ j, δ (u j) / u j ∈ O) :
    IsTangentAt Δ O δ :=
  fun _ _ unit ↦ hu.div_mem_of_isDerivationMod (isDerivationMod δ) constants log (unit ∘ off)
theorem FunctionField.IsLocalCoordinates.isTangentAt_logPartials (i : ι) : IsTangentAt Δ O (logPartials k u i) :=
  hu.isTangentAt off (by simp) (hu.basis.logPartials_div_self_mem O i)
end
theorem FunctionField.IsDivisorial.exists_forall_isTangentAt (hO : IsDivisorial k O)
    [Algebra.EssFiniteType k K] (hz : IsTranscendenceBasis k z) (Δ : Set (ValuationSubring K)) :
    ∃ u : σ → K, IsTranscendenceBasis k u ∧
      (O ∉ Δ → ∀ j, O.valuation (u j) = 1) ∧ (∀ j, IsTangentAt Δ O (logPartials k u j)) ∧
      ord O (logJacobian (partials k z) u) = -logCanonicalOrder k z Δ O := by
  classical
  have := hO.isDiscreteValuationRing
  obtain ⟨u, hu, units, order⟩ : ∃ u : σ → K, IsLocalCoordinates hO.isOver.toSubalgebra u ∧
      (O ∉ Δ ↔ ∀ j, O.valuation (u j) = 1) ∧ ∑ j, ord O (u j) = if O ∈ Δ then 1 else 0 := by
    obtain ⟨v, i, hv, hπ : ord O (v i) = 1, others : ∀ j ≠ i, O.valuation (v j) = 1⟩ :=
      hO.exists_isLocalCoordinates hz.trdeg_eq_fintypeCard
    split_ifs with on
    · have vanishes : O.valuation (v i) ≠ 1 := (valuation_lt_one_of_ord_eq_one hπ).ne
      exact ⟨v, hv, iff_of_false (· on) (vanishes <| · i),
        (Fintype.sum_eq_single i fun j ne ↦ ord_eq_zero (others j ne)).trans hπ⟩
    · choose u shift unit using fun j ↦ O.exists_valuation_add_eq_one (hv.mem j)
      exact ⟨u, hv.of_eq_or_eq_one_add shift, by simp [on, unit], by simp [ord_eq_zero, unit]⟩
  refine ⟨u, hu.basis, units.1, hu.isTangentAt_logPartials units.2, ?_⟩
  have ne := hu.basis.1.ne_zero
  calc ord O (logJacobian (partials k z) u)
    _ = ord O (jacobian (partials k z) u) - ∑ j, ord O (u j) := by
        simp [logJacobian_eq_jacobian_div_prod, Valuation.ord_div, Valuation.ord_prod,
          (hz.jacobian_ne_zero_iff _).2 hu.basis, Finset.prod_ne_zero_iff, ne]
    _ = -logCanonicalOrder k z Δ O := by
        rw [hu.ord_jacobian_eq hz, order, logCanonicalOrder, neg_add']
theorem IsTranscendenceBasis.mul_jacobian_pow_mem_formsAt_iff
    (hz : IsTranscendenceBasis k z) {f : K} {u : σ → K} :
    f * jacobian (partials k z) u ^ m ∈ formsAt k Δ O z m ↔ f ∈ formsAt k Δ O u m :=
  forall₂_congr fun δ _ ↦ by rw [hz.jacobian_chain_rule δ u, mul_pow, mul_right_comm, mul_assoc]
theorem IsTranscendenceBasis.exists_mul_pow_mem_pluriforms_iff {z' : τ → K}
    (hz : IsTranscendenceBasis k z) (hz' : IsTranscendenceBasis k z') :
    ∃ J ≠ (0 : K), ∀ {Δ m f}, f * J ^ m ∈ pluriforms k z' m Δ ↔ f ∈ pluriforms k z m Δ := by
  obtain ⟨e⟩ : Nonempty (τ ≃ σ) := Cardinal.eq.1 (hz'.cardinalMk_eq hz)
  refine ⟨jacobian (partials k z') (z ∘ e),
    (hz'.jacobian_ne_zero_iff _).2 (hz.comp_equiv e), forall₂_congr fun O _ ↦ ?_⟩
  rw [hz'.mul_jacobian_pow_mem_formsAt_iff, formsAt_comp_equiv]
theorem FunctionField.mul_jacobian_pow_mem_formsAt (hz : IsTranscendenceBasis k z) {a : K} (ha : a ∈ O)
    {u : σ → K} (hu : ∀ l, u l ∈ O) : a * jacobian (partials k z) u ^ m ∈ formsAt k Δ O z m :=
  hz.mul_jacobian_pow_mem_formsAt_iff.2 (mem_formsAt_of_mem ha hu)
theorem FunctionField.IsLocalCoordinates.mem_formsAt_iff {f : K} {hO : O.IsOver k} {w : σ → K}
    (hw : IsLocalCoordinates hO.toSubalgebra w) :
    f ∈ formsAt k ∅ O z m ↔ f * jacobian (partials k w) z ^ m ∈ O :=
  ⟨(· _ fun l ↦ isTangentAt_empty_iff.2 fun _ ↦ hw.partials_mem l),
    fun hf ↦ hw.basis.mul_jacobian_pow_mem_formsAt_iff.1 (mem_formsAt_of_mem hf hw.mem)⟩
variable (fg : Algebra.EssFiniteType k K) (hz : IsTranscendenceBasis k z)
include fg hz
theorem FunctionField.HasBigPluricanonicalSystem.of_isAlgebraic
    (algebraic : Algebra.IsAlgebraic (fieldOfRatios k (pluriforms k z m Δ : Set K)) K) :
    HasBigPluricanonicalSystem k K m Δ := by
  refine ⟨fg, fun {τ _ _ z'} hz' ↦ ?_⟩
  obtain ⟨J, ne, change⟩ := hz.exists_mul_pow_mem_pluriforms_iff hz'
  exact isAlgebraic_of_le (fieldOfRatios_le_of_mul_mem (pow_ne_zero m ne) fun _ ↦ change.2)
theorem FunctionField.HasBigPluricanonicalSystem.of_forall_mem {y : ι → K} (basis : IsTranscendenceBasis k y)
    (mem : ∀ i, y i ∈ fieldOfRatios k (pluriforms k z m Δ : Set K)) :
    HasBigPluricanonicalSystem k K m Δ :=
  .of_isAlgebraic fg hz (basis.isAlgebraic_iff.2 fun i ↦ .of_mem (mem i))
theorem FunctionField.HasBigPluricanonicalSystem.of_mul_mem {g : K} (g_ne : g ≠ 0) {y : ι → K}
    (basis : IsTranscendenceBasis k y)
    (mem : ∀ a ∈ insert 1 (range y), g * a ∈ pluriforms k z m Δ) :
    HasBigPluricanonicalSystem k K m Δ :=
  .of_forall_mem fg hz basis fun i ↦ adjoin_le_fieldOfRatios g_ne mem (subset_adjoin k _ ⟨i, rfl⟩)
omit fg [CharZero k] in
theorem FunctionField.HasBigPluricanonicalSystem.exists_mul_mem (big : HasBigPluricanonicalSystem k K m Δ) :
    ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧
    g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ pluriforms k z m Δ := by
  obtain ⟨g, hg, ne⟩ : ∃ g ∈ pluriforms k z m Δ, g ≠ 0 := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty σ
    · exact ⟨1, fun _ _ _ _ ↦ by simp [jacobian], one_ne_zero⟩
    obtain ⟨y, basis, mem⟩ := hz.exists_forall_mul_mem one_ne_zero (big.isAlgebraic hz)
    exact ⟨1 * y i, mem i, by simpa using basis.1.ne_zero i⟩
  obtain ⟨y, basis, mem⟩ := hz.exists_forall_mul_mem ne (big.isAlgebraic hz)
  exact ⟨y, g, basis, ne, by simpa using! And.intro hg mem⟩
omit fg hz in
theorem FunctionField.HasBigPluricanonicalSystem.exists_mul_mem_self (big : HasBigPluricanonicalSystem k K m Δ) :
    ∃ (n : ℕ) (y : Fin n → K) (g : K), IsTranscendenceBasis k y ∧
    g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ pluriforms k y m Δ := by
  obtain ⟨n, z, hz⟩ := exists_isTranscendenceBasis_fin big.fg
  obtain ⟨y, g, hy, ne, mem⟩ := big.exists_mul_mem hz
  obtain ⟨J, J_ne, change⟩ := hz.exists_mul_pow_mem_pluriforms_iff hy
  refine ⟨n, y, g * J ^ m, hy, mul_ne_zero ne (pow_ne_zero m J_ne), fun a ha ↦ ?_⟩
  rw [mul_right_comm]
  exact change.2 (mem a ha)
end
end

-- Lib.Birational.Adjunction
section
open IntermediateField Set
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {U O : ValuationSubring K} {S : Set K}
  {f : K}
namespace FunctionField
theorem exists_isGaussFamily_notMem {n : ℕ} (hn : Algebra.trdeg k K = n)
    (finite : S.Finite) (top : adjoin k S = ⊤) (hU : U.IsOver k) (subset : S ⊆ U) (pole : f ∉ U) :
    ∃ O, IsDivisorial k O ∧ (localAt (Algebra.adjoin k S) U : Set K) ⊆ O ∧ f ∉ O ∧
      ∃ u : Fin (n - 1) → K, range u ⊆ S ∧ O.valuation.IsGaussFamily k u := by
  have := finite.to_subtype
  let L := adjoin k (range fun _ : Unit ↦ f)
  have dim := calc n
    _ = pointDim k ((↑) : S → K) := by
      rw [pointDim, Subtype.range_coe, top, topEquiv.trdeg_eq, hn, Cardinal.toNat_natCast]
    _ ≤ pointDim k (Sum.elim (fun _ : Unit ↦ f) ((↑) : S → K)) := pointDim_mono (by simp)
    _ ≤ pointDim L ((↑) : S → K) + 1 := by
      grw [pointDim_sum_elim, pointDim_le_fintypeCard, Fintype.card_unit, add_comm]
  obtain ⟨O, above, near, u, mem, gauss⟩ :=
    exists_isGaussFamily_subset (k := L) hU finite subset (ι := Fin (n - 1)) (by simpa using dim)
  have f_mem : f ∈ L := subset_adjoin _ _ ⟨(), rfl⟩
  have notMem : f ∉ O := mt (above.le (x := ⟨f, f_mem⟩)) pole
  have divisor : IsDivisorial k O := (isDivisorial_iff hn).2
    ⟨.of_subalgebra_subset near, fun top ↦ notMem (by simp [top]), u, gauss.restrictScalars k⟩
  exact ⟨O, divisor, near, notMem, u, mem, gauss.restrictScalars k⟩
variable (k K) in
structure ProjectiveModel where
  coords : Set K
  finite : coords.Finite
  inv_mem : ∀ a ∈ coords, a⁻¹ ∈ coords
  adjoin_eq_top : adjoin k coords = ⊤
namespace ProjectiveModel
theorem exists_subset_coords [Algebra.EssFiniteType k K] (finite : S.Finite) :
    ∃ M : ProjectiveModel k K, S ⊆ M.coords := by
  obtain ⟨W, top⟩ := IntermediateField.fg_top k K
  replace finite := finite.union W.finite_toSet
  exact ⟨⟨_, finite.union finite.inv, by simp +contextual [or_imp],
    top_unique (top.ge.trans (adjoin.mono _ _ _ (by grind)))⟩, by grind⟩
variable (M : ProjectiveModel k K)
variable (U) in
theorem adjoin_inter_eq_top : adjoin k (M.coords ∩ U) = ⊤ := by
  refine eq_top_mono (adjoin_le_iff.2 fun a ha ↦ ?_) M.adjoin_eq_top
  obtain mem | mem := U.mem_or_inv_mem a
  · exact subset_adjoin _ _ ⟨ha, mem⟩
  · exact inv_mem_iff.1 (subset_adjoin k _ ⟨M.inv_mem a ha, mem⟩)
variable {n : ℕ}
def primes [HasDimension k K n] : Set (ValuationSubring K) :=
  {O | IsDivisorial k O ∧ ∃ u : Fin (n - 1) → K, range u ⊆ M.coords ∧ O.valuation.IsGaussFamily k u}
variable [HasDimension k K n]
theorem primes_mono {M' : ProjectiveModel k K} (subset : M.coords ⊆ M'.coords) :
    M.primes ⊆ M'.primes :=
  fun _ ⟨hO, u, mem, free⟩ ↦ ⟨hO, u, mem.trans subset, free⟩
theorem isDivisorial (O : M.primes) : IsDivisorial k O.1 := O.2.1
theorem exists_mem_primes_notMem (hU : U.IsOver k) (pole : f ∉ U) :
    ∃ O : M.primes, M.coords ∩ U ⊆ O.1 ∧ f ∉ O.1 :=
  have ⟨O, hO, near, notMem, u, mem, free⟩ := exists_isGaussFamily_notMem
    HasDimension.trdeg_eq (M.finite.inter_of_left U) (M.adjoin_inter_eq_top U) hU
    inter_subset_right pole
  ⟨⟨O, hO, u, mem.trans inter_subset_left, free⟩, subset_localAt_adjoin.trans near, notMem⟩
theorem coe_localAt_eq (O : M.primes) {R : Subalgebra k K} [IsIntegrallyClosedIn R K]
    (coords : M.coords ∩ O.1 ⊆ R) (le : (R : Set K) ⊆ O.1) : (localAt R O.1 : Set K) = O.1 := by
  obtain ⟨V, hV, u, subset, free⟩ := O
  have := R.isFractionRing_of_adjoin_eq_top (M.adjoin_inter_eq_top V) coords
  have mem (i) : u i ∈ localAt R V :=
    le_localAt _ _ (coords ⟨subset ⟨i, rfl⟩, V.mem_of_valuation_le_one _ (free.le_one i)⟩)
  exact (dominates_localAt le).coe_eq_of_trdeg_le mem free
    (trdeg_le_card_add_one HasDimension.trdeg_eq)
end ProjectiveModel
theorem exists_isDivisorial_notMem [Algebra.EssFiniteType k K] (hU : U.IsOver k) (pole : f ∉ U)
    (finite : S.Finite) (subset : S ⊆ U) : ∃ O, IsDivisorial k O ∧ S ⊆ O ∧ f ∉ O := by
  obtain ⟨n, _⟩ := exists_hasDimension k K
  obtain ⟨M, le⟩ := ProjectiveModel.exists_subset_coords (k := k) finite
  obtain ⟨O, near, pole⟩ := M.exists_mem_primes_notMem hU pole
  exact ⟨O, M.isDivisorial O, (subset_inter le subset).trans near, pole⟩
variable [CharZero k] [Fintype σ] {z : σ → K} {B : Subalgebra k K}
  (top : adjoin k (B : Set K) = ⊤)
include top
theorem apply_mem_of_isIntegral [IsDiscreteValuationRing O] (contains : (B : Set K) ⊆ O)
    {F : Type} [Field F] [Algebra F K] {δ : Derivation F K K} (stable : ∀ a ∈ B, δ a ∈ B) {s : K}
    (integral : IsIntegral B s) : δ s ∈ O := by
  have : CharZero K := Algebra.charZero_of_charZero k K
  have taylor (b : B) : δ.taylorSeries (.id F K) b ∈ O.discreteValuation.boundedSeries 1 := by
    intro n
    have coefficient : (n.factorial : k)⁻¹ • δ^[n] b ∈ B :=
      B.smul_mem (MapsTo.iterate stable n b.2) _
    simpa [δ.coeff_taylorSeries, Algebra.smul_def, inv_mul_eq_div] using
      discreteValuation_le_one (contains coefficient)
  have : IsFractionRing B K := B.isFractionRing_of_adjoin_eq_top top subset_rfl
  have seidenberg : O.discreteValuation (δ s) ≤ 1 :=
    δ.valuation_apply_le_of_isAlmostIntegral taylor integral.isAlmostIntegral
  exact discreteValuation_le_one_iff.1 seidenberg
variable [Algebra.EssFiniteType k B] (subset : (B : Set K) ⊆ U)
include subset
theorem exists_isLocalCoordinates_notMem (hn : Algebra.trdeg k K = Fintype.card σ) (pole : f ∉ U) :
    ∃ (O : ValuationSubring K) (hO : IsDivisorial k O), f ∉ O ∧ (B : Set K) ⊆ O ∧
      (∀ {F : Type} [Field F] [Algebra F K] (δ : Derivation F K K),
        (∀ a ∈ B, δ a ∈ B) → ∀ a ∈ O, δ a ∈ O) ∧
      ∃ (z : σ → K) (i : σ), IsLocalCoordinates hO.isOver.toSubalgebra z ∧ ∀ j ≠ i, z j ∈ B := by
  obtain ⟨S, finite, inside, fractions⟩ :
      ∃ S : Set K, S.Finite ∧ S ⊆ B ∧ B ≤ localAt (Algebra.adjoin k S) U := by
    obtain ⟨S, fractions⟩ := (Algebra.essFiniteType_iff k B).1 ‹_›
    refine ⟨B.val '' S, toFinite _, image_subset_iff.2 fun a _ ↦ a.2, fun a ha ↦ ?_⟩
    obtain ⟨s, hs, unit, mem⟩ := fractions ⟨a, ha⟩
    have value : U.valuation s = 1 :=
      U.valuation_unit (unit.map (B.val.toRingHom.codRestrict U (subset ·.2))).unit
    rw [← B.val.map_adjoin]
    exact ⟨s, ⟨s, hs, rfl⟩, value, _, mem, mul_comm ..⟩
  have generates : adjoin k S = ⊤ :=
    have le := algebra_adjoin_le_adjoin k S
    eq_top_mono (adjoin_le_iff.2 <| subset_trans fractions <|
      localAt_subset le fun _ mem _ ↦ inv_mem (le mem)) top
  have fg : Algebra.EssFiniteType k K := .of_adjoin_eq_top finite generates
  obtain ⟨O, hO, near, notMem : f ∉ O, u, mem : range u ⊆ S, free⟩ :=
    exists_isGaussFamily_notMem hn finite generates (.of_subalgebra_subset subset)
      (inside.trans subset) pole
  obtain ⟨z, i, hz, -, others : ∀ j ≠ i, z j ∈ range u⟩ :=
    hO.exists_isLocalCoordinates_of_isGaussFamily hn free
  have contains : (B : Set K) ⊆ O := subset_trans fractions near
  let N := integralOver k (B : Set K)
  have hN : (N : Set K) ⊆ O := O.integralOver_subset hO.isOver contains
  have : IsFractionRing N K := N.isFractionRing_of_adjoin_eq_top top subset_integralOver
  have u_mem (l) : u l ∈ N := subset_integralOver (inside (mem ⟨l, rfl⟩))
  have eq : (localAt N O : Set K) = O := (dominates_localAt hN).coe_eq_of_trdeg_le
    (le_localAt N O <| u_mem ·) free (trdeg_le_card_add_one hn)
  have := hO.isDiscreteValuationRing
  refine ⟨O, hO, notMem, contains, fun δ stable _ ↦ derivation_mem_of_localAt_eq eq fun s hs ↦ ?_,
    z, i, hz, fun j ne ↦ inside (mem (others j ne))⟩
  have integral : IsIntegral B s := isIntegral_of_mem_integralOver B.algebraMap_mem subset_rfl hs
  exact apply_mem_of_isIntegral top contains stable integral
theorem adjunction [DecidableEq σ] (hz : IsTranscendenceBasis k z) {c : K} {m : ℕ}
    (divides : ∀ u, (∀ l, u l ∈ B) → c * jacobian (partials k z) u ∈ B)
    (regular : ∀ O, IsDivisorial k O → (B : Set K) ⊆ O → f ∈ formsAt k ∅ O z m) :
    f * c ^ m ∈ U := by
  by_contra pole
  obtain ⟨O, hO, notMem, inside : (B : Set K) ⊆ O, preserves, v, i, hv, others⟩ :=
    exists_isLocalCoordinates_notMem top subset hz.trdeg_eq_fintypeCard pole
  set D := partials k z
  let δ := (c * jacobian D v) • partials k v i
  have stable (a) (ha : a ∈ B) : δ a ∈ B := by
    have value : c * jacobian D (Function.update v i a) = δ a := by
      rw [hv.basis.jacobian_chain_rule D, jacobian_update hv.basis.1.partials_apply, ← mul_assoc]
      rfl
    exact value ▸ divides _ (by grind)
  have quotient : c * jacobian D v ∈ O := by
    simpa [δ, hv.basis.1.partials_apply] using preserves δ stable _ (hv.mem i)
  have coefficient : f * jacobian (partials k v) z ^ m ∈ O :=
    hv.mem_formsAt_iff.1 (regular O hO inside)
  have product := calc f * c ^ m
    _ = f * (c * jacobian D z) ^ m := by rw [hz.jacobian_self, mul_one]
    _ = f * jacobian (partials k v) z ^ m * (c * jacobian D v) ^ m := by
      rw [hv.basis.jacobian_chain_rule D z]
      ring
  exact notMem (product ▸ mul_mem coefficient (pow_mem quotient m))
end FunctionField
end

-- Lib.BDivisor.Pencil
section
open Module IntermediateField Submodule
open scoped IntermediateField.algebraAdjoinAdjoin
namespace FunctionField.CartierBDivisor
variable {k K : Type*} [Field k] [Field K] [Algebra k K] in
theorem eq_zero_of_hasDimension_zero [HasDimension k K 0] (D : CartierBDivisor k K) : D = 0 := by
  have := HasDimension.finite k K
  have nonpos (X : CartierBDivisor k K) : X ≤ 0 :=
    have ⟨_, _, le⟩ := X.exists_le_poleDivisor
    le.trans_eq (poleDivisor_eq_zero_of_isAlgebraic fun _ ↦ .of_finite k _)
  exact (nonpos D).antisymm (neg_nonpos.1 (nonpos (-D)))
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {n : ℕ}
theorem exists_ell_nsmul_le [HasDimension k K n] (D : CartierBDivisor k K) : ∃ C : ℕ, ∀ m > (0 : ℕ),
    Module.Finite k (m • D).sections ∧ (m • D).ell ≤ C * m ^ n := by
  obtain ⟨z, hz⟩ := HasDimension.exists_isTranscendenceBasis k K
  obtain ⟨_, y, D_le⟩ := D.exists_le_poleDivisor
  obtain ⟨C, growth⟩ := exists_finrank_polesLE_le k y hz
  refine ⟨C, fun m hm ↦ ?_⟩
  have le : (m • D).sections ≤ polesLE k y m :=
    (sections_mono (nsmul_le_nsmul_right D_le m)).trans sections_le_polesLE
  obtain ⟨_, bound⟩ := growth m hm
  exact ⟨finiteDimensional_of_le le, (finrank_mono le).trans bound⟩
variable [Algebra.EssFiniteType k K] {D D' : CartierBDivisor k K}
instance finite_sections (D : CartierBDivisor k K) : Module.Finite k D.sections := by
  obtain ⟨n, _⟩ := exists_hasDimension k K
  exact one_nsmul D ▸ (D.exists_ell_nsmul_le.choose_spec 1 one_pos).1
theorem ell_mono (le : D ≤ D') : D.ell ≤ D'.ell :=
  Submodule.finrank_mono (sections_mono le)
theorem ell_sub_add_finrank {y : K} (hy : Transcendental k y) (D : CartierBDivisor k K) :
    (D - poleDivisor k ![y]).ell + (D.sections : Set K).finrank k⟮y⟯ = D.ell := by
  suffices D.sections.colonBy y = (D - poleDivisor k ![y]).sections by
    rw [ell, ← this, D.sections.finrank_colonBy_add hy, ell]
  ext g
  rw [mem_sections_sub_poleDivisor, Fin.forall_fin_one, mul_comm]
  refine ⟨fun hg ↦ ⟨fun v ↦ ?_, hg.2⟩, And.imp_left fun mem ↦ subset_span mem⟩
  have bound : max (v.1 y) 1 * v.1 g ≤ ⟨Real.exp (D v), Real.exp_nonneg _⟩ :=
    v.1.max_mul_le_of_mem_colonBy hg fun _ hf ↦ hf v
  exact NNReal.coe_mono ((le_mul_of_one_le_left' (le_max_right ..)).trans bound)
theorem ell_mem_Icc_of_eq_add {y : K} (hy : Transcendental k y) {X : CartierBDivisor k K} {q : ℕ}
    (eq : X = D + q • poleDivisor k ![y]) : X.ell ∈ Set.Icc
      (D.ell + q * (D.sections : Set K).finrank k⟮y⟯)
      (D.ell + q * (X.sections : Set K).finrank k⟮y⟯) := by
  let ρ (X : CartierBDivisor k K) := (X.sections : Set K).finrank k⟮y⟯
  have mono : Monotone ρ := fun _ _ le ↦ finrank_mono (span_mono (sections_mono le))
  induction q generalizing X with
  | zero => simp [eq]
  | succ q ih =>
    obtain ⟨gain, loss⟩ := ih (X := X - poleDivisor k ![y]) (by rw [eq, succ_nsmul]; abel)
    have first : ρ D ≤ ρ X := mono (by simp [eq, nsmul_nonneg poleDivisor_nonneg])
    have last : ρ (X - poleDivisor k ![y]) ≤ ρ X := mono (sub_le_self _ poleDivisor_nonneg)
    rw [← ell_sub_add_finrank hy X]
    exact ⟨by linarith, by linear_combination loss + q * last⟩
theorem ell_le_ell_sub_or (x : σ → K) (D : CartierBDivisor k K) :
    D.ell ≤ (D - poleDivisor k x).ell ∨
      ∃ y, Transcendental k y ∧ poleDivisor k ![y] ≤ poleDivisor k x ∧
        D.ell ≤ (D - poleDivisor k x).ell + (D.sections : Set K).finrank k⟮y⟯ := by
  set V := poleDivisor k x
  let bounded (v : RealValuation k K) : Submodule k D.sections :=
    (v.1.ball k ((D - V) v)).comap D.sections.subtype
  obtain ⟨T, cut⟩ : ∃ T : Finset _, ∀ v, T.inf bounded ≤ bounded v := Finset.exists_inf_le bounded
  obtain ⟨y, large⟩ :=
    Valuation.exists_forall_le_map (fun p : T × σ ↦ (p.1 : RealValuation k K).1)
      (fun _ ↦ V.sections.subtype) fun p ↦ ⟨x p.2, mem_sections_poleDivisor p.2⟩
  have on_T (v) (hv : v ∈ T) : V v ≤ poleDivisor k ![y.1] v :=
    poleDivisor_apply_le_iff.2 ⟨poleDivisor_nonneg v, fun a ↦
      (NNReal.coe_mono (large (⟨v, hv⟩, a))).trans (mem_sections_poleDivisor (x := ![y.1]) 0 v)⟩
  have general : (D - poleDivisor k ![y.1]).ell ≤ (D - V).ell := by
    refine finrank_mono fun f hf v ↦ ?_
    have mem : f ∈ D.sections := sections_mono (sub_le_self _ poleDivisor_nonneg) hf
    exact cut v (x := ⟨f, mem⟩)
      (mem_finsetInf.2 fun v hv ↦ (hf v).trans (by grw [sub_apply, sub_apply, on_T v hv]))
  by_cases hy : IsAlgebraic k y.1
  · rw [poleDivisor_eq_zero_of_isAlgebraic (by simpa), sub_zero] at general
    exact .inl general
  · refine .inr ⟨y, hy, poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, by simp⟩, ?_⟩
    grw [← general, ell_sub_add_finrank hy]
theorem mul_ell_le_add (x : σ → K) (D : CartierBDivisor k K) (q : ℕ) :
    q * D.ell ≤ q * (D - poleDivisor k x).ell + (D + q • poleDivisor k x).ell := by
  obtain same | ⟨y, hy, le, loss⟩ := ell_le_ell_sub_or x D
  · grw [same, ← le_self_add]
  set ρ := (D.sections : Set K).finrank k⟮y⟯
  have gain : D.ell + q * ρ ≤ (D + q • poleDivisor k x).ell := by
    grw [(ell_mem_Icc_of_eq_add hy rfl).1]
    exact ell_mono (by grw [le])
  linear_combination q * loss + gain + D.ell.zero_le
omit [Algebra.EssFiniteType k K] in
theorem pow_mul_ell_le [HasDimension k K n] {x : σ → K} {N : CartierBDivisor k K} {l : ℕ}
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K)
    (le : D + n • poleDivisor k x ≤ N) (hl : l ≠ 0) : l ^ n * D.ell ≤ (l • N).ell := by
  obtain ⟨z, hz⟩ := HasDimension.exists_isTranscendenceBasis k K
  obtain ⟨T, basis⟩ := hz.exists_comp_of_isAlgebraic algebraic
  let H := (poleDivisor k x).sections
  have products : D.sections * H ^ n ≤ N.sections := by
    grw [← sections_mono le, graded_pow_le sections, mul_le.2 fun _ hf _ ↦ mul_mem_sections hf]
  calc l ^ n * D.ell
    _ ≤ finrank k ↥((D.sections * H ^ n) ^ l) :=
      pow_mul_finrank_le_of_algebraicIndependent hl basis.1 (mem_sections_hyperplaneDivisor none)
        (fun i ↦ mem_sections_poleDivisor (T i)) _
    _ ≤ (l • N).ell := finrank_mono (by grw [products, graded_pow_le sections])
end FunctionField.CartierBDivisor
end

-- Lib.BDivisor.Volume
section
open Filter Module Topology
noncomputable section
namespace FunctionField.CartierBDivisor
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {D D' A B H : CartierBDivisor k K} {m : ℕ} {c : ℝ}
def volume (D : CartierBDivisor k K) : ℝ :=
  let n := (Algebra.trdeg k K).toNat
  n.factorial * limUnder atTop fun t : ℕ ↦ ((t • D).ell / t ^ n : ℝ)
def IsBig (D : CartierBDivisor k K) : Prop := 0 < D.volume
variable [CharZero k] [HasDimension k K n]
include n
theorem eventually_ell_lt_add (D B B' : CartierBDivisor k K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ m > (0 : ℕ),
      (m • (t • D + B)).ell < (m • (t • D + B')).ell + ε * (m * t) ^ n := by
  obtain ⟨_, x, sup_le⟩ := (B ⊔ (B - B')).exists_le_poleDivisor
  obtain ⟨le, sub_le⟩ := sup_le_iff.1 sup_le
  set V := poleDivisor k x
  obtain ⟨C, growth⟩ := (D + 2 • V).exists_ell_nsmul_le (n := n)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).eventually_lt_const hε] with t ht small m hm
  set X := t • D + B with X_eq
  have last : m • X + t • m • V ≤ (m * t) • (D + 2 • V) := by
    grw [X_eq, le.trans (le_self_nsmul poleDivisor_nonneg ht.ne')]
    exact le_of_eq (by module)
  have count := calc t * (m • X).ell
    _ ≤ t * (m • X - m • V).ell + (m • X + t • m • V).ell := by
      simpa only [poleDivisor_pow] using mul_ell_le_add (x ^ m) (m • X) t
    _ ≤ t * (m • (X - V)).ell + C * (m * t) ^ n := by
      grw [ell_mono last, (growth _ (mul_pos hm ht)).2, smul_sub]
    _ ≤ t * (m • (t • D + B')).ell + C * (m * t) ^ n := by
      have shift : X - V ≤ t • D + B' := by
        grw [X_eq, ← sub_le, add_sub_assoc, sub_sub_cancel]
      grw [ell_mono (nsmul_le_nsmul_right shift m)]
  rify at count
  grw [← small]
  simpa [field, mul_comm] using count
theorem tendsto_volume (D B : CartierBDivisor k K) :
    Tendsto (fun t : ℕ ↦ (n.factorial * (t • D + B).ell / t ^ n : ℝ)) atTop (𝓝 D.volume) := by
  let a (B) (t : ℕ) : ℝ := (t • D + B).ell / t ^ n
  have twist (B B') {ε} (hε : 0 < ε) : ∀ᶠ t in atTop, a B t < a B' t + ε := by
    filter_upwards [eventually_gt_atTop 0, eventually_ell_lt_add D B B' hε] with t ht lt
    simpa [a, field, mul_comm] using lt 1 one_pos
  obtain ⟨z, hz⟩ := HasDimension.exists_isTranscendenceBasis k K
  let Z := n • poleDivisor k z
  let σ := ⨆ s : ℕ+, a (-Z) s
  suffices limit : ∀ B, Tendsto (a B) atTop (𝓝 σ) by
    simpa only [volume, HasDimension.trdeg_eq, Cardinal.toNat_natCast, ← (limit 0).limUnder_eq, a, add_zero, mul_div_assoc] using (limit B).const_mul _
  refine fun B ↦ tendsto_order.2 ⟨fun c lt ↦ ?lower, fun c lt ↦ ?upper⟩
  case lower =>
    obtain ⟨⟨s, hs⟩, lt : c < a (-Z) s⟩ := exists_lt_of_lt_ciSup lt
    obtain ⟨V, nonneg, D_le⟩ := exists_ge_ge 0 D
    filter_upwards [twist (s • V) B (sub_pos.2 lt), eventually_gt_atTop 0] with t twist ht
    obtain ⟨q, i, le, eq⟩ : ∃ q, ∃ i ≤ s, q * s = t + i :=
      ⟨t / s + 1, s - t % s, by simp, by
        linarith [Nat.div_add_mod' t s, Nat.sub_add_cancel (Nat.mod_lt t hs).le]⟩
    have fujita := calc t ^ n * (s • D + -Z).ell
      _ ≤ s ^ n * (q ^ n * (s • D + -Z).ell) := by
        grw [← mul_assoc, ← mul_pow, mul_comm s, eq, ← le_self_add]
      _ ≤ s ^ n * (q • s • D).ell := by
        grw [pow_mul_ell_le hz.isAlgebraic (neg_add_cancel_right ..).le (by grind)]
      _ ≤ s ^ n * (t • D + s • V).ell := by
        rw [smul_smul, eq, add_nsmul]
        exact Nat.mul_le_mul_left _ (ell_mono (by grw [← nsmul_le_nsmul_left nonneg le, ← D_le]))
    have reached : a (-Z) s ≤ a (s • V) t := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (_ ^ n)]
      exact_mod_cast fujita
    linarith
  case upper =>
    obtain ⟨C, growth⟩ := D.exists_ell_nsmul_le (n := n)
    have nonpos : -Z ≤ 0 := neg_nonpos.2 (nsmul_nonneg poleDivisor_nonneg n)
    have bounded : BddAbove (Set.range fun s : ℕ+ ↦ a (-Z) s) :=
      ⟨C, Set.forall_mem_range.2 fun s ↦ (div_le_iff₀ (by positivity)).2
        (by
          have h : ((s : ℕ) • D + -Z).ell ≤ ((s : ℕ) • D).ell :=
            ell_mono (by grw [nonpos, add_zero])
          grw [h, (growth s s.2).2, Nat.cast_mul, Nat.cast_pow])⟩
    filter_upwards [twist B (-Z) (sub_pos.2 lt), eventually_gt_atTop 0] with t twist ht
    linarith [show a (-Z) t ≤ σ from le_ciSup bounded ⟨t, ht⟩]
theorem volume_nonneg (D : CartierBDivisor k K) : 0 ≤ D.volume :=
  ge_of_tendsto' (tendsto_volume D 0) fun _ ↦ by positivity
theorem volume_add_le_of_ell (count : ∀ t > (0 : ℕ),
    n.factorial * (t • D + A).ell + c * t ^ n ≤ n.factorial * (t • D' + B).ell) :
    D.volume + c ≤ D'.volume := by
  refine le_of_tendsto_of_tendsto ((tendsto_volume D A).add_const c) (tendsto_volume D' B) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  grw [← count t ht, div_add' _ _ _ (by positivity)]
theorem volume_le_of_ell_le (le : ∀ m : ℕ, (m • D).ell ≤ (m • D').ell) : D.volume ≤ D'.volume :=
  le_of_tendsto_of_tendsto' (tendsto_volume D 0) (tendsto_volume D' 0) fun m ↦ by
    grw [add_zero, add_zero, le]
theorem volume_mono_of_le (le : D ≤ D') : D.volume ≤ D'.volume :=
  volume_le_of_ell_le fun m ↦ ell_mono (nsmul_le_nsmul_right le m)
theorem volume_le_factorial_mul {C : ℕ} (growth : ∀ m : ℕ, (m • D).ell ≤ C * (m + 1) ^ n) :
    D.volume ≤ n.factorial * C := by
  refine le_of_tendsto' ((tendsto_volume D (-D)).comp (tendsto_add_atTop_nat 1)) fun m ↦ ?_
  grw [Function.comp_apply, succ_nsmul, add_neg_cancel_right, growth]
  simp [field]
theorem volume_nsmul (m : ℕ) (D : CartierBDivisor k K) : (m • D).volume = m ^ n * D.volume := by
  obtain rfl | hm := m.eq_zero_or_pos
  ·
    obtain rfl | hn := eq_or_ne n 0
    · simp [eq_zero_of_hasDimension_zero D]
    · simpa [hn] using tendsto_nhds_unique (tendsto_volume 0 0)
        (by simpa using tendsto_const_div_pow _ n hn)
  refine tendsto_nhds_unique (tendsto_volume _ 0) ?_
  convert ((tendsto_volume D 0).comp (tendsto_id.atTop_mul_const' hm)).const_mul (m ^ n : ℝ) using
    2 with t
  simp [mul_smul, mul_pow, field]
omit n [CharZero k] [HasDimension k K n] in
theorem volume_add_principal {f : K} (ne : f ≠ 0) : (D + principal k f).volume = D.volume := by
  simp only [volume, smul_add, ← principal_pow, ell_add_principal (pow_ne_zero _ ne)]
theorem eventually_volume_add_lt (lt : D.volume < c) (B : CartierBDivisor k K) :
    ∀ᶠ t : ℕ in atTop, (t • D + B).volume < c * t ^ n := by
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) n.factorial
  filter_upwards [eventually_gt_atTop 0, eventually_ell_lt_add D B 0 hε] with t ht count
  have twist : (t • D + B).volume ≤ (t • D).volume + n.factorial * ε * t ^ n := by
    refine add_neg_le_iff_le_add.1 (volume_add_le_of_ell (A := 0) (B := 0) fun m hm ↦ ?_)
    simpa [field, mul_pow, mul_comm, mul_left_comm] using (count m hm).le
  grw [twist, volume_nsmul, small]
  linarith
theorem factorial_mul_ell_le_volume {σ : Type} [Fintype σ] {x : σ → K}
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K) {N : CartierBDivisor k K}
    (le : D + n • poleDivisor k x ≤ N) : n.factorial * D.ell ≤ N.volume := by
  refine ge_of_tendsto (tendsto_volume _ 0) ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
  grw [add_zero, ← pow_mul_ell_le algebraic le hm.ne']
  simp [field]
theorem IsBig.mono (hD : D.IsBig) (le : D ≤ D') : D'.IsBig :=
  hD.trans_le (volume_mono_of_le le)
theorem IsBig.nsmul (hD : D.IsBig) (hm : 0 < m) : (m • D).IsBig :=
  (mul_pos (by positivity) hD).trans_eq (volume_nsmul m D).symm
theorem IsBig.of_le_nsmul (hA : A.IsBig) (le : A ≤ m • D) : D.IsBig :=
  pos_of_mul_pos_right ((hA.mono le).trans_eq (volume_nsmul m D)) (by positivity)
theorem IsBig.exists_mem_sections (big : D.IsBig) (B : CartierBDivisor k K) :
    ∃ m > (0 : ℕ), ∃ f ∈ (m • D - B).sections, f ≠ 0 := by
  obtain ⟨m, hm, pos⟩ :=
    ((eventually_gt_atTop 0).and ((tendsto_volume D (-B)).eventually_const_lt big)).exists
  rw [← sub_eq_add_neg] at pos
  refine ⟨m, hm, Submodule.exists_mem_ne_zero_of_ne_bot fun bot ↦ ?_⟩
  simp [ell, Submodule.finrank_eq_zero.2 bot] at pos
theorem IsBig.exists_nonneg_add (big : A.IsBig) :
    ∃ P, 0 ≤ A + P ∧ ∀ X : CartierBDivisor k K, (X + P).volume = X.volume := by
  obtain ⟨m, hm, h, mem, ne⟩ := big.exists_mem_sections 0
  obtain ⟨P, eq⟩ := (principal k h).exists_nsmul_eq hm
  have effective : 0 ≤ m • (A + P) := by simpa [eq, mem_sections_iff_nonneg ne] using mem
  have same (X : CartierBDivisor k K) : (m • (X + P)).volume = (m • X).volume := by
    rw [smul_add, eq, volume_add_principal ne]
  exact ⟨P, by simpa [le_def, hm, -smul_add] using effective,
    by simpa [volume_nsmul m, hm.ne', -smul_add] using same⟩
theorem IsBig.volume_le_volume_add (big : A.IsBig) (D : CartierBDivisor k K) :
    D.volume ≤ (D + A).volume := by
  obtain ⟨P, nonneg, same⟩ := big.exists_nonneg_add
  rw [← same (D + A), add_assoc]
  exact volume_mono_of_le (by grw [← nonneg, add_zero])
omit n [HasDimension k K n] in
theorem IsBig.exists_mul_mem_sections_nsmul [Algebra.EssFiniteType k K] (big : D.IsBig) {σ : Type}
    [Fintype σ] (x : σ → K) :
    ∃ (m : ℕ) (s : K), s ≠ 0 ∧ ∀ t ∈ insert 1 (Set.range x), t * s ∈ (m • D).sections := by
  obtain ⟨_, _⟩ := exists_hasDimension k K
  obtain ⟨m, -, s, hs, s_ne⟩ := big.exists_mem_sections (poleDivisor k x)
  exact ⟨m, s, s_ne, by simpa [mul_comm s] using mem_sections_sub_poleDivisor.1 hs⟩
theorem IsBig.of_mem_sections (hA : A.IsBig) {f : K} (hf : f ∈ (m • D - A).sections)
    (ne : f ≠ 0) : D.IsBig := by
  have le : A ≤ m • D + principal k f := by
    simpa [mem_sections_iff_nonneg ne, sub_add_eq_add_sub] using hf
  have big : (m • D).IsBig := (hA.mono le).trans_eq (volume_add_principal ne)
  exact big.of_le_nsmul le_rfl
theorem IsBig.add (hD : D.IsBig) (hH : H.IsBig) : (D + H).IsBig :=
  hD.trans_le (hH.volume_le_volume_add D)
theorem IsBig.exists_nsmul_sub (hH : H.IsBig) (D : CartierBDivisor k K) :
    ∃ m > (0 : ℕ), (m • H - D).IsBig := by
  obtain ⟨m, hm, f, hf, ne⟩ := hH.exists_mem_sections (D + H)
  exact ⟨m, hm, hH.of_mem_sections (m := 1) (by simpa [sub_sub] using hf) ne⟩
theorem isBig_poleDivisor {σ : Type} [Fintype σ] {x : σ → K}
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K) :
    (poleDivisor k x).IsBig := by
  have one : 1 ∈ (0 : CartierBDivisor k K).sections := one_mem_sections.2 le_rfl
  have big : (n • poleDivisor k x).IsBig :=
    calc (0 : ℝ) < n.factorial * (0 : CartierBDivisor k K).ell := mod_cast mul_pos n.factorial_pos
          (finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, one⟩, by simp⟩)
      _ ≤ _ := factorial_mul_ell_le_volume algebraic (zero_add _).le
  exact big.of_le_nsmul le_rfl
theorem IsBig.pullback {k₀ F σ : Type} [Field k₀] [Field F] [Algebra k₀ F] [Algebra k₀ k]
    [Algebra F K] [Algebra k₀ K] [IsScalarTower k₀ F K] [IsScalarTower k₀ k K] [Fintype σ]
    [CharZero k₀] [HasDimension k₀ F n] {x : σ → F} {D : CartierBDivisor k₀ F} (hD : D.IsBig)
    (hx : IsTranscendenceBasis k (algebraMap F K ∘ x)) : (pullback k K D).IsBig := by
  obtain ⟨m, -, f, hf, ne⟩ := hD.exists_mem_sections (poleDivisor k₀ x)
  exact (isBig_poleDivisor hx.isAlgebraic).of_mem_sections
    (by simpa using algebraMap_mem_sections_pullback (k' := k) (E := K) hf) (by simpa)
theorem volume_pullback (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] (D : CartierBDivisor k K) :
      (pullback k L D).volume = finrank K L * D.volume := by
  have : CharZero K := Algebra.charZero_of_charZero k K
  have : HasDimension k L n := .of_finite K L
  let e := finBasis K L
  let B := hyperplaneDivisor k e
  have e_mem (i) : e i ∈ B.sections := mem_sections_hyperplaneDivisor i
  have below := (tendsto_volume D 0).const_mul (finrank K L : ℝ)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_volume _ (-B)) below fun m ↦ ?_)
    (le_of_tendsto_of_tendsto' below (tendsto_volume _ B) fun m ↦ ?_)
  ·
    have traces (f) (hf : f ∈ (m • pullback k L D + -B).sections) (i) :
        e.traceDual.repr f i ∈ (m • D).sections := by
      simpa using trace_mem_sections (by simpa using mul_mem_sections hf (e_mem i))
    grw [ell, e.traceDual.finrank_le_card_mul traces, add_zero, Fintype.card_fin, Nat.cast_mul,
      mul_left_comm, mul_div_assoc, ell]
  ·
    have products (c) (hc : c ∈ (m • D).sections) (i) :
        c • e i ∈ (m • pullback k L D + B).sections := by
      simpa [Algebra.smul_def] using
        mul_mem_sections (algebraMap_mem_sections_pullback hc) (e_mem i)
    grw [ell, ell, ← e.linearIndependent.card_mul_finrank_le products, add_zero, Fintype.card_fin,
      Nat.cast_mul, mul_left_comm, ← mul_div_assoc]
open IntermediateField in
theorem IsBig.of_pullback {k' E : Type} [Field k'] [Field E] [Algebra k k'] [Algebra k' E]
    [Algebra K E] [Algebra k E] [IsScalarTower k K E] [IsScalarTower k k' E]
    [Algebra.IsAlgebraic k k'] [Algebra.IsAlgebraic K E] [HasDimension k' E n]
    (big : (CartierBDivisor.pullback k' E D).IsBig) : D.IsBig := by
  have : CharZero k' := Algebra.charZero_of_charZero k k'
  obtain ⟨z, hz⟩ := HasDimension.exists_isTranscendenceBasis k K
  obtain ⟨m, -, g, hg, g_ne⟩ :=
    big.exists_mem_sections (CartierBDivisor.pullback k' E (poleDivisor k z))
  have : HasDimension k K⟮g⟯ n := .of_finite K _
  have mem : AdjoinSimple.gen K g ∈
      (CartierBDivisor.pullback k K⟮g⟯ (m • D - poleDivisor k z)).sections :=
    mem_sections_of_pullback (k' := k') (E := E) hg
  have above : (CartierBDivisor.pullback k K⟮g⟯ D).IsBig :=
    (isBig_poleDivisor hz.algebraMap_comp.isAlgebraic).of_mem_sections
      (by simpa using mem) (by simpa [Subtype.ext_iff])
  simpa [IsBig, volume_pullback, finrank_pos] using above
end FunctionField.CartierBDivisor
end
end

-- Lib.Abelian.Form.MaurerCartan
section
open AlgebraicGeometry TrivSqZeroExt
noncomputable section
variable {K S N : Type} [Field K] [CommRing S] [Algebra K S] [AddCommGroup N] [Module K N]
  [Module S N] [Module Sᵐᵒᵖ N] [IsCentralScalar S N] [IsScalarTower K S N]
  {B M : Type} [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [IsScalarTower K B M]
theorem AlgHom.exists_toTrivSqZeroExt_eq [Algebra B S] [IsScalarTower K B S] [Module B N]
    [IsScalarTower B S N] (ψ : B →ₐ[K] TrivSqZeroExt S N)
    (lifts : ∀ b, (ψ b).fst = algebraMap B S b) :
    ∃ D : Derivation K B N, D.toTrivSqZeroExt S = ψ :=
  ⟨.mk' ((sndHom S N).restrictScalars K ∘ₗ ψ.toLinearMap) (by simp [lifts]),
    AlgHom.ext fun b ↦ TrivSqZeroExt.ext (lifts b).symm rfl⟩
def TrivSqZeroExt.mapSemilinear (φ : B →ₐ[K] S) (f : M →ₛₗ[(φ : B →+* S)] N) :
    TrivSqZeroExt B M →ₐ[K] TrivSqZeroExt S N where
  toFun z := inl (φ z.fst) + inr (f z.snd)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  commutes' _ := by simp [algebraMap_eq_inl']
@[simp] theorem TrivSqZeroExt.mapSemilinear_apply (φ : B →ₐ[K] S)
    (f : M →ₛₗ[(φ : B →+* S)] N) (z : TrivSqZeroExt B M) :
    TrivSqZeroExt.mapSemilinear φ f z = inl (φ z.fst) + inr (f z.snd) := rfl
theorem Algebra.IsEtaleCoordinates.existsUnique_lift_trivSqZeroExt {ι : Type} {u : ι → B}
    (hu : IsEtaleCoordinates K u) (φ : B →ₐ[K] S) (θ : ι → N) :
    ∃! ψ : B →ₐ[K] TrivSqZeroExt S N, (fstHom K S N).comp ψ = φ ∧ ∀ i, (ψ (u i)).snd = θ i := by
  algebraize [φ.toRingHom]
  let : Module B N := .compHom N (algebraMap B S)
  have : IsScalarTower B S N := .of_compHom ..
  have : IsScalarTower K B N := .to₁₂₄ K B S N
  obtain ⟨D, hD⟩ := hu.exists_derivation θ
  refine ⟨D.toTrivSqZeroExt S, ⟨rfl, hD⟩, fun ψ ⟨lifts, value⟩ ↦ ?_⟩
  obtain ⟨D', rfl⟩ := ψ.exists_toTrivSqZeroExt_eq (AlgHom.congr_fun lifts)
  rw [hu.derivation_ext (D := D') fun i ↦ (value i).trans (hD i).symm]
namespace AbelianVariety
variable {A : AbelianVariety K} {U : A.toOver.left.Opens}
  {Z W : A.points (algebraMap K (TrivSqZeroExt S N))} {P : A.points (algebraMap K S)}
theorem PointMem.tangent (hP : PointMem P U) (above : A.mapPoints (fstHom K S N) Z = P) :
    PointMem Z U := by
  subst above
  intro (𝔭 : PrimeSpectrum (TrivSqZeroExt S N)) _
  obtain ⟨𝔮, rfl⟩ : 𝔭 ∈ Set.range (PrimeSpectrum.comap (fstHom K S N).toRingHom) := by
    rw [range_comap_of_surjective _ _ fst_surjective]
    exact 𝔭.isPrime.le_of_pow_le (n := 2) ((kerIdeal_sq S N).le.trans bot_le)
  exact hP (Set.mem_univ 𝔮)
theorem fst_pointValue (hP : PointMem P U) (above : A.mapPoints (fstHom K S N) Z = P) (s) :
    (pointValue Z U s).fst = pointValue P U s :=
  above ▸ (pointValue_mapPoints (hP.tangent above) (fstHom K S N) s).symm
@[simp] theorem mapPoints_fstHom_inlAlgHom (P : A.points (algebraMap K S)) :
    A.mapPoints (fstHom K S N) (A.mapPoints (inlAlgHom K S N) P) = P :=
  (A.mapPoints_mapPoints ..).trans (A.mapPoints_id P)
variable (Z) in
abbrev translateToOrigin := Z - A.mapPoints (inlAlgHom K S N) (A.mapPoints (fstHom K S N) Z)
theorem snd_pointValue_add (hU : PointMem (0 : A.points (algebraMap K S)) U)
    (hZ : A.mapPoints (fstHom K S N) Z = 0) (hW : A.mapPoints (fstHom K S N) W = 0) (s) :
    (pointValue (Z + W) U s).snd = (pointValue Z U s).snd + (pointValue W U s).snd := by
  let X := A.mapPoints ((map (.inl S N N)).restrictScalars K) Z +
    A.mapPoints ((map (.inr S N N)).restrictScalars K) W
  let image (f : N × N →ₗ[S] N) := A.mapPoints ((map f).restrictScalars K) X
  have expand (f) : image f = A.mapPoints ((map (f ∘ₗ .inl S N N)).restrictScalars K) Z +
      A.mapPoints ((map (f ∘ₗ .inr S N N)).restrictScalars K) W := by
    simp only [image, X, map_add, A.mapPoints_mapPoints, map_comp_map]
    rfl
  have identity (Y) : A.mapPoints ((AlgHom.id S (TrivSqZeroExt S N)).restrictScalars K) Y = Y :=
    A.mapPoints_id Y
  have zero : (map (0 : N →ₗ[S] N)).restrictScalars K = (inlAlgHom K S N).comp (fstHom K S N) :=
    AlgHom.ext fun x ↦ by ext <;> simp
  obtain ⟨first, second, sum⟩ :
      image (.fst ..) = Z ∧ image (.snd ..) = W ∧ image (.fst .. + .snd ..) = Z + W := by
    simp [expand, LinearMap.add_comp, identity, zero, ← A.mapPoints_mapPoints, hZ, hW]
  have over_S (f : N →ₗ[S] N × N) :
      (fstHom K S (N × N)).comp ((map f).restrictScalars K) = fstHom K S N := AlgHom.ext (fst_map f)
  have mem : PointMem X U := hU.tangent (by simp [X, A.mapPoints_mapPoints, over_S, hZ, hW])
  have natural (f) : (pointValue (image f) U s).snd = f (pointValue X U s).snd := by
    simp [image, pointValue_mapPoints mem]
  rw [← sum, ← first, ← second, natural, natural, natural, LinearMap.add_apply]
variable (A) in
def tangentCoord : A.points (algebraMap K (TrivSqZeroExt S N)) →+ Fin A.dim → N :=
  .mk' (fun Z j ↦ (pointValue (translateToOrigin Z) _ (A.originChart.coord j)).snd) fun Z W ↦ by
    ext j
    simp only [translateToOrigin, map_add, add_sub_add_comm]
    exact snd_pointValue_add (A.zero_mem_originChart _) (by simp) (by simp) _
variable (A) in
def logDeriv (δ : Derivation K S N) : A.points (algebraMap K S) →+ Fin A.dim → N :=
  A.tangentCoord.comp (A.mapPoints (δ.toTrivSqZeroExt S))
theorem tangentCoord_apply (j) :
    A.tangentCoord Z j = (pointValue (translateToOrigin Z) _ (A.originChart.coord j)).snd := rfl
@[simp] theorem tangentCoord_mapPoints_inlAlgHom (P : A.points (algebraMap K S)) :
    A.tangentCoord (A.mapPoints (inlAlgHom K S N) P) = 0 := by
  rw [← map_zero (A.tangentCoord (S := S))]
  exact funext fun j ↦ by simp only [tangentCoord_apply, translateToOrigin, map_zero,
    mapPoints_fstHom_inlAlgHom, sub_self]
section Naturality
variable (φ : B →ₐ[K] S) (f : M →ₛₗ[(φ : B →+* S)] N) {D : Derivation K B M}
theorem tangentCoord_mapPoints (Z) :
    A.tangentCoord (A.mapPoints (mapSemilinear φ f) Z) = f ∘ A.tangentCoord Z := by
  have image : translateToOrigin (A.mapPoints (mapSemilinear φ f) Z) =
      A.mapPoints (mapSemilinear φ f) (translateToOrigin Z) := by
    simp only [translateToOrigin, map_sub, A.mapPoints_mapPoints]
    exact congrArg (_ - A.mapPoints · Z) (AlgHom.ext (by simp))
  ext l
  rw [tangentCoord_apply, image,
    pointValue_mapPoints ((A.zero_mem_originChart _).tangent (by simp))]
  simp [tangentCoord_apply]
theorem logDeriv_mapPoints {δ : Derivation K S N} (commutes : ∀ b, δ (φ b) = f (D b)) (P) :
    A.logDeriv δ (A.mapPoints φ P) = f ∘ A.logDeriv D P := by
  have square : (δ.toTrivSqZeroExt S).comp φ =
      (mapSemilinear φ f).comp (D.toTrivSqZeroExt B) := AlgHom.ext (by simp [commutes])
  simp only [logDeriv, AddMonoidHom.comp_apply, ← A.tangentCoord_mapPoints φ f,
    A.mapPoints_mapPoints, square]
end Naturality
theorem logDeriv_mapPoints_eq_zero (φ : B →ₐ[K] S) {δ : Derivation K S N}
    (constant : ∀ b, δ (φ b) = 0) (P) : A.logDeriv δ (A.mapPoints φ P) = 0 :=
  A.logDeriv_mapPoints φ 0 (D := (0 : Derivation K B B)) constant P
theorem existsUnique_tangentCoord_eq (P : A.points (algebraMap K S)) (θ : Fin A.dim → N) :
    ∃! Z, A.mapPoints (fstHom K S N) Z = P ∧ A.tangentCoord Z = θ := by
  have hU := A.originChart.isAffineOpen
  have origin := A.zero_mem_originChart (algebraMap K S)
  obtain ⟨ψ, ⟨lifts, value⟩, unique⟩ :=
    A.originChart.etale.existsUnique_lift_trivSqZeroExt (valueAlgHom origin) θ
  have at_origin : ∃! E, A.mapPoints (fstHom K S N) E = 0 ∧
      ∀ j, (pointValue E _ (A.originChart.coord j)).snd = θ j := by
    refine ⟨A.mapPoints ψ (universalPoint hU), ⟨?_, ?_⟩, fun E ⟨above, moves⟩ ↦ ?_⟩
    · rw [A.mapPoints_mapPoints, lifts, mapPoints_universalPoint]
    · simp [value]
    · have values : valueAlgHom (origin.tangent above) = ψ :=
        unique _ ⟨AlgHom.ext (by simp [fst_pointValue origin above]), by simpa⟩
      rw [← values, mapPoints_universalPoint]
  let shift := Equiv.subRight (A.mapPoints (inlAlgHom K S N) P)
  refine (shift.existsUnique_congr fun Z ↦ ?_).2 at_origin
  simp +contextual [shift, sub_eq_zero, funext_iff, tangentCoord_apply, translateToOrigin]
variable (hU : IsAffineOpen U)
theorem exists_logDeriv_eq : ∃ V : Derivation K _ (Fin A.dim → Γ(A.toOver.left, U)),
    A.logDeriv V (universalPoint hU) = (Pi.single · 1) := by
  obtain ⟨Z, ⟨above, moves⟩, -⟩ :=
    A.existsUnique_tangentCoord_eq (universalPoint hU) fun l ↦ Pi.single l (1 : Γ(A.toOver.left, U))
  have mem := pointMem_universalPoint hU
  let values := valueAlgHom (mem.tangent above)
  obtain ⟨V, graph : V.toTrivSqZeroExt _ = values⟩ :=
    values.exists_toTrivSqZeroExt_eq (by simp [values, fst_pointValue mem above])
  have derivative : A.mapPoints (V.toTrivSqZeroExt _) (universalPoint hU) = Z := by
    rw [graph, mapPoints_universalPoint]
  exact ⟨V, (congrArg A.tangentCoord derivative).trans moves⟩
variable (A) in
def invariantVectorFieldOn (l : Fin A.dim) : Derivation K Γ(A.toOver.left, U) Γ(A.toOver.left, U) :=
  (LinearMap.proj l).compDer (A.exists_logDeriv_eq hU).choose
variable {θ : Fin A.dim → N} (hP : PointMem P U)
  (above : A.mapPoints (fstHom K S N) Z = P)
include hP above
theorem snd_pointValue_eq_sum (s) : (pointValue Z U s).snd =
    ∑ l, pointValue P U (A.invariantVectorFieldOn hU l s) • A.tangentCoord Z l := by
  let V := (A.exists_logDeriv_eq hU).choose
  have universal : A.tangentCoord (A.mapPoints (V.toTrivSqZeroExt _) (universalPoint hU)) =
    (Pi.single · 1) := (A.exists_logDeriv_eq hU).choose_spec
  let φ := valueAlgHom hP
  let f : (Fin A.dim → _) →ₛₗ[(φ : Γ(A.toOver.left, U) →+* S)] N :=
    { toFun a := ∑ l, φ (a l) • A.tangentCoord Z l
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, mul_smul] }
  let j := (mapSemilinear φ f).comp (V.toTrivSqZeroExt _)
  have base : (fstHom K S N).comp j = φ := AlgHom.ext (by simp [j])
  have image : A.mapPoints j (universalPoint hU) = Z := by
    refine (A.existsUnique_tangentCoord_eq P _).unique ⟨?_, ?_⟩ ⟨above, rfl⟩
    · rw [A.mapPoints_mapPoints, base, mapPoints_universalPoint]
    · rw [← A.mapPoints_mapPoints, tangentCoord_mapPoints, universal]
      exact funext (by simp [f, Pi.single_apply])
  calc (pointValue Z U s).snd = f (V s) := by simp [← image, j]
    _ = _ := by simp [f, invariantVectorFieldOn, V, φ]
theorem tangentCoord_eq_iff : A.tangentCoord Z = θ ↔
    ∀ s, (pointValue Z U s).snd = ∑ l, pointValue P U (A.invariantVectorFieldOn hU l s) • θ l := by
  refine ⟨fun eq s ↦ by rw [A.snd_pointValue_eq_sum hU hP above, eq], fun derivative ↦ ?_⟩
  obtain ⟨W, ⟨W_above, rfl⟩, -⟩ := A.existsUnique_tangentCoord_eq P θ
  refine congrArg _ (points_ext hU (hP.tangent above) (hP.tangent W_above) fun s ↦ ?_)
  ext
  · rw [fst_pointValue hP above, fst_pointValue hP W_above]
  · rw [derivative, A.snd_pointValue_eq_sum hU hP W_above]
end AbelianVariety
end
end

-- Lib.Abelian.Form.InvariantField
section
open AlgebraicGeometry FunctionField IsScalarTower Matrix TrivSqZeroExt
noncomputable section
variable {K S F Ω : Type} [Field K] [CommRing S] [Algebra K S] [Field F] [Algebra K F] [Field Ω]
  [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] {A : AbelianVariety K}
namespace AbelianVariety
variable {U : A.toOver.left.Opens} (hU : IsAffineOpen U)
  {P : A.points (algebraMap K S)} {θ : Fin A.dim → S}
theorem logDeriv_eq_iff (hP : PointMem P U) {δ : Derivation K S S} : A.logDeriv δ P = θ ↔
    ∀ s, δ (pointValue P U s) = ∑ l, θ l * pointValue P U (A.invariantVectorFieldOn hU l s) := by
  have reduction : (fstHom K S S).comp (δ.toTrivSqZeroExt S) = .id K S := AlgHom.ext (by simp)
  refine (A.tangentCoord_eq_iff hU hP ?_).trans (by simp [pointValue_mapPoints hP, mul_comm])
  rw [A.mapPoints_mapPoints, reduction, A.mapPoints_id]
theorem exists_logDeriv_eq_sum (hU : IsAffineOpen U) {ι : Type} [Fintype ι]
    {x : ι → Γ(A.toOver.left, U)} (generate : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (j) : ∃ c : ι → Γ(A.toOver.left, U), ∀ (S : Type) [CommRing S] [Algebra K S]
      (δ : Derivation K S S) (P : A.points (algebraMap K S)), PointMem P U →
      A.logDeriv δ P j = ∑ l, pointValue P U (c l) * δ (pointValue P U (x l)) := by
  let B := Γ(A.toOver.left, U)
  let : Module Bᵐᵒᵖ Ω[B⁄K] := .compHom _ (RingEquiv.toOpposite B).symm.toRingHom
  have : IsCentralScalar B Ω[B⁄K] := ⟨fun _ _ ↦ rfl⟩
  let d := KaehlerDifferential.D K B
  let η := A.logDeriv d (universalPoint hU)
  have span : Submodule.span B (.range fun l ↦ d (x l)) = ⊤ :=
    KaehlerDifferential.eq_top_of_forall_D_mem <| generate.forall.2 fun p ↦ by
      rw [d.map_aeval_eq_sum_pderiv]
      exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨c, expansion : ∑ l, c l • d (x l) = η j⟩ :=
    (Submodule.mem_span_range_iff_exists_fun B).1 (span.ge trivial)
  refine ⟨c, fun S _ _ δ P mem ↦ ?_⟩
  algebraize [(valueAlgHom mem).toRingHom]
  let f := (δ.compAlgebraMap B).liftKaehlerDifferential
  have value (s : B) : algebraMap B S s = pointValue P U s := valueAlgHom_apply mem s
  have natural : A.logDeriv δ P = f ∘ η := by
    rw [← mapPoints_universalPoint hU mem]
    exact A.logDeriv_mapPoints _ { f with map_smul' := by simp [Algebra.smul_def, value, B] }
      (by simp [f, d, value]) _
  calc A.logDeriv δ P j = f (η j) := congrFun natural j
    _ = f (∑ l, c l • d (x l)) := congrArg f expansion.symm
    _ = _ := by simp [f, d, Algebra.smul_def, value, B]
theorem isUnit_jacobian {x} (etale : Algebra.IsEtaleCoordinates K x) :
    IsUnit (jacobian (A.invariantVectorFieldOn hU) x) := by
  let μ := of fun i ↦ A.logDeriv (partials K x i) (universalPoint hU)
  have chain : jacobian (partials K x) x = jacobian (A.invariantVectorFieldOn hU) x * μ.det :=
    jacobian_comp_eq_mul_det (.id K _)
      (fun i ↦ by simpa [μ] using (logDeriv_eq_iff hU (pointMem_universalPoint hU)).1 rfl) x
  refine .of_mul_eq_one μ.det ?_
  rw [← chain, etale.jacobian_eq_det, ← etale.coe_basis, Module.Basis.det_self]
theorem mem_range_pointOfEmbedding_of_det_ne_zero [CharZero K] {δ : Fin A.dim → Derivation K Ω Ω}
    {P : A.points (algebraMap K Ω)} {μ : Matrix (Fin A.dim) (Fin A.dim) Ω}
    (moves : ∀ i, A.logDeriv (δ i) P = μ.row i) (ne : μ.det ≠ 0) :
    P ∈ Set.range A.pointOfEmbedding := by
  obtain ⟨U, hU, hP, x, etale⟩ := nonempty_etaleChart P
  have chain : jacobian δ (valueAlgHom hP ∘ x) =
      valueAlgHom hP (jacobian (A.invariantVectorFieldOn hU) x) * μ.det :=
    jacobian_comp_eq_mul_det _ (fun i ↦ by simpa using (logDeriv_eq_iff hU hP).1 (moves i)) x
  have independent : AlgebraicIndependent K (valueAlgHom hP ∘ x) :=
    Derivation.algebraicIndependent_of_det_ne_zero δ
      (chain.trans_ne (mul_ne_zero ((isUnit_jacobian hU etale).map _).ne_zero ne))
  have := hP.nonempty
  exact (mem_range_pointOfEmbedding_iff hU hP).2
    (etale.isTranscendenceBasis.injective_of_algebraicIndependent_comp independent)
variable (A) in
theorem exists_derivation_logDeriv_eq_single (l : Fin A.dim) : ∃ V :
    Derivation K A.functionField A.functionField,
    A.logDeriv V (A.pointOfEmbedding (.id K _)) = Pi.single l 1 := by
  obtain ⟨U, hU, mem⟩ := (A.pointOfEmbedding (.id K _)).exists_isAffineOpen_pointMem
  have := mem.nonempty
  let B := Γ(A.toOver.left, U)
  have := functionField_isFractionRing_of_isAffineOpen _ _ hU
  have : Algebra.FormallySmooth B A.functionField := .of_isLocalization (nonZeroDivisors B)
  obtain ⟨V, extension :
      ∀ s, V (algebraMap B _ s) = algebraMap B _ (A.invariantVectorFieldOn hU l s)⟩ :=
    Algebra.FormallySmooth.exists_derivation_extension A.functionField
      ((Algebra.linearMap B A.functionField).compDer (A.invariantVectorFieldOn hU l))
  exact ⟨V, (A.logDeriv_eq_iff hU mem).2 fun s ↦ by
    simpa [pointValue_pointOfEmbedding, Pi.single_apply] using! extension s⟩
variable (A) in
def invariantVectorField (l : Fin A.dim) : Derivation K A.functionField A.functionField :=
  (A.exists_derivation_logDeriv_eq_single l).choose
variable (A) in
theorem logDeriv_invariantVectorField (l : Fin A.dim) :
    A.logDeriv (A.invariantVectorField l) (A.pointOfEmbedding (.id K _)) = Pi.single l 1 :=
  (A.exists_derivation_logDeriv_eq_single l).choose_spec
theorem invariantVectorField_germToFunctionField [Nonempty U] (l : Fin A.dim)
    (s : Γ(A.toOver.left, U)) :
    A.invariantVectorField l (A.toOver.left.germToFunctionField U s) =
      A.toOver.left.germToFunctionField U (A.invariantVectorFieldOn hU l s) := by
  simpa [pointValue_pointOfEmbedding, Pi.single_apply] using!
    (A.logDeriv_eq_iff hU (pointMem_pointOfEmbedding _)).1 (A.logDeriv_invariantVectorField l) s
theorem logDeriv_pointOfEmbedding_eq_iff {χ : A.functionField →ₐ[K] Ω} {δ : Derivation K Ω Ω} {θ} :
    A.logDeriv δ (A.pointOfEmbedding χ) = θ ↔
      ∀ f, δ (χ f) = ∑ l, θ l * χ (A.invariantVectorField l f) := by
  refine ⟨fun eq f ↦ ?_, fun eq ↦ ?_⟩
  · obtain ⟨U, hU, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
    simpa [pointValue_pointOfEmbedding, invariantVectorField_germToFunctionField hU] using
      (logDeriv_eq_iff hU (pointMem_pointOfEmbedding χ)).1 eq s
  · obtain ⟨U, hU, mem⟩ := (A.pointOfEmbedding χ).exists_isAffineOpen_pointMem
    have := mem.nonempty
    simp [logDeriv_eq_iff hU mem, pointValue_pointOfEmbedding, eq,
      invariantVectorField_germToFunctionField hU]
theorem mul_jacobian_eq_mul_det {χ : A.functionField →ₐ[K] Ω} {δ : Fin A.dim → Derivation K Ω Ω}
    {μ : Matrix (Fin A.dim) (Fin A.dim) Ω}
    (moves : ∀ i, A.logDeriv (δ i) (A.pointOfEmbedding χ) = μ.row i) {ψ : A.functionField} {x κ}
    (value : formPairing A.invariantVectorField (ψ • topWedge K x) = algebraMap K _ κ) :
    χ ψ * jacobian δ (χ ∘ x) = algebraMap K Ω κ * μ.det := by
  rw [jacobian_comp_eq_mul_det χ fun i ↦ A.logDeriv_pointOfEmbedding_eq_iff.1 (moves i),
    ← χ.commutes, ← value, map_smul, formPairing_topWedge, smul_eq_mul, map_mul, mul_assoc]
  rfl
theorem exists_derivation_extension_logDeriv_eq [CharZero K] {χ : A.functionField →ₐ[K] Ω}
    {x : Fin A.dim → A.functionField} (generic : AlgebraicIndependent F (χ ∘ x))
    (D : Derivation K F F) (θ : Fin A.dim → Ω) :
    ∃ δ : Derivation K Ω Ω, δ.Extends D ∧ A.logDeriv δ (A.pointOfEmbedding χ) = θ := by
  have := Algebra.charZero_of_charZero K F
  algebraize [χ.toRingHom]
  let V := ∑ l, θ l • (Algebra.linearMap _ Ω).compDer (A.invariantVectorField l)
  obtain ⟨δ, extension, value⟩ := D.exists_extends generic fun j ↦ V (x j)
  have basis : IsTranscendenceBasis K x := isTranscendenceBasis_of_algebraicIndependent
    ((generic.restrictScalars (algebraMap K F).injective).of_comp χ)
  have agree : δ.compAlgebraMap _ = V := derivation_ext basis value
  exact ⟨δ, extension,
    A.logDeriv_pointOfEmbedding_eq_iff.2 fun f ↦ congr($agree f).trans (by simp [V]; rfl)⟩
variable [CharZero K]
theorem add_mem_range_pointOfEmbedding (P : A.points (algebraMap K F))
    {χ : A.functionField →ₐ[K] Ω} {x : Fin A.dim → A.functionField}
    (generic : AlgebraicIndependent F (χ ∘ x)) :
    A.mapPoints (toAlgHom K F Ω) P + A.pointOfEmbedding χ ∈ Set.range A.pointOfEmbedding := by
  choose δ constant moves using fun l ↦
    A.exists_derivation_extension_logDeriv_eq generic 0 (Pi.single l 1)
  have rest (l) : A.logDeriv (δ l) (A.mapPoints (toAlgHom K F Ω) P) = 0 :=
    A.logDeriv_mapPoints_eq_zero _ (fun f ↦ by simpa using constant l f) P
  exact A.mem_range_pointOfEmbedding_of_det_ne_zero (δ := δ) (μ := 1)
    (fun l ↦ by simp [rest, moves, ← diagonal_one, row_diagonal]) (by simp)
variable (A) in
theorem nsmul_mem_range_pointOfEmbedding {n : ℕ} (hn : n ≠ 0) :
    n • A.pointOfEmbedding (.id K A.functionField) ∈ Set.range A.pointOfEmbedding := by
  have : CharZero A.functionField := Algebra.charZero_of_charZero K _
  refine A.mem_range_pointOfEmbedding_of_det_ne_zero (δ := A.invariantVectorField)
    (μ := .diagonal fun _ ↦ n) (fun l ↦ ?_) (by simp [hn])
  rw [map_nsmul, A.logDeriv_invariantVectorField, Matrix.row_diagonal, ← Pi.single_smul,
    nsmul_one]
variable (A) in
def nsmulPullback {n : ℕ} (hn : n ≠ 0) : A.functionField →ₐ[K] A.functionField :=
  (A.nsmul_mem_range_pointOfEmbedding hn).choose
theorem pointOfEmbedding_comp_nsmulPullback {n : ℕ} (hn : n ≠ 0) (a : _ →ₐ[K] Ω) :
    A.pointOfEmbedding (a.comp (A.nsmulPullback hn)) = n • A.pointOfEmbedding a := by
  rw [← A.mapPoints_pointOfEmbedding, nsmulPullback,
    (A.nsmul_mem_range_pointOfEmbedding hn).choose_spec, map_nsmul, A.mapPoints_pointOfEmbedding,
    a.comp_id]
end AbelianVariety
end
end

-- Lib.Abelian.Analytic.ComplexPoints
section
open AlgebraicGeometry CategoryTheory Filter Topology
noncomputable section
namespace AbelianVariety
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
theorem exists_nsmul_eq {n : ℕ} (hn : n ≠ 0) (P : A.points (algebraMap K ℂ)) : ∃ Q, n • Q = P := by
  obtain ⟨χ, multiple⟩ := nsmul_mem_range_pointOfEmbedding A hn
  obtain ⟨U, hU, mem⟩ := P.exists_isAffineOpen_pointMem
  have := mem.nonempty
  have generic := pointMem_pointOfEmbedding (U := U) χ
  have injective := (mem_range_pointOfEmbedding_iff hU generic).1 ⟨χ, rfl⟩
  obtain ⟨φ, value⟩ := (valueAlgHom generic).exists_placeOver (valueAlgHom mem)
    fun s zero ↦ by rw [(map_eq_zero_iff _ injective).1 zero, map_zero]
  have reduces : A.reduction φ (A.pointOfEmbedding χ) = P := by
    simpa only [mapPoints_universalPoint] using reduction_mapPoints _ value (universalPoint hU)
  exact ⟨_, by rw [← reduces, multiple, map_nsmul]⟩
instance : TopologicalSpace (A.points (algebraMap K ℂ)) :=
  .generateFrom {T | ∃ U s O, IsOpen O ∧ T = {P | PointMem P U ∧ pointValue P U s ∈ O}}
theorem tendsto_nhds_iff {I : Type} {l : Filter I} {p : I → _} {P : A.points (algebraMap K ℂ)} :
    Tendsto p l (𝓝 P) ↔ ∀ U, PointMem P U → (∀ᶠ i in l, PointMem (p i) U) ∧
      ∀ s, Tendsto (fun i ↦ pointValue (p i) U s) l (𝓝 (pointValue P U s)) := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.trans
    ⟨fun near U mem ↦ ⟨?_, fun s ↦ tendsto_nhds.2 fun O isOpen value ↦ ?_⟩, ?_⟩
  ·
    exact mem_of_superset (near _ ⟨U, 0, _, isOpen_univ, rfl⟩ ⟨mem, trivial⟩) fun _ ↦ And.left
  ·
    exact mem_of_superset (near _ ⟨U, s, O, isOpen, rfl⟩ ⟨mem, value⟩) fun _ ↦ And.right
  ·
    rintro near _ ⟨U, s, O, isOpen, rfl⟩ ⟨mem, value⟩
    exact (near U mem).1.and ((near U mem).2 s (isOpen.mem_nhds value))
theorem EtaleChart.exists_injOn_coord {P : A.points (algebraMap K ℂ)} (c : EtaleChart P) :
    ∃ T ∈ 𝓝 P, T.InjOn (pointValue · c.U ∘ c.coord) := by
  obtain ⟨T, hT, injective⟩ := isLocallyInjective_iff_nhds.1
    c.etale.domain.isLocalHomeomorph.isLocallyInjective (valueAlgHom c.mem)
  obtain ⟨V, hV, subset⟩ := (mem_nhds_induced ..).1 hT
  have near : ∀ᶠ Q in 𝓝 P, ∃ mem : PointMem Q c.U, valueAlgHom mem ∈ T := by
    obtain ⟨inside, values⟩ := tendsto_nhds_iff.1 tendsto_id _ c.mem
    filter_upwards [inside, tendsto_pi_nhds.2 values (by simpa using hV)] with Q mem mem_V
    exact ⟨mem, subset (by simpa using mem_V)⟩
  refine ⟨_, near, fun Q ⟨hQ, Q_mem⟩ R ⟨hR, R_mem⟩ same ↦ ?_⟩
  have eq : valueAlgHom hQ = valueAlgHom hR := injective Q_mem R_mem (by simpa using! same)
  exact points_ext c.isAffineOpen hQ hR fun s ↦ by simpa using congr($eq s)
instance : CompactSpace (A.points (algebraMap K ℂ)) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ ↦ ?_⟩
  let Ω := 𝒰.Product fun _ ↦ ℂ
  let : Algebra K Ω := (𝒰.classOf.comp (algebraMap K (_ → ℂ))).toAlgebra
  have fixes (a) : algebraMap K Ω a ∈ 𝒰.limit.ring ∧
      𝒰.limit.toSpecialization (algebraMap K Ω a) = algebraMap K ℂ a :=
    𝒰.tendsto_iff_limit.1 tendsto_const_nhds
  let φ : FunctionField.PlaceOver K Ω ℂ :=
    { 𝒰.limit with
      algebraMap_mem a := (fixes a).1
      hom_algebraMap a := (𝒰.limit.toSpecialization_coe _).symm.trans (fixes a).2 }
  have : IsNoetherian A.toOver.left := A.toOver.hom.isNoetherian_source
  let p (Q : A.points (algebraMap K ℂ)) := Q.toMul.left
  have over_K : limitPoint 𝒰 p ≫ A.toOver.hom = Spec.algebraMap K Ω := by
    simpa only [← limitPoint_comp, p, Over.w, Category.comp_id] using!
      limitPoint_specMap_comp (fun _ ↦ algebraMap K ℂ) (𝟙 _)
  let Ξ : A.points (algebraMap K Ω) := .ofMul (Over.homMk _ over_K)
  refine ⟨A.reduction φ Ξ, trivial, tendsto_nhds_iff.2 fun U near ↦ ?_⟩
  obtain ⟨mem, limit⟩ := near.of_reduction
  simp only [pointMem_iff_closedPoint_mem] at mem ⊢
  refine ⟨limitPoint_mem_iff.1 mem, fun s ↦ 𝒰.tendsto_iff_limit.2 ?_⟩
  have value : pointValue Ξ U s = 𝒰.classOf (pointValue · U s) := sectionValue_limitPoint mem s
  exact value ▸ limit s
end AbelianVariety
end
end

-- Lib.Abelian.Analytic.Exponential
section
open AlgebraicGeometry Filter Metric Topology TrivSqZeroExt
noncomputable section
def analyticAtSubalgebra (𝕜 K : Type) {E : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [Field K]
    [Algebra K ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (z : E) : Subalgebra K (E → ℂ) where
  carrier := {f | AnalyticAt 𝕜 f z}
  mul_mem' := .mul; add_mem' := .add
  algebraMap_mem' _ := analyticAt_const
variable {K E : Type} [Field K] [Algebra K ℂ] [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
def analyticAtSubalgebra.firstJet :
    analyticAtSubalgebra ℂ K z →ₐ[K] TrivSqZeroExt ℂ (E →L[ℂ] ℂ) where
  toFun f := (f.1 z, fderiv ℂ f.1 z)
  map_one' := TrivSqZeroExt.ext rfl (fderiv_const_apply 1)
  map_zero' := TrivSqZeroExt.ext rfl (fderiv_const_apply 0)
  map_add' f g := TrivSqZeroExt.ext rfl (fderiv_add f.2.differentiableAt g.2.differentiableAt)
  map_mul' f g := TrivSqZeroExt.ext rfl (fderiv_mul' f.2.differentiableAt g.2.differentiableAt)
  commutes' _ := TrivSqZeroExt.ext rfl (fderiv_const_apply _)
namespace AbelianVariety
open analyticAtSubalgebra
open Subalgebra (eval)
variable {A : AbelianVariety K} {p q : E → A.points (algebraMap K ℂ)}
  {θ : E →L[ℂ] Fin A.dim → ℂ}
variable (A p) in
def HasLogDerivAt (z : E) (θ : E →L[ℂ] Fin A.dim → ℂ) : Prop :=
  ∃ Q : A.points (algebraMap K (analyticAtSubalgebra ℂ K z)),
    (fun w ↦ A.mapPoints (eval w) Q) =ᶠ[𝓝 z] p ∧
      A.tangentCoord (A.mapPoints firstJet Q) = (.proj · ∘L θ)
namespace HasLogDerivAt
variable (hp : A.HasLogDerivAt p z θ)
include hp
omit hp in
theorem sum {ι : Type} [Fintype ι] {p : ι → _} {θ : ι → _}
    (hp : ∀ i, A.HasLogDerivAt (p i) z (θ i)) :
    A.HasLogDerivAt (∑ i, p i) z (∑ i, θ i) := by
  choose P hP moves using hp
  exact ⟨∑ i, P i, (eventually_all.2 hP).mono (by simp +contextual), by ext; simp [moves]⟩
theorem const_add (P) : A.HasLogDerivAt (P + p ·) z θ := by
  obtain ⟨Q, hQ, moves⟩ := hp
  let ι := (Pi.constAlgHom K E ℂ).codRestrict (analyticAtSubalgebra ℂ K z) fun _ ↦ analyticAt_const
  have value (w) : (eval w).comp ι = .id K ℂ := rfl
  have jet : firstJet.comp ι = inlAlgHom .. :=
    AlgHom.ext fun a ↦ TrivSqZeroExt.ext rfl (fderiv_const_apply a)
  refine ⟨A.mapPoints ι P + Q, hQ.mono fun w eq ↦ ?values, ?velocity⟩
  case values => simp [← eq, A.mapPoints_mapPoints, value, A.mapPoints_id]
  case velocity => simp [A.mapPoints_mapPoints, jet, moves]
theorem congr (eq : p =ᶠ[𝓝 z] q) : A.HasLogDerivAt q z θ :=
  hp.imp fun _ ⟨value, moves⟩ ↦ ⟨value.trans eq, moves⟩
theorem comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : F → E}
    {φ' : F →L[ℂ] E} {w : F} (eq : φ w = z) (hφ : HasFDerivAt φ φ' w)
    (analytic : AnalyticAt ℂ φ w := by fun_prop) : A.HasLogDerivAt (p ∘ φ) w (θ ∘L φ') := by
  subst eq
  obtain ⟨Q, hQ, moves⟩ := hp
  let pull : analyticAtSubalgebra ℂ K (φ w) →ₐ[K] analyticAtSubalgebra ℂ K w :=
    (AlgHom.pi (eval <| φ ·)).codRestrict _ fun f ↦ f.2.comp analytic
  let push : TrivSqZeroExt ℂ (E →L[ℂ] ℂ) →ₐ[K] TrivSqZeroExt ℂ (F →L[ℂ] ℂ) :=
    mapSemilinear (.id K ℂ) (φ'.precomp ℂ).toLinearMap
  have push_apply (a ℓ) : push (a, ℓ) = (a, ℓ ∘L φ') := Prod.ext (add_zero _) (zero_add _)
  have jet : firstJet.comp pull = push.comp firstJet := AlgHom.ext fun f ↦ by
    have chain : fderiv ℂ (f.1 ∘ φ) w = fderiv ℂ f.1 (φ w) ∘L φ' :=
      (f.2.differentiableAt.hasFDerivAt.comp w hφ).fderiv
    exact (congrArg (f.1 (φ w), ·) chain).trans (push_apply ..).symm
  refine ⟨A.mapPoints pull Q, ?values, ?velocity⟩
  case values => simpa only [A.mapPoints_mapPoints] using! hQ.comp_tendsto hφ.continuousAt
  case velocity =>
    rw [A.mapPoints_mapPoints, jet, ← A.mapPoints_mapPoints]
    exact (tangentCoord_mapPoints ..).trans (congrArg ((· ∘L φ') ∘ ·) moves)
variable {U : A.toOver.left.Opens} (mem : PointMem (p z) U) (s : Γ(A.toOver.left, U))
include mem
theorem analyticAt_and_fderiv_eq : AnalyticAt ℂ (fun w ↦ pointValue (p w) U s) z ∧
    ∀ (hU : IsAffineOpen U) v, fderiv ℂ (fun w ↦ pointValue (p w) U s) z v =
      ∑ l, pointValue (p z) U (A.invariantVectorFieldOn hU l s) * θ v l := by
  obtain ⟨Q, hQ, moves⟩ := hp
  have mem_Q : PointMem (A.mapPoints (eval z) Q) U := by rwa [hQ.eq_of_nhds]
  obtain ⟨a, d, d_ne : d.1 z ≠ 0, fraction⟩ := mem_Q.exists_pointValue_mul_eq s
  have product : ∀ᶠ w in 𝓝 z, d.1 w ≠ 0 ∧ pointValue (p w) U s * d.1 w = a.1 w := by
    filter_upwards [hQ, d.2.continuousAt.eventually_ne d_ne] with w eq ne
    exact ⟨ne, by simpa only [← eq] using! (fraction (eval w) ne.isUnit).2⟩
  have analytic : AnalyticAt ℂ (fun w ↦ pointValue (p w) U s) z :=
    (a.2.div d.2 d_ne).congr (product.mono fun w ⟨ne, eq⟩ ↦ div_eq_of_eq_mul ne eq.symm)
  refine ⟨analytic, fun hU v ↦ ?_⟩
  let g : analyticAtSubalgebra ℂ K z := ⟨_, analytic⟩
  let Z := A.mapPoints firstJet Q
  have unit : IsUnit (firstJet d) := isUnit_iff_isUnit_fst.2 d_ne.isUnit
  have near : (g * d).1 =ᶠ[𝓝 z] a.1 := product.mono fun _ ↦ And.right
  have jet : firstJet g = pointValue Z U s := unit.mul_right_cancel <|
    calc firstJet g * firstJet d = firstJet (g * d) := (map_mul ..).symm
      _ = firstJet a := TrivSqZeroExt.ext near.eq_of_nhds near.fderiv_eq
      _ = pointValue Z U s * firstJet d := (fraction _ unit).2.symm
  have above : A.mapPoints (fstHom ..) Z = p z := (A.mapPoints_mapPoints ..).trans hQ.eq_of_nhds
  calc fderiv ℂ g.1 z v = (pointValue Z U s).snd v := congr(($jet).snd v)
    _ = _ := by simp [(A.tangentCoord_eq_iff hU mem above).1 moves s]
theorem eventually_pointMem : ∀ᶠ w in 𝓝 z, PointMem (p w) U := by
  have mem_iff (w) : PointMem (p w) U ↔ pointValue (p w) U 1 ≠ 0 := by
    rw [← pointMem_basicOpen, Scheme.basicOpen_one]
  simpa only [mem_iff] using
    (hp.analyticAt_and_fderiv_eq mem 1).1.continuousAt.eventually_ne ((mem_iff z).1 mem)
end HasLogDerivAt
theorem eventually_sub_eq (hp : ∀ᶠ w in 𝓝 z, A.HasLogDerivAt p w θ)
    (hq : ∀ᶠ w in 𝓝 z, A.HasLogDerivAt q w θ) : ∀ᶠ w in 𝓝 z, (p - q) w = (p - q) z := by
  have rest : ∀ᶠ w in 𝓝 z, A.HasLogDerivAt (p - q) w 0 := by
    filter_upwards [hp, hq] with w ⟨P, hP, moves_P⟩ ⟨Q, hQ, moves_Q⟩
    exact ⟨P - Q, by simpa only [map_sub] using! hP.sub hQ, by ext; simp [moves_P, moves_Q]⟩
  set d := p - q
  obtain ⟨U, hU, mem⟩ := (d z).exists_isAffineOpen_pointMem
  obtain ⟨r, r_pos, near⟩ :=
    eventually_nhds_iff_ball.1 (rest.and (rest.self_of_nhds.eventually_pointMem mem))
  choose rest inside using near
  filter_upwards [ball_mem_nhds z r_pos] with w hw
  refine points_ext hU (inside w hw) mem fun s ↦ ?_
  choose analytic derivative using fun x hx ↦ (rest x hx).analyticAt_and_fderiv_eq (inside x hx) s
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun x hx ↦ (analytic x hx).differentiableWithinAt)
    (fun x hx ↦ ContinuousLinearMap.ext (by simp [derivative x hx hU])) hw (mem_ball_self r_pos)
theorem eq_of_hasLogDerivAt (hp : ∀ w, A.HasLogDerivAt p w θ) (hq : ∀ w, A.HasLogDerivAt q w θ)
    (origin : p 0 = q 0) (w) : p w = q w := by
  have constant : IsLocallyConstant (p - q) := (IsLocallyConstant.iff_eventually_eq _).2 fun _ ↦
    eventually_sub_eq (.of_forall hp) (.of_forall hq)
  simpa [origin, sub_eq_zero] using constant.apply_eq_of_preconnectedSpace w 0
theorem exists_addMonoidHom_hasLogDerivAt (near : ∀ᶠ w in 𝓝 0, A.HasLogDerivAt p w θ) :
    ∃ G : E →+ A.points (algebraMap K ℂ), ∀ z, A.HasLogDerivAt G z θ := by
  let r (a) := p ∘ (· - a)
  have translate (a) : ∀ᶠ w in 𝓝 a, A.HasLogDerivAt (r a) w θ :=
    ((tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually near).mono
      fun w hw ↦ hw.comp (by rfl) ((hasFDerivAt_id w).sub_const a)
  have agree (a) : ∀ᶠ x in 𝓝 a, ∃ P : A.points (algebraMap K ℂ), r a =ᶠ[𝓝 x] P +ᵥ r x :=
    (translate a).eventually_nhds.mono fun x near ↦
      ⟨_, (eventually_sub_eq near (translate x)).mono fun _ ↦ eq_add_of_sub_eq⟩
  obtain ⟨F, glued⟩ :=
    exists_forall_eventuallyEq_vadd (fun _ _ eq ↦ add_eq_right.1 eq.eq_of_nhds) agree
  let G := (-F 0 + F ·)
  have moves (z) : A.HasLogDerivAt G z θ :=
    (glued z).elim fun P eq ↦ (((translate z).self_of_nhds.const_add P).congr eq.symm).const_add _
  have shifted (w z) : A.HasLogDerivAt (G ∘ (w + ·)) z θ :=
    (moves _).comp rfl ((hasFDerivAt_id z).const_add w)
  exact ⟨.mk' G fun w ↦
    eq_of_hasLogDerivAt (shifted w) (fun z ↦ (moves z).const_add (G w)) (by simp [G]), moves⟩
variable (A)
theorem exists_oneParameterSubgroup (l : Fin A.dim) : ∃ σ : ℂ →+ A.points (algebraMap K ℂ),
    ∀ t, A.HasLogDerivAt σ t (.single ℂ (fun _ ↦ ℂ) l) := by
  obtain ⟨U, hU, origin⟩ := (0 : A.points (algebraMap K ℂ)).exists_isAffineOpen_pointMem
  have := finiteType_sections hU
  obtain ⟨Φ, -, flow⟩ := (A.invariantVectorFieldOn hU l).exists_integralCurve (valueAlgHom origin)
  let ξ := universalPoint hU
  refine exists_addMonoidHom_hasLogDerivAt (p := fun t ↦ A.mapPoints (Φ t) ξ) ?_
  filter_upwards [flow] with t solves
  let x := (AlgHom.pi Φ).codRestrict (analyticAtSubalgebra ℂ K t) fun s ↦ (solves s).1
  refine ⟨A.mapPoints x ξ, .of_forall fun _ ↦ A.mapPoints_mapPoints .., ?_⟩
  have derivative (s) : (firstJet (x s)).snd 1 = Φ t (A.invariantVectorFieldOn hU l s) :=
    (solves s).2.deriv
  have above : A.mapPoints (fstHom ..) (A.mapPoints (firstJet.comp x) ξ) = A.mapPoints (Φ t) ξ :=
    A.mapPoints_mapPoints ..
  rw [A.mapPoints_mapPoints,
    A.tangentCoord_eq_iff hU ((pointMem_universalPoint hU).pointsMap ..) above]
  intro s
  ext
  simp [ξ, derivative, Pi.single_apply]
theorem exists_exp : ∃ exp : (Fin A.dim → ℂ) →+ A.points (algebraMap K ℂ),
    ∀ z, A.HasLogDerivAt exp z (.id ..) := by
  choose σ curve using A.exists_oneParameterSubgroup
  let π (l) : (Fin A.dim → ℂ) →L[ℂ] ℂ := .proj l
  have velocity : .id .. = ∑ l, .single ℂ (fun _ ↦ ℂ) l ∘L π l := by
    ext
    simp [π, Pi.single_apply]
  refine ⟨∑ l, (σ l).comp (π l), fun z ↦ ?_⟩
  rw [velocity, AddMonoidHom.coe_finsetSum]
  exact .sum fun l ↦ (curve l _).comp rfl (π l).hasFDerivAt ((π l).analyticAt z)
end AbelianVariety
end
end
