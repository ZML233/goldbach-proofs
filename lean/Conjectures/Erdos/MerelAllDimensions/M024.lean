import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M010
import Conjectures.Erdos.MerelAllDimensions.M022
import Conjectures.Erdos.MerelAllDimensions.M023

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Valuation.Gauss.Family
section
open MvPolynomial IsLocalRing IntermediateField
section
namespace Valuation
end Valuation
open Valuation
variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}
variable (K) in
structure Valuation.IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)
variable (K) in
theorem Valuation.isGaussFamily_iff (v : Valuation L Γ) (T : ι → L) :
    IsGaussFamily K v T ↔
    (∀ (i : ι), v (T i) ≤ 1) ∧
    (∀ (P : MvPolynomial ι K) (d : ι →₀ ℕ), v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
namespace Valuation.IsGaussFamily
variable (h : v.IsGaussFamily K T)
include h
theorem valuation_eq_one (i : ι) : v (T i) = 1 :=
  (h.le_one i).antisymm (by simpa using h.coeff_le (X i) (.single i 1))
theorem of_isEquiv {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] {v' : Valuation L Γ'}
    (equiv : v.IsEquiv v') : v'.IsGaussFamily K T where
  le_one i := equiv.le_one_iff_le_one.1 (h.le_one i)
  coeff_le P d := (equiv _ _).1 (h.coeff_le P d)
theorem comp {f : τ → ι} (hf : f.Injective) : v.IsGaussFamily K (T ∘ f) where
  le_one _ := h.le_one _
  coeff_le P d := by
    simpa [aeval_rename, coeff_rename_mapDomain f hf] using h.coeff_le (rename f P) (d.mapDomain f)
end Valuation.IsGaussFamily
theorem Valuation.isGaussFamily_comap_algHom_iff [Algebra K E] (j : E →ₐ[K] L) {S : τ → E} :
    (v.comap j.toRingHom).IsGaussFamily K S ↔ v.IsGaussFamily K (j ∘ S) := by
  simp [isGaussFamily_iff, ← aeval_def, Function.comp_def]
theorem Valuation.isGaussFamily_comap_algebraMap_iff [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {S : τ → E} :
    (v.comap (algebraMap E L)).IsGaussFamily K S ↔ v.IsGaussFamily K (algebraMap E L ∘ S) :=
  isGaussFamily_comap_algHom_iff (IsScalarTower.toAlgHom K E L)
theorem ValuationSubring.isGaussFamily_comap_iff [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (U : ValuationSubring L) {S : τ → E} :
    (U.comap (algebraMap E L)).valuation.IsGaussFamily K S ↔
      U.valuation.IsGaussFamily K (algebraMap E L ∘ S) :=
  have equiv := U.isEquiv_valuation_comap (algebraMap E L)
  .trans ⟨(·.of_isEquiv equiv), (·.of_isEquiv equiv.symm)⟩ isGaussFamily_comap_algebraMap_iff
theorem Valuation.isGaussFamily_iff_primitive {O : ValuationSubring K}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) :
    v.IsGaussFamily K T ↔ ∀ Q : MvPolynomial ι O, Q.map (residue O) ≠ 0 → v (aeval T Q) = 1 := by
  refine ⟨fun h Q primitive ↦ ?_, fun unit ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  ·
    subst hO
    obtain ⟨d, unit⟩ := MvPolynomial.ne_zero_iff.1 primitive
    rw [coeff_map, Ne, residue_eq_zero_iff_lt_one, not_lt] at unit
    refine le_antisymm (v.map_aeval_le (Q.coeff · |>.2) h.le_one) (unit.trans ?_)
    simpa [coeff_map, aeval_map_algebraMap] using h.coeff_le (Q.map (algebraMap _ K)) d
  · simpa using (unit (X i) (by simp)).le
  ·
    obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
    have integral : v (algebraMap K L (Q.coeff d)) ≤ 1 := hO.ge (Q.coeff d).2
    simpa [coeff_map, aeval_map_algebraMap, unit Q primitive] using
      mul_le_mul_right integral (v (algebraMap K L c))
section
namespace Valuation.IsGaussFamily
end Valuation.IsGaussFamily
open Valuation.IsGaussFamily
variable (h : v.IsGaussFamily K T)
include h
theorem Valuation.IsGaussFamily.exists_valuation_aeval_eq_valuation_coeff (P : MvPolynomial ι K) :
    ∃ d, v (aeval T P) = v (algebraMap K L (P.coeff d)) := by
  obtain ⟨_, ⟨d, rfl⟩, largest⟩ :=
    Set.exists_max_image (.range P.coeff) (v <| algebraMap K L ·) P.coeff.finite_range ⟨_, 0, rfl⟩
  exact ⟨d, le_antisymm (v.map_aeval_le (largest _ ⟨·, rfl⟩) h.le_one) (h.coeff_le P d)⟩
theorem Valuation.IsGaussFamily.algebraicIndependent : AlgebraicIndependent K T :=
  algebraicIndependent_iff.2 fun P root ↦ MvPolynomial.ext _ _ fun d ↦ by
    simpa [root] using h.coeff_le P d
omit h in
theorem ValuationSubring.exists_eq_mul_aeval_div_aeval (O : ValuationSubring K) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : ∃ (c : K) (P Q : MvPolynomial ι O), P.map (residue O) ≠ 0 ∧
      Q.map (residue O) ≠ 0 ∧ x = algebraMap K L c * (aeval T P / aeval T Q) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  obtain ⟨a, P, hP, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain ⟨b, Q, hQ, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero Q
  exact ⟨a / b, P, Q, hP, hQ, by simp [aeval_map_algebraMap, mul_div_mul_comm]⟩
theorem Valuation.IsGaussFamily.le_one_iff_of_mem_adjoin {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    {v' : Valuation L Γ'} (h' : v'.IsGaussFamily K T)
    (same : ∀ c, v (algebraMap K L c) ≤ 1 ↔ v' (algebraMap K L c) ≤ 1) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : v x ≤ 1 ↔ v' x ≤ 1 := by
  let O := (v.comap (algebraMap K L)).valuationSubring
  have eq : (v'.comap (algebraMap K L)).valuationSubring = O := SetLike.ext (same · |>.symm)
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive (O := O) rfl).1 h
  have unit' := (isGaussFamily_iff_primitive eq).1 h'
  simpa [unit, unit', hP, hQ] using same c
section LocalRing
variable {B : Subring L} (mem : ∀ i, T i ∈ B)
  (constants : ∀ c, v (algebraMap K L c) ≤ 1 → algebraMap K L c ∈ B)
  (inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B) {x : L} (hx : x ∈ adjoin K (Set.range T))
include mem constants inverses hx
theorem Valuation.IsGaussFamily.exists_eq_mul_unit : ∃ c, ∃ u ∈ B, v u = 1 ∧ x = algebraMap K L c * u := by
  let O := (v.comap (algebraMap K L)).valuationSubring
  have polynomial (P : MvPolynomial ι O) : aeval T P ∈ B :=
    P.eval₂_mem (fun d _ ↦ constants _ (P.coeff d).2) mem
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive rfl).1 h
  exact ⟨c, _, mul_mem (polynomial P) (inverses _ (polynomial Q) (unit Q hQ)),
    by simp [unit P hP, unit Q hQ], by rw [div_eq_mul_inv]⟩
theorem Valuation.IsGaussFamily.mem_of_mem_adjoin (le_one : v x ≤ 1) : x ∈ B := by
  obtain ⟨c, u, hu, unit, rfl⟩ := h.exists_eq_mul_unit mem constants inverses hx
  exact mul_mem (constants c (by simpa [unit] using le_one)) hu
end LocalRing
variable {x : L}
theorem Valuation.IsGaussFamily.exists_valuation_eq_valuation_algebraMap (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨c, u, -, unit, rfl⟩ := h.exists_eq_mul_unit (B := ⊤) (by simp) (by simp) (by simp) hx
  exact ⟨c, by simp [unit]⟩
theorem Valuation.IsGaussFamily.derivation_le {R : Type*} [CommRing R] [Algebra R L] {δ : Derivation R L L}
    (hT : ∀ i, v (δ (T i)) ≤ 1) (hx : x ∈ adjoin K (Set.range T))
    (constants : ∀ c, v (algebraMap K L c) = 1 ∨ v (algebraMap K L c) = v x →
      v (δ (algebraMap K L c)) ≤ v (algebraMap K L c) := by simp) : v (δ x) ≤ v x := by
  let B : Subring L :=
    { v.integer.toAddSubgroup ⊓ v.integer.toAddSubgroup.comap (δ : L →+ L) with
      one_mem' := by simp
      mul_mem' := by simp +contextual [mul_mem, add_mem] }
  have inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B := by
    simp +contextual [B, mem_integer_iff, δ.leibniz_inv]
  have integers (c) (le : v (algebraMap K L c) ≤ 1) : v (δ (algebraMap K L c)) ≤ 1 := by
    obtain unit | small := le.eq_or_lt
    · simpa [unit] using constants c
    · simpa [v.map_one_add_of_lt small] using constants (1 + c)
  obtain ⟨c, u, ⟨-, on_u : v (δ u) ≤ 1⟩, unit, rfl⟩ := h.exists_eq_mul_unit (B := B)
    (fun i ↦ ⟨h.le_one i, hT i⟩) (fun c le ↦ ⟨le, integers c le⟩) inverses hx
  have on_c : v (δ (algebraMap K L c)) ≤ v (algebraMap K L c) := constants c (by simp [unit])
  simp [v.map_add_le, mul_le_of_le_one_right', on_u, on_c, unit]
end
theorem ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.LiesOver O ∧ U.valuation.IsGaussFamily K T := by
  have independent : AlgebraicIndependent O T := hT.restrictScalars O.subtype_injective
  obtain ⟨U, centre⟩ : ∃ U : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      aeval T Q ∈ U ∧ (U.valuation (aeval T Q) < 1 ↔ Q.map (residue O) = 0) :=
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := ι) (residue O))
    (RingHom.ker (MvPolynomial.map (residue O))).exists_valuationSubring_lt_one_iff
      (aeval T).toRingHom fun Q root ↦ by simp [independent.eq_zero_of_aeval_eq_zero Q root]
  have constants : U.IsOver O := fun c ↦ by simpa using (centre (C c)).1
  have above : U.LiesOver O := ValuationSubring.liesOver_of_valuation_lt_one constants fun c hc ↦ by
    simpa using (centre (C c)).2.mpr (by simpa)
  have ring : (U.valuation.comap (algebraMap K L)).valuationSubring = O :=
    SetLike.ext (by simp [← above])
  refine ⟨U, above, (isGaussFamily_iff_primitive ring).2 fun Q primitive ↦ ?_⟩
  exact (U.valuation_le_one ⟨_, (centre Q).1⟩).eq_of_not_lt (mt (centre Q).2.mp primitive)
instance Valuation.hasExtension_comap (v : Valuation L Γ) : (v.comap (algebraMap K L)).HasExtension v :=
  ⟨.refl⟩
variable (K v) in
abbrev Valuation.constantResidueField := ResidueField (v.comap (algebraMap K L)).valuationSubring
theorem Valuation.isGaussFamily_iff_algIndependent_residue {O : ValuationSubring K} {U : ValuationSubring L}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) (hU : v.valuationSubring = U)
    [Algebra O U] [IsLocalHom (algebraMap O U)] [IsScalarTower O U L] (T : ι → U) :
    v.IsGaussFamily K (fun i ↦ (T i : L)) ↔
      AlgebraicIndependent (ResidueField O) fun i ↦ residue U (T i) := by
  subst hU
  have relation (Q : MvPolynomial ι O) : aeval (fun i ↦ residue _ (T i)) (Q.map (residue O)) = 0 ↔
      v (aeval (fun i ↦ (T i : L)) Q) ≠ 1 := by
    have reduction : aeval (fun i ↦ residue _ (T i)) (Q.map (residue O)) = residue _ (aeval T Q) :=
      (aeval_map_algebraMap _ _ Q).trans (aeval_algebraMap_apply _ T Q)
    have value : aeval (fun i ↦ (T i : L)) Q = ↑(aeval T Q) := aeval_algebraMap_apply L T Q
    rw [reduction, value, residue_eq_zero_iff_lt_one]
    exact LE.le.lt_iff_ne (aeval T Q).2
  simp only [algebraicIndependent_iff, (map_surjective _ residue_surjective).forall, relation]
  exact (isGaussFamily_iff_primitive hO).trans (forall_congr' fun Q ↦ not_imp_comm)
variable (K v) in
theorem Valuation.trdeg_residueField_le :
    Algebra.trdeg (v.constantResidueField K) (ResidueField v.valuationSubring) ≤
      Algebra.trdeg K L := by
  obtain ⟨_, y, basis⟩ :=
    exists_isTranscendenceBasis' (v.constantResidueField K) (ResidueField v.valuationSubring)
  obtain ⟨U, rfl⟩ := residue_surjective.comp_left y
  have gauss : v.IsGaussFamily K (U ·) :=
    (isGaussFamily_iff_algIndependent_residue rfl rfl U).2 basis.1
  exact basis.cardinalMk_eq_trdeg ▸ gauss.algebraicIndependent.cardinalMk_le_trdeg
variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}
variable (K) in
theorem Valuation.IsGaussFamily.restrictScalars (h : v.IsGaussFamily E T) : v.IsGaussFamily K T where
  le_one := h.le_one
  coeff_le P d := by
    simpa [coeff_map, aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply] using
      h.coeff_le (P.map (algebraMap K E)) d
open Algebra in
theorem Valuation.IsGaussFamily.exists_comap.{u} {E L : Type u} [Field E] [Field L] [Algebra K E]
    [Algebra K L] {v : Valuation L Γ} {T : ι → L} [Fintype ι] (h : v.IsGaussFamily K T)
    (j : E →ₐ[K] L) {p n r : ℕ}
    (hE : p ≤ Algebra.trdeg K E) (hL : Algebra.trdeg K L ≤ n) (hr : r ≤ Fintype.card ι + p - n) :
    ∃ S : Fin r → E, (v.comap j.toRingHom).IsGaussFamily K S := by
  algebraize [j.toRingHom]
  let w := v.comap (algebraMap E L)
  have restricts : w.comap (algebraMap K E) = v.comap (algebraMap K L) :=
    congrArg v.comap (IsScalarTower.algebraMap_eq K E L).symm
  have : (v.comap (algebraMap K L)).HasExtension w := ⟨.of_eq restricts.symm⟩
  have : IsScalarTower (v.comap (algebraMap K L)).valuationSubring w.valuationSubring
      v.valuationSubring :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K E L c)
  lift T to ι → v.valuationSubring using h.le_one
  let k := v.constantResidueField K
  let e := v.constantResidueField E
  let l := ResidueField v.valuationSubring
  have residues : Fintype.card ι ≤ trdeg k l := by
    simpa using
      ((isGaussFamily_iff_algIndependent_residue rfl rfl T).1 h).lift_cardinalMk_le_trdeg
  have count := calc (Fintype.card ι + p : Cardinal)
    _ ≤ trdeg k e + trdeg e l + trdeg K E := by grw [trdeg_add_eq, residues, hE]
    _ ≤ trdeg k e + trdeg E L + trdeg K E := by grw [v.trdeg_residueField_le E]
    _ ≤ trdeg k e + n := by grw [add_right_comm, add_assoc, trdeg_add_eq, hL]
  have r_le : r ≤ trdeg k e := by
    obtain rfl | le : r = 0 ∨ r + n ≤ Fintype.card ι + p := by omega
    · simp
    · exact (Cardinal.add_nat_le_add_nat_iff n).1 (count.trans' (mod_cast le))
  obtain ⟨y, independent⟩ := exists_algebraicIndependent_of_le_trdeg r_le
  obtain ⟨S, rfl⟩ := residue_surjective.comp_left y
  exact ⟨(S ·), (w.isGaussFamily_iff_algIndependent_residue (congrArg _ restricts) rfl S).2
    independent⟩
end
end

-- Lib.Analysis.Fourier.Torus
alias Up0040_isCompact_range := isCompact_range
section
open Complex Matrix MeasureTheory
open scoped FourierTransform Real
noncomputable section
variable {ι : Type*} [Fintype ι]
section
namespace TorusFourier
end TorusFourier
open TorusFourier
open UnitAddTorus
variable {F : (ι → ℝ) → ℂ}
def TorusFourier.IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)
def TorusFourier.coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t
theorem TorusFourier.coeff_add {G : (ι → ℝ) → ℂ} (hF : Continuous F) (hG : Continuous G) (n : ι → ℤ) :
    coeff (F + G) n = coeff F n + coeff G n := by
  simp only [coeff, Pi.add_apply, mul_add]
  apply integral_add <;> apply Continuous.integrableOn_Icc <;> fun_prop
theorem TorusFourier.coeff_smul (a : ℂ) (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : coeff (a • F) n = a * coeff F n := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]
theorem TorusFourier.mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ I, Finset.mul_sum, exp_sum, mul_assoc]
theorem TorusFourier.isPeriodic_fourierChar (n : ι → ℤ) :
    IsPeriodic fun t : ι → ℝ ↦ (𝐞 (-∑ i, n i * t i) : ℂ) := fun m t ↦ by
  simp only [AddChar.map_neg_eq_inv, Circle.coe_inv, ← mFourier_coe]
  simp
omit [Fintype ι] in
theorem TorusFourier.IsPeriodic.exists_eq_comp {β : Type} {F : (ι → ℝ) → β} (periodic : IsPeriodic F) :
    ∃ G : UnitAddTorus ι → β, F = fun t ↦ G fun i ↦ t i := by
  have : Nonempty β := ⟨F 0⟩
  refine (Function.factorsThrough_iff (f := fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle)) F).1
    fun x y eq ↦ ?_
  have integral (i : ι) : ∃ n : ℤ, (n : ℝ) = -x i + y i := by
    simpa [AddSubgroup.mem_zmultiples_iff] using QuotientAddGroup.eq.1 (congrFun eq i)
  choose n hn using integral
  simpa [Pi.add_def, hn] using (periodic n x).symm
omit [Fintype ι] in
theorem TorusFourier.isOpenQuotientMap_coe : IsOpenQuotientMap fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle) :=
  .piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
omit [Fintype ι] in
theorem TorusFourier.IsPeriodic.isCompact_range {β : Type} [TopologicalSpace β] {F : (ι → ℝ) → β}
    (periodic : IsPeriodic F) (hF : Continuous F) : IsCompact (Set.range F) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  exact isOpenQuotientMap_coe.surjective.range_comp G ▸
    Up0040_isCompact_range (isOpenQuotientMap_coe.continuous_comp_iff.1 hF)
section Integral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem TorusFourier.integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm
open Matrix.Module in
theorem TorusFourier.IsPeriodic.integral_comp_mulVec_add [DecidableEq ι] {F : (ι → ℝ) → E}
    (periodic : IsPeriodic F) {A : Matrix ι ι ℤ} (hA : IsUnit A) (v : ι → ℝ) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, F (A.map (↑) *ᵥ t + v) = ∫ t in Set.Icc (0 : ι → ℝ) 1, F t := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  let haar : Measure (UnitAddTorus ι) := .pi fun _ ↦ AddCircle.haarAddCircle
  let L : UnitAddTorus ι ≃+ UnitAddTorus ι := DistribMulAction.toAddEquiv _ hA.unit
  have L_apply (x : UnitAddTorus ι) : L x = fun i ↦ ∑ j, A i j • x j := rfl
  have continuous : Continuous L := by
    rw [funext L_apply]
    fun_prop
  let a : UnitAddTorus ι := fun i ↦ v i
  have preserving : MeasurePreserving L haar haar :=
    L.toAddMonoidHom.measurePreserving continuous L.surjective rfl
  calc _ = ∫ x, G (L x + a) ∂haar := by
        simp [haar, ← integral_cube_eq_integral_torus, a, L_apply, mulVec, dotProduct, Pi.add_def,
          ← zsmul_eq_mul]
    _ = ∫ x, G (x + a) ∂haar :=
        preserving.integral_comp (continuous.measurableEmbedding L.injective) fun x ↦ G (x + a)
    _ = _ := by rw [integral_add_right_eq_self, integral_cube_eq_integral_torus]
theorem Real.integral_cube_tsum_translate [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, ∑' n : ι → ℤ, f (fun i => x i + n i) = ∫ x, f x := by
  classical
  let cube : Set (ι → ℝ) := .pi .univ fun _ => .Ico 0 1
  have measurable : MeasurableSet cube := .univ_pi fun _ => measurableSet_Ico
  let T (n : ι → ℤ) := MeasurableEquiv.addRight fun i => (n i : ℝ)
  have mem_iff (x n) : (T n).symm x ∈ cube ↔ n = fun i => ⌊x i⌋ := by
    simp [T, cube, funext_iff, eq_comm (a := n _), Int.floor_eq_iff, add_comm (1 : ℝ)]
  have unfolding : ∫ x in cube, ∑' n, f (T n x) = ∫ x, f x := by
    simpa only [withDensity_indicator_one measurable] using
      (hf.tsum_comp_withDensity T (fun _ => measurePreserving_add_right _ _)
        (measurable_one.indicator measurable) (by simp [Set.indicator_apply, mem_iff])).2
  exact (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc).symm.trans unfolding
end Integral
theorem TorusFourier.IsPeriodic.coeff_comp_add (periodic : IsPeriodic F) (s : ι → ℝ) (n : ι → ℤ) :
    coeff (fun t ↦ F (t + s)) n = 𝐞 (∑ i, n i * s i) * coeff F n := by
  classical
  have twisted : IsPeriodic fun t ↦ 𝐞 (-∑ i, n i * t i) * F t :=
    fun m ↦ (isPeriodic_fourierChar n m).mul (periodic m)
  rw [coeff, coeff, ← twisted.integral_comp_mulVec_add isUnit_one s, ← integral_const_mul]
  simp [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, mul_add, Finset.sum_add_distrib]
theorem TorusFourier.coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x
theorem TorusFourier.IsPeriodic.hasSum_coeff (periodic : IsPeriodic F) (hF : Continuous F)
    (summable : Summable (coeff F)) (t : ι → ℝ) :
    HasSum (fun n ↦ coeff F n * 𝐞 (∑ i, n i * t i)) (F t) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  have continuous : Continuous G := isOpenQuotientMap_coe.continuous_comp_iff.1 hF
  rw [coeff_comp_coe] at summable ⊢
  simpa [mFourier_coe] using
    hasSum_mFourier_series_apply_of_summable (f := ⟨G, continuous⟩) summable fun i ↦ t i
section Series
variable {A : Type*} {e : A → ι → ℤ} (injective : e.Injective) {c : A → ℂ}
include injective
theorem TorusFourier.exists_mFourierCoeff_eq (hc : Summable c) :
    ∃ G : C(UnitAddTorus ι, ℂ), mFourierCoeff G ∘ e = c ∧
      ∀ t : ι → ℝ, ∑' a, c a * 𝐞 (∑ i, e a i * t i) = G fun i ↦ t i := by
  classical
  obtain ⟨G, series⟩ : Summable fun a ↦ c a • mFourier (e a) :=
    .of_norm (by simpa [norm_smul, mFourier_norm] using hc.norm)
  refine ⟨G, funext fun b ↦ ?_, fun t ↦ by
    simpa [← mFourier_coe] using (series.mapL (ContinuousMap.evalCLM ℂ _)).tsum_eq⟩
  let toL2 := ContinuousMap.toLp (E := ℂ) 2 (.pi fun _ : ι ↦ AddCircle.haarAddCircle (T := 1)) ℂ
  let φ := innerSL ℂ (mFourierLp 2 (e b)) ∘L toL2
  calc mFourierCoeff G (e b) = φ G := by
        simpa [HilbertBasis.repr_apply_apply, ← mFourierCoeff_toLp] using!
          (mFourierBasis_repr (toL2 G) _).symm
    _ = ∑' a, inner ℂ (mFourierLp 2 (e b)) (c a • mFourierLp 2 (e a)) :=
        (series.mapL φ).tsum_eq.symm
    _ = c b := by
        simp [inner_smul_right, orthonormal_iff_ite.1 orthonormal_mFourier, injective.eq_iff]
theorem TorusFourier.coeff_tsum (hc : Summable c) :
    coeff (fun t ↦ ∑' a, c a * 𝐞 (∑ i, e a i * t i)) ∘ e = c := by
  obtain ⟨G, rfl, value⟩ := exists_mFourierCoeff_eq injective hc
  rw [funext value, coeff_comp_coe]
theorem TorusFourier.norm_le_of_hasSum {B : ℝ}
    (series : ∀ t : ι → ℝ, ∃ b, HasSum (fun a ↦ c a * 𝐞 (∑ i, e a i * t i)) b ∧ ‖b‖ ≤ B) (a : A) :
    ‖c a‖ ≤ B := by
  choose F sum le using series
  obtain rfl : coeff F ∘ e = c := by
    simpa only [(sum _).tsum_eq] using
      coeff_tsum injective (c := c) (by simpa using (sum 0).summable)
  calc ‖coeff F (e a)‖ ≤ B * volume.real (Set.Icc (0 : ι → ℝ) 1) :=
        norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top (by simp [le])
    _ = B := by simp [Measure.real, Real.volume_Icc_pi]
end Series
theorem TorusFourier.integral_norm_tsum_sq {c : (ι → ℤ) → ℂ} (hc : Summable c) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, ‖∑' n, c n * 𝐞 (∑ i, n i * t i)‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := by
  obtain ⟨G, rfl : mFourierCoeff G = c, value⟩ :=
    exists_mFourierCoeff_eq (e := (·)) (fun _ _ ↦ id) hc
  simp only [value]
  rw [integral_cube_eq_integral_torus (‖G ·‖ ^ 2), ← funext (mFourierCoeff_toLp G),
    (hasSum_sq_mFourierCoeff _).tsum_eq]
  exact integral_congr_ae <|
    (G.coeFn_toLp (𝕜 := ℂ) (p := 2) (.pi fun _ ↦ AddCircle.haarAddCircle)).symm.fun_comp (‖·‖ ^ 2)
theorem TorusFourier.IsPeriodic.eq_coeff_zero (periodic : IsPeriodic F) (hF : Continuous F)
    (zero : ∀ n ≠ 0, coeff F n = 0) (t : ι → ℝ) : F t = coeff F 0 := by
  simpa using (periodic.hasSum_coeff hF (hasSum_single 0 zero).summable t).unique
    (hasSum_single 0 (by simpa using zero))
end
end
end

-- Lib.Analysis.Fourier.Smooth
section
open Complex MeasureTheory
open scoped ContDiff FourierTransform Real
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {e : (ι → ℝ) ≃L[ℝ] V}
omit [Fintype ι] in
theorem TorusFourier.isPeriodic_comp_iff {β : Type} {F : V → β} :
    IsPeriodic (F ∘ e) ↔ ∀ (l : ι → ℤ) z, F (z + e ((↑) ∘ l)) = F z := by
  simp [IsPeriodic, Function.Periodic, e.surjective.forall]
namespace TorusFourier.IsPeriodic
variable {F : V → ℂ} (periodic : IsPeriodic (F ∘ e))
include periodic
omit [Fintype ι] in
theorem fderiv_apply (v : V) : IsPeriodic ((fderiv ℝ F · v) ∘ e) :=
  isPeriodic_comp_iff.2 fun l z ↦ by simp [← fderiv_comp_add_right, isPeriodic_comp_iff.1 periodic]
theorem coeff_fderiv (hF : ContDiff ℝ 1 F) (v : V) (n : ι → ℤ) :
    coeff ((fderiv ℝ F · v) ∘ e) n = 2 * π * I * (∑ i, n i * e.symm v i :) * coeff (F ∘ e) n := by
  let f (s : ℝ) (t : ι → ℝ) := 𝐞 (-∑ i, n i * t i) * F (e t + s • v)
  have slope (t) : HasDerivAt (f · t) (𝐞 (-∑ i, n i * t i) * fderiv ℝ F (e t) v) 0 :=
    ((hF.differentiable_one _).hasFDerivAt.hasLineDerivAt v).const_mul _
  have smooth : ContDiff ℝ 1 f.uncurry := by
    simp only [f, Real.fourierChar_apply, ← real_smul]
    fun_prop
  have left : HasDerivAt (∫ t in .Icc 0 1, f · t) (coeff ((fderiv ℝ F · v) ∘ e) n) 0 := by
    have integral : HasFDerivAt (∫ t in .Icc 0 1, f · t) (∫ t in .Icc 0 1, fderiv ℝ (f · t) 0) 0 :=
      hasFDerivAt_integral_of_contDiffOn Filter.univ_mem isCompact_Icc
        isCompact_Icc.measure_ne_top subset_rfl smooth.contDiffOn
    simp only [(slope _).hasFDerivAt.fderiv] at integral
    exact integral.congr_fderiv
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).toLinearIsometry.integral_comp_comm _)
  set a := ∑ i, n i * e.symm v i
  set c := coeff (F ∘ e) n
  have law (s : ℝ) : ∫ t in .Icc 0 1, f s t = 𝐞 (s * a) * c := by
    simpa [a, Finset.mul_sum, mul_left_comm s] using! periodic.coeff_comp_add (s • e.symm v) n
  have right : HasDerivAt (fun s : ℝ ↦ 𝐞 (s * a) * c) (2 * π * I * a * c) 0 := by
    simpa [mul_comm] using!
      ((Real.hasDerivAt_fourierChar _).scomp 0 (hasDerivAt_mul_const a)).mul_const c
  exact left.unique (by simpa only [law] using right)
theorem exists_pow_mul_coeff_le (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ∃ C, ∀ n, ‖n‖ ^ k * ‖coeff (F ∘ e) n‖ ≤ C := by
  classical
  induction k generalizing F with
  | zero =>
    refine ⟨∫ t in .Icc 0 1, ‖F (e t)‖, fun n ↦ ?_⟩
    grw [coeff, norm_integral_le_integral_norm]
    simp
  | succ k ih =>
    choose C le using fun i ↦ ih (periodic.fderiv_apply (e (Pi.single i 1))) (by fun_prop)
    refine ⟨(∑ i, C i) / (2 * π), fun n ↦ (le_div_iff₀' Real.two_pi_pos).2 ?_⟩
    calc _ ≤ 2 * π * (‖n‖ ^ k * (∑ i, ‖n i‖) * ‖coeff (F ∘ e) n‖) := by
          grw [pow_succ, ← pi_norm_le_sum n]
      _ = ∑ i, ‖n‖ ^ k * ‖coeff ((fderiv ℝ F · (e (Pi.single i 1))) ∘ e) n‖ := by
          simp [periodic.coeff_fderiv (hF.of_le (by simp)), Pi.single_apply, Finset.mul_sum,
            Finset.sum_mul, Int.norm_eq_abs, mul_assoc, mul_left_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le i n
theorem summable_pow_mul_coeff (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    Summable fun n ↦ ‖n‖ ^ k * ‖coeff (F ∘ e) n‖ := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  let m := Module.finrank ℤ L + 1
  let j (n : ι → ℤ) : L := ⟨(n ·), ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).2 (by simp)⟩
  have lattice : Summable fun n : ι → ℤ ↦ ‖n‖⁻¹ ^ m :=
    (ZLattice.summable_norm_pow_inv L m (lt_add_one _)).comp_injective (i := j)
      fun _ _ eq ↦ by simpa [j, funext_iff] using eq
  obtain ⟨C, le⟩ := periodic.exists_pow_mul_coeff_le hF (m + k)
  refine (lattice.mul_right C).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n ne
  simpa [le_inv_mul_iff₀, ne, pow_add, mul_assoc] using le n
end TorusFourier.IsPeriodic
variable (e) in
theorem TorusFourier.exists_contDiff_coeff_eq {c : (ι → ℤ) → ℂ}
    (hc : ∀ k : ℕ, Summable fun n ↦ ‖n‖ ^ k * ‖c n‖) :
    ∃ F, ContDiff ℝ ∞ F ∧ IsPeriodic (F ∘ e) ∧ coeff (F ∘ e) = c := by
  let f (v : ι → ℝ) := c fun i ↦ round (v i)
  let μ := Measure.sum fun n : ι → ℤ ↦ (1 : ENNReal) • .dirac fun i ↦ (n i : ℝ)
  let L : (ι → ℝ) →L[ℝ] V →L[ℝ] ℝ :=
    -∑ i, .bilinearComp (.mul ℝ ℝ) (.proj i) (.proj i ∘L e.symm.toContinuousLinearMap)
  let F (z) := ∫ v, 𝐞 (-L v z) • f v ∂μ
  have series : F ∘ e = fun t ↦ ∑' n, c n * 𝐞 (∑ i, n i * t i) := funext fun t ↦
    (integral_sum_dirac (by simp)).trans (by simp [L, f, Circle.smul_def, mul_comm (c _)])
  have moments (k : ℕ) : Integrable (fun v ↦ ‖v‖ ^ k * ‖f v‖) μ :=
    integrable_sum_dirac (by simp) (by simpa [f] using! hc k)
  have summable : Summable c := .of_norm (by simpa using hc 0)
  refine ⟨F, VectorFourier.contDiff_fourierIntegral L fun k _ ↦ moments k, ?_⟩
  rw [series]
  exact ⟨fun m x ↦ by simp [← mFourier_coe], coeff_tsum Function.injective_id summable⟩
end

-- New.Seed.VertexReduction.Defs
section
abbrev sourceTypeUp1031.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset Circuit
open Fintype (card)
open Matrix (vecCons)
namespace PlaneNet
def constantString {n : ℕ} : Bool ↪ Bits (n + 1) := ⟨fun b _ => b, fun _ _ eq => congrFun eq 0⟩
structure DiscModel (e t c : ℕ) where
  Name : Type
  [fintypeName : Fintype Name]
  vertexModel : VertexModel (Fin (e + 1) ⊕ Name) (Bits (t ^ 4 + 1))
  exponent : vertexModel.Site → Exponent (c + 2)
  abs_le (s i) : |exponent s i| ≤ (2 ^ t : ℕ)
  cost_le (s) : 2 * t ^ 4 ≤ exponent s 0 + exponent s 1
  formsDiscs : FormsDiscs vertexModel.darts
  length_le (s) : (vertexModel.lettersAt s).length ≤ 4
  card_edge : e + 1 + card Name ≤ 2 ^ t
  card_site : card vertexModel.Site ≤ 2 ^ (t ^ 4 / 4)
instance srcUp10311 : sourceTypeUp1031 (@DiscModel.fintypeName) := @DiscModel.fintypeName
namespace DiscModel
variable {c e t : ℕ} (𝒟 : DiscModel e t c)
noncomputable abbrev table (s : 𝒟.vertexModel.Site) : Weight (c + 2) := term (𝒟.exponent s)
open Classical in
noncomputable abbrev configurations (x : Bits (e + 1)) : Finset (Finset 𝒟.vertexModel.Site) :=
  {K | 𝒟.vertexModel.IsConfiguration (constantString ∘ x) K.1}
noncomputable abbrev value (x : Bits (e + 1)) :=
  𝒟.vertexModel.partitionFunction 𝒟.table (constantString ∘ x)
theorem mul_card_le_sum_exponent {J : Type} (K : Finset J) (site : J → 𝒟.vertexModel.Site) :
    2 * t ^ 4 * #K ≤ (∑ j ∈ K, 𝒟.exponent (site j)) 0 + (∑ j ∈ K, 𝒟.exponent (site j)) 1 := by
  grw [Finset.sum_apply, Finset.sum_apply, ← sum_add_distrib, ← 𝒟.cost_le]
  simp [mul_comm]
open Classical in
theorem prod_value {I : ℕ} (x : Fin I → Bits (e + 1)) :
    ∏ i, 𝒟.value (x i) = ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
      term (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
  simp only [VertexModel.partitionFunction, prod_univ_sum, prod_term, sum_sigma]
variable (t) in
abbrev caps (V : ℕ) (cap : Fin c → ℕ) : Fin (c + 2) → ℕ :=
  vecCons (t ^ 4 * V) (vecCons (t ^ 4 * V) cap)
theorem card_le_of_le_caps {J : Type} {K : Finset J} {site : J → 𝒟.vertexModel.Site} {V cap}
    (ht : 0 < t) (within : ∀ i, (∑ j ∈ K, 𝒟.exponent (site j)) i ≤ caps t V cap i) :
    Finset.card K ≤ V := by
  have costs : (2 * t ^ 4 * #K : ℤ) ≤ 2 * t ^ 4 * V := by
    grw [𝒟.mul_card_le_sum_exponent K site, within 0, within 1]
    simp [two_mul, add_mul]
  exact Int.ofNat_le.1 (le_of_mul_le_mul_left costs (by positivity))
noncomputable def valueModOne (cap : Fin c → ℕ) (V : ℕ) {I : ℕ} (x : Fin I → Bits (e + 1)) :
    UnitAddCircle :=
  Weight.read (caps t V cap) (∏ i, 𝒟.value (x i))
end DiscModel
def ReducesVertices (g t₀ t : ℕ) : Prop :=
  ∀ V : ℕ, ∃ c < t, ∃ cap : Fin c → ℕ,
    ∀ (I : ℕ) {e : ℕ} (𝒟₀ : DiscModel e t₀ 0), 4 * (I * (e + 1)) < V →
      ∃ 𝒟 : DiscModel e t c, ∀ x : Fin I → Bits (e + 1),
        ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (g * V) x‖ ≤ (2 ^ V)⁻¹
end PlaneNet
end

-- New.Seed.VertexReduction.Truncation
section
open Finset Circuit
open Fintype (card piFinset)
open Matrix (vecCons vecTail)
namespace PlaneNet
open Weight
variable {I e c t V : ℕ}
theorem sum_pow_card_le {S : Type} [Fintype S] {N : ℕ} (h : card S ≤ N) :
    ∑ K : Finset S, (N : ℝ)⁻¹ ^ #K ≤ 4 :=
  calc _ = ((N : ℝ)⁻¹ + 1) ^ card S := by simp [← Fintype.sum_pow_mul_eq_add_pow]
    _ ≤ 4 := by
        grw [h, add_comm, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
        · norm_num
        · simp
theorem DiscModel.norm_valueModOne_sub_le (𝒟 : DiscModel e t c) (ht : 2 ≤ t)
    (copies : I < V) (cap : Fin c → ℕ) (x : Fin I → _) :
    ‖𝒟.valueModOne cap V x - read (vecCons (t ^ 4 * V) cap) (forget (∏ i, 𝒟.value (x i)))‖ ≤
      (2 ^ (V + 1))⁻¹ := by
  classical
  let τ (K : Fin I → _) := ∑ s ∈ univ.sigma K, 𝒟.exponent s.2
  let n := t ^ 4
  let cap' := vecCons (n * V) cap
  let δ : ℝ := (2 ^ (n / 4) : ℕ)⁻¹
  let ε : ℝ := (2 ^ (2 * I + (V + 1)))⁻¹
  have tiny (K) : ‖read (vecCons (n * V) cap') (term (τ K)) - read cap' (forget (term (τ K)))‖ ≤
      (∏ i, δ ^ #(K i)) * ε := by
    rw [forget_dyadic]
    by_cases! kept : (∀ i, vecTail (τ K) i ≤ cap' i) → τ K 0 ≤ ↑(n * V)
    · rw [read_cons_dyadic kept, sub_self, norm_zero]
      positivity
    obtain ⟨within, high⟩ := kept
    let k := #(univ.sigma K)
    have credit : τ K 1 ≤ ↑(n * V) := within 0
    have sites : 2 * n * k ≤ τ K 0 + τ K 1 := mod_cast 𝒟.mul_card_le_sum_exponent ..
    let m := n / 4 * k + (2 * I + (V + 1))
    have room : m ≤ τ K 0 := by
      have few : 4 * (n / 4 * k) ≤ n * k := by grw [← mul_assoc, Nat.mul_div_le]
      have wide : 2 ^ 4 * V ≤ n * V := by grw [ht]
      lia
    calc _ ≤ ‖(((-2) ^ (-τ K 0) : ℝ) : UnitAddCircle)‖ := by
          simp only [read_dyadic]
          split_ifs <;> simp
      _ ≤ (2 ^ τ K 0)⁻¹ := QuotientAddGroup.norm_mk_le_norm.trans_eq (by simp)
      _ ≤ (2 ^ m)⁻¹ := by
          grw [← room, zpow_natCast]
          exact one_le_two
      _ = _ := by simp [δ, ε, m, k, pow_add, pow_mul, mul_comm, prod_pow_eq_pow_sum]
  calc _ ≤ ∑ K ∈ piFinset (𝒟.configurations <| x ·), (∏ i, δ ^ #(K i)) * ε := by
        simp only [valueModOne, 𝒟.prod_value, map_sum, ← sum_sub_distrib]
        exact norm_sum_le_of_le _ fun K _ => tiny K
    _ = (∏ i, ∑ K ∈ 𝒟.configurations (x i), δ ^ #K) * ε := by rw [← sum_mul, prod_univ_sum]
    _ ≤ (∏ _ : Fin I, 4) * ε := by
        gcongr
        grw [subset_univ (𝒟.configurations _), sum_pow_card_le 𝒟.card_site]
    _ = _ := by norm_num [ε, pow_add, pow_mul, field]
end PlaneNet
end

-- Lib.GeometryOfNumbers.Minkowski
section
open Finset Module
theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] {a : ι → ℤ} (ne : a ≠ 0) :
    ∃ d ≠ (0 : ℤ), ∃ m u : ι → ℤ, a = d • m ∧ m ⬝ᵥ u = 1 := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, by simpa [Finset.gcd_eq_zero_iff, funext_iff] using ne, m, u, funext (eq · (by simp)),
    hu.symm.trans one⟩
open Matrix MeasureTheory Submodule in
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  let b := Pi.basisFun ℝ ι
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (A.toLin' ⁻¹' Metric.ball 0 R) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simpa), ZSpan.fundamentalDomain_pi_basisFun,
      Real.volume_pi_Ico, Real.volume_pi_ball _ hR, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
    simpa [mul_pow, lt_inv_mul_iff₀, ne, mul_comm (2 ^ _ : ℝ)] using lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp [mulVec_neg])
    ((convex_ball 0 R).linear_preimage _) volume_lt
  choose x hx using (b.mem_span_iff_repr_mem ℤ y).1 mem
  obtain rfl : (↑) ∘ x = y := funext hx
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩
namespace Matrix
open Submodule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}
open Topology in
open scoped MatrixOrder in
theorem PosSemidef.one_le_pow_mul_det [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    1 ≤ (c * Fintype.card ι) ^ Fintype.card ι * A.det := by
  by_contra! lt
  let R := (c * Fintype.card ι)⁻¹
  have hR : 0 < R := by positivity
  rw [← lt_inv_mul_iff₀ (by positivity), mul_one, ← inv_pow] at lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  refine (long x ne).not_gt ((lt_div_iff₀' hc).1 ?_)
  calc _ ≤ (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.posSemidef.dotProduct_mulVec_nonneg ((↑) ∘ x)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ Fintype.card ι * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_norm_sq y
    _ < Fintype.card ι * √R ^ 2 := by gcongr
    _ = _ := by simp [R, hc.le, field]
omit [DecidableEq ι] in
theorem PosSemidef.exists_dotProduct_eq_one_le (hA : A.PosSemidef) {y : ι → ℤ} (ne : y ≠ 0) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ (↑) ∘ y ⬝ᵥ A *ᵥ (↑) ∘ y := by
  obtain ⟨d, d_ne, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one ne
  have one_le : (1 : ℝ) ≤ d * d := mod_cast Int.add_one_le_of_lt (mul_self_pos.2 d_ne)
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (hA.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le
theorem PosSemidef.posDef_of_one_le_mul [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) : A.PosDef :=
  hA.posDef_iff_det_ne_zero.2 <|
    right_ne_zero_of_mul (one_pos.trans_le (hA.one_le_pow_mul_det hc long)).ne'
theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hc : 0 < c) {c' : ℝ}
    (hc' : 0 < c') (lt : c * Fintype.card ι * (c' * Fintype.card ι) < 1)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ c' * ((↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x) < 1 := by
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ : ∃ y : ι → ℤ, y ≠ 0 ∧ c' * ((↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y) < 1 := by
    by_contra! inverse_long
    refine (pow_lt_one₀ (by positivity) lt (Fintype.card_ne_zero (α := ι))).not_ge ?_
    set n := Fintype.card ι
    calc 1 ≤ (c * n) ^ n * A.det * ((c' * n) ^ n * A⁻¹.det) :=
          one_le_mul_of_one_le_of_one_le (hA.posSemidef.one_le_pow_mul_det hc long)
            (inverse.one_le_pow_mul_det hc' inverse_long)
      _ = (c * n * (c' * n)) ^ n := by simp [mul_mul_mul_comm _ A.det, ← mul_pow, hA.det_pos.ne']
  obtain ⟨x, u, one, le⟩ := inverse.exists_dotProduct_eq_one_le ne
  exact ⟨x, u, one, by grw [le, short]⟩
theorem PosSemidef.finite_quotient_span_setOf_mul_dotProduct_le (hA : A.PosSemidef) {C : ℝ}
    (hc : 0 < c) (hC : c < C) (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    Finite ((ι → ℤ) ⧸ span ℤ {x : ι → ℤ | c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) ≤
      (C * Fintype.card ι) ^ Fintype.card ι * A.det}) := by
  set T := (C * Fintype.card ι) ^ Fintype.card ι * A.det
  set L := span ℤ {x : ι → ℤ | c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) ≤ T}
  refine L.finiteQuotient_iff.2 (L.finrank_le.eq_of_not_lt fun rank_lt ↦ ?_)
  let products : (ι → ℝ) →ₗ[ℝ] L →ₗ[ℤ] ℝ := .lcomp ℝ ℝ L.subtype ∘ₗ Fintype.bilinearCombination ℤ ℝ
  obtain ⟨v, zero, ne⟩ := exists_mem_ne_zero_of_ne_bot <| products.ker_ne_bot_of_finrank_lt
    (by simpa [finrank_linearMap] using rank_lt)
  have orthogonal (x : L) : (↑) ∘ x.1 ⬝ᵥ v = 0 := by
    simpa [products, Fintype.linearCombination_apply, dotProduct] using congr($zero x)
  have : Nonempty ι := (Function.ne_iff.1 ne).nonempty
  have posDef : A.PosDef := hA.posDef_of_one_le_mul hc long
  have hT : (c * Fintype.card ι) ^ Fintype.card ι * A.det < T :=
    mul_lt_mul_of_pos_right (by gcongr) posDef.det_pos
  have one_lt : 1 < T := (hA.one_le_pow_mul_det hc long).trans_lt hT
  let N := v ⬝ᵥ A⁻¹ *ᵥ v
  have N_pos : 0 < N := posDef.inv.dotProduct_mulVec_pos ne
  let s := (1 - T⁻¹) / N
  let B := A - s • vecMulVec v v
  have det_eq : B.det = A.det * T⁻¹ := by
    rw [show B = A + vecMulVec (-s • v) v by simp [B, sub_eq_add_neg], vecMulVec_eq Unit,
      det_add_replicateCol_mul_replicateRow posDef.det_pos.ne'.isUnit, Matrix.mul_assoc,
      ← replicateCol_mulVec]
    simp [mulVec_neg, mulVec_smul, s, N, N_pos.ne']
  have value (y) : y ⬝ᵥ B *ᵥ y = y ⬝ᵥ A *ᵥ y - s * (y ⬝ᵥ v) ^ 2 := by
    simp [B, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm v, sq]
  have lower (y) : T⁻¹ * (y ⬝ᵥ A *ᵥ y) ≤ y ⬝ᵥ B *ᵥ y := by
    grw [value, dotProduct_comm y v, posDef.dotProduct_sq_le_inv_mul]
    · simp [s, N, N_pos.ne', ← mul_assoc, sub_mul]
    · bound
  have hB : B.PosSemidef := .of_dotProduct_mulVec_nonneg (hA.1.sub (by simp [IsHermitian]))
    fun y ↦ (mul_nonneg (by positivity) (hA.dotProduct_mulVec_nonneg y)).trans (lower y)
  have B_long (x : ι → ℤ) (ne : x ≠ 0) : 1 ≤ c * ((↑) ∘ x ⬝ᵥ B *ᵥ (↑) ∘ x) := by
    obtain short | large := le_total (c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) T
    · simpa [value, orthogonal ⟨x, subset_span short⟩] using long x ne
    · grw [← lower, mul_left_comm, ← large, inv_mul_cancel₀ (by positivity)]
  refine (hB.one_le_pow_mul_det hc B_long).not_gt ?_
  rwa [det_eq, ← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul]
end Matrix
end

-- Lib.Probability.Shear
section
theorem Discrete.Uniform.blocks {B α : Type} {E : SampleSpace → B ⊕ B → α} (hE : Uniform E) :
    Uniform fun ω β => (E ω (.inl β), E ω (.inr β)) :=
  hE.comp_equiv ((Equiv.sumArrowEquivProdArrow ..).trans
    (Equiv.arrowProdEquivProdArrow B (fun _ => α) fun _ => α).symm)
namespace Discrete
def shear {R B : Type*} [CommRing R] (c : B → R) : (B ⊕ B → R) ≃ (B ⊕ B → R) where
  toFun v := Sum.elim (v ∘ .inl + c * v ∘ .inr) (v ∘ .inr)
  invFun v := Sum.elim (v ∘ .inl - c * v ∘ .inr) (v ∘ .inr)
  left_inv _ := by simp
  right_inv _ := by simp
@[simp] theorem shear_apply {R B : Type*} [CommRing R] (c : B → R) (v : B ⊕ B → R)
    (i : B ⊕ B) : shear c v i = Sum.elim (v ∘ .inl + c * v ∘ .inr) (v ∘ .inr) i := rfl
end Discrete
end

-- Lib.LFunction.PrimeError
section
open ArithmeticFunction Asymptotics Complex EulerProduct MeasureTheory Set Filter Mellin Topology
namespace LSeries
noncomputable abbrev roughPart {M : Type*} [Zero M] (Q : ℕ) (a : ℕ → M) : ℕ → M :=
  (Q + 1).smoothNumbersᶜ.indicator a
noncomputable def smoothedSum {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (a : ℕ → 𝕜) (x : ℝ) : 𝕜 :=
  ∑' m : ℕ, a m * autocorrelation q (m / x)
theorem measurable_smoothedSum {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (a : ℕ → 𝕜) :
    Measurable (smoothedSum q a) :=
  .tsum (by have meas := measurable_autocorrelation q; fun_prop)
theorem smoothedSum_eq_sum {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    smoothedSum q a x = ∑ m ∈ .Iic ⌊2 * q * x⌋₊, a m * autocorrelation q (m / x) :=
  tsum_eq_sum fun m far => by simp [autocorrelation_div_eq_zero hq hx far]
variable {a : ℕ → ℂ} {q : ℝ} {Q : ℕ}
theorem integral_smoothedSum (hq : 1 < q) {z : ℂ} (hz : LSeriesSummable a z) :
    letI F (u : ℝ) := smoothedSum q a u.exp * exp (-(z * u))
    Integrable F ∧ ∫ u, F u = LSeries a z * mellin (ofReal ∘ autocorrelation q) z := by
  let W (x : ℝ) := autocorrelation q x.exp * exp (z * x)
  have term_eq (u : ℝ) (m : ℕ) :
      a m * autocorrelation q (m / u.exp) * exp (-(z * u)) = term a z m * W (Real.log m - u) := by
    obtain rfl | pos := m.eq_zero_or_pos
    · simp [Function.support_subset_iff'.1 (support_autocorrelation_subset (one_pos.trans hq))]
    simp [W, term_eq_mul_exp pos.ne', Real.exp_sub, Real.exp_log, pos, mul_sub, exp_sub, exp_neg,
      field]
  have integrable : Integrable W := by
    simpa [mellin_comp_exp] using (hasMellin_autocorrelation hq z).1
  simp only [smoothedSum, coe_algebraMap, ← tsum_mul_right, term_eq, mellin_comp_exp]
  exact integrable.tsum_mul_comp_sub hz (Real.log ·)
theorem smoothedSum_roughPart_eq_zero {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (hq : 1 < q)
    (hQ : (2 * q) ^ 2 ≤ Q) {u : ℝ} (hu : u ≤ (2 * q).log) :
    smoothedSum q (roughPart Q a) u.exp = 0 := by
  refine (tsum_congr fun m => ?_).trans tsum_zero
  by_cases weight : autocorrelation q (m / u.exp) = 0
  · simp [weight]
  obtain ⟨lower, upper⟩ : m / u.exp ∈ Ioc 0 (2 * q) :=
    support_autocorrelation_subset (one_pos.trans hq) weight
  have pos : 0 < m := by simpa [u.exp_pos] using lower
  have le := calc (m : ℝ)
    _ ≤ 2 * q * u.exp := (div_le_iff₀ u.exp_pos).1 upper
    _ ≤ Q := by grw [hu, Real.exp_log (by positivity), ← sq, hQ]
  simp [Nat.mem_smoothNumbers_of_lt pos (Nat.lt_add_one_of_le (mod_cast le))]
variable (ha : a =O[⊤] ⇑Λ)
include ha
theorem summable_indicator_smoothNumbers {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (Q.smoothNumbers.indicator a) s := by
  have ne : s ≠ 0 := ne_zero_of_re_pos hs
  let χ : ℕ →* ℂ := (riemannZetaSummandHom ne).toMonoidHom
  have euler : Summable fun m : Q.smoothNumbers => ‖χ m‖ :=
    (summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (norm_natCast_cpow_neg_lt_one ·.one_lt hs) Q).1
  have small (m : Q.smoothNumbers) : Λ m ≤ Q := by
    rw [vonMangoldt_apply]
    split_ifs with power
    · grw [Real.log_le_self (by simp),
        Nat.mem_smoothNumbers'.1 m.2 _ (Nat.minFac_prime power.ne_one) (Nat.minFac_dvd _)]
    · simp
  obtain ⟨C, pos, le⟩ := ha.exists_pos
  have series : Summable fun m : Q.smoothNumbers => a m * χ m :=
    (euler.mul_left (C * Q)).of_norm_bounded fun m => by
      grw [norm_mul, isBigOWith_top.1 le, Real.norm_of_nonneg vonMangoldt_nonneg, small m]
  refine ((summable_subtype_iff_indicator (f := a * ⇑χ)).1 series).congr fun m => ?_
  simp [χ, indicator, term_of_ne_zero', ne, cpow_neg, riemannZetaSummandHom, div_eq_mul_inv]
theorem hasLaplaceSingularPart_smoothedSum (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (fun u => smoothedSum q (roughPart Q a) u.exp)
      (mellin (ofReal ∘ autocorrelation q) * LSeries a) := by
  set b := roughPart Q a
  let K := mellin (ofReal ∘ autocorrelation q)
  let c := (Q + 1).smoothNumbers.indicator a
  have b_eq : b = a - c := indicator_compl ..
  have small : abscissaOfAbsConv c ≤ (0 : ℝ) := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun y => summable_indicator_smoothNumbers (s := y) ha
  have analytic : AnalyticOnNhd ℂ (-K * LSeries c) {s | 0 < s.re} := fun s hs =>
    ((differentiable_mellin_autocorrelation hq).analyticAt s).neg.mul
      (LSeries_analyticOnNhd c s (small.trans_lt (mod_cast hs)))
  have vanishes (u : ℝ) (hu : u ≤ 0) : smoothedSum q b u.exp = 0 :=
    smoothedSum_roughPart_eq_zero a hq hQ (hu.trans (Real.log_nonneg (by linarith)))
  refine ⟨_, analytic, fun z hz => ?_⟩
  have all : LSeriesSummable a z := LSeriesSummable_of_isBigO_vonMangoldt ha hz
  have few : LSeriesSummable c z := summable_indicator_smoothNumbers ha (one_pos.trans hz)
  obtain ⟨integrable, integral_eq⟩ := integral_smoothedSum hq (b_eq ▸ all.sub few)
  refine ⟨integrable.integrableOn, ?_⟩
  calc _ = LSeries b z * K z := by
        rw [laplace, setIntegral_eq_integral_of_forall_compl_eq_zero
          (by simp +contextual [vanishes]),
          integral_eq]
    _ = _ := by
        simp [b_eq, LSeries_sub all few, K, mul_comm (mellin _ z), sub_mul, ← sub_eq_add_neg]
end LSeries
end

-- Lib.Scheme.FunctionValue
section
open CategoryTheory
open IsLocalRing (closedPoint)
noncomputable section
namespace AlgebraicGeometry
open Scheme (localRing constants HasValue VanishesAt)
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X}
  {f : X.functionField} {z : L} {R : Type} [CommRing R] {t : X ⟶ Spec (.of R)}
  {σ : R →+* L}
def evalAt (p : Spec (.of L) ⟶ X) : X.functionField → L :=
  Function.extend (algebraMap (X.presheaf.stalk (p (closedPoint L))) X.functionField)
    (Scheme.stalkClosedPointTo p) 0
theorem evalAt_algebraMap (a : X.presheaf.stalk (p (closedPoint L))) :
    evalAt p (algebraMap _ X.functionField a) = Scheme.stalkClosedPointTo p a :=
  (IsFractionRing.injective _ X.functionField).extend_apply _ _ a
theorem evalAt_of_notMem (hf : f ∉ localRing (p (closedPoint L))) : evalAt p f = 0 :=
  Function.extend_apply' _ _ _ hf
theorem evalAt_germ {U : X.Opens} (h : p (closedPoint L) ∈ U) (a : Γ(X, U)) :
    evalAt p (X.presheaf.germ U _ (genericPoint_mem h) a) = sectionValue p U a := by
  rw [← algebraMap_germ h, evalAt_algebraMap, stalkClosedPointTo_germ]
theorem value_iff_mem_localRing_and_evalAt_eq :
    HasValue p f z ↔ f ∈ localRing (p (closedPoint L)) ∧ evalAt p f = z := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨⟨a, rfl⟩, evalAt_algebraMap a⟩
  · rintro ⟨⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl, (evalAt_algebraMap a).symm⟩
variable (p) in
theorem isRingHomOn_evalAt : IsRingHomOn (evalAt p) (localRing (p (closedPoint L))) := by
  let e := stalkEquivLocalRing (p (closedPoint L))
  refine .of_ringHom ((Scheme.stalkClosedPointTo p).hom.comp e.symm) (e.surjective.forall.2 ?_)
  simpa using! evalAt_algebraMap
theorem evalAt_ne_zero_iff : evalAt p f ≠ 0 ↔ IsUnitIn (localRing (p (closedPoint L))) f := by
  by_cases hf : f ∈ localRing (p (closedPoint L))
  · obtain ⟨a, rfl⟩ := hf
    rw [evalAt_algebraMap, isUnitIn_algebraMap_iff, ← isUnit_iff_ne_zero]
    exact isUnit_map_iff (Scheme.stalkClosedPointTo p).hom a
  · exact iff_of_false (not_not.2 (evalAt_of_notMem hf)) (mt IsUnitIn.mem hf)
theorem evalAt_eq_zero_iff (hf : f ∈ localRing (p (closedPoint L))) :
    evalAt p f = 0 ↔ VanishesAt (p (closedPoint L)) f := by
  rw [vanishesAt_iff_not_isUnitIn, and_iff_right hf, ← evalAt_ne_zero_iff, not_not]
theorem evalAt_constants (hp : p ≫ t = Spec.map (CommRingCat.ofHom σ)) (r : R) :
    evalAt p (constants t r) = σ r := by
  rw [← germ_constSection, evalAt_germ (U := ⊤) trivial, sectionValue_constSection hp le_top]
theorem evalAt_specMap_comp {M : Type} [Field M] (φ : L →+* M) :
    evalAt (Spec.map (CommRingCat.ofHom φ) ≫ p) f = φ (evalAt p f) := by
  have same := specMap_comp_apply_closedPoint p φ
  by_cases hf : f ∈ localRing (p (closedPoint L))
  ·
    obtain ⟨U, -, mem, a, rfl⟩ := mem_localRing_iff.1 hf
    rw [evalAt_germ mem, evalAt_germ (by rwa [same]),
      sectionValue_specMap_comp (le_preimage_iff_closedPoint_mem.2 mem)]
  · rw [evalAt_of_notMem hf, evalAt_of_notMem (by rwa [same]), map_zero]
theorem value_specMap_comp {M : Type} [Field M] (φ : L →+* M) (h : HasValue p f z) :
    HasValue (Spec.map (CommRingCat.ofHom φ) ≫ p) f (φ z) := by
  rw [value_iff_mem_localRing_and_evalAt_eq] at h ⊢
  rw [specMap_comp_apply_closedPoint, evalAt_specMap_comp]
  exact h.imp_right (congrArg φ)
end AlgebraicGeometry
end
end
