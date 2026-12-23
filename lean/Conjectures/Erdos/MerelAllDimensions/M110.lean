import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M059
import Conjectures.Erdos.MerelAllDimensions.M109

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.SpecialPoint.SplittingField
section
open Matrix Polynomial Submodule
namespace LieLattice
variable {n d l : ℕ} [Fact l.Prime] {L : LieLattice n} {v : PadicPlace l} {ν ν' : Fin n → ℂ}
theorem IsKilling.eq_of_abs_sub_lt (hL : L.IsKilling) (graded : L.IsBoundedGrading d ν)
    (graded' : L.IsBoundedGrading d ν') (commute : ⁅ν, ν'⁆ = 0)
    (close : ∀ j, v.abs (ν' j - ν j) < v.abs (2 * d).factorial) : ν' = ν := by
  have difference := (graded'.sub graded (lie_eq_zero_comm.1 commute)).isDiagonalizable
  refine sub_eq_zero.1 (hL.ad_injective ℂ (difference.ext fun a ha w eigen ↦ ?_))
  obtain ⟨k, le, rfl⟩ := difference.spectrum_subset ha
  suffices k = 0 by simpa [this] using eigen
  by_contra ne
  have dvd : k.natAbs ∣ (2 * d).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 ne) (by grind)
  have large := calc v.abs (2 * d).factorial
    _ ≤ v.abs k.natAbs := IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd
    _ = v.abs k := v.abs.apply_natAbs_eq k
    _ ≤ v.abs.matrixNorm (L.ad ℂ (ν' - ν)) := abs_le_matrixNorm_of_mem_spectrum ha
    _ ≤ v.abs.supNorm (ν' - ν) := matrixNorm_ad_le
  have pos : 0 < v.abs (2 * d).factorial := v.abs.pos (mod_cast Nat.factorial_ne_zero _)
  obtain ⟨j, far⟩ := v.abs.exists_le_of_le_supNorm pos large
  exact far.not_gt (close j)
theorem IsKilling.comp_eq_self_of_ad_mem_adjoin (hL : L.IsKilling) {h ν : Fin n → ℂ} {S}
    (grading : L.IsGradingElement h S) (graded : L.IsGradingElement ν)
    (polynomial : L.ad ℂ ν ∈ Algebra.adjoin ℂ {L.ad ℂ h}) {φ : ℂ →+* ℂ} (fixes : φ ∘ h = h) :
    φ ∘ ν = ν := by
  obtain ⟨P, P_eq⟩ := Algebra.adjoin_mem_exists_aeval ℂ _ polynomial
  have eigen (k : ℤ) (v) (hv : v ∈ L.degreePart h k) : L.ad ℂ ν *ᵥ v = P.eval (k : ℂ) • v :=
    P_eq ▸ aeval_mulVec_eq_eval_smul (mem_degreePart.1 hv) P
  apply hL.ad_injective ℂ
  rw [← map_ad]
  refine grading.map_eq φ eigen fun k v hv ↦ ?_
  rw [fixes] at hv
  obtain rfl | ne := eq_or_ne v 0
  · simp
  obtain ⟨j, integer⟩ : ∃ j : ℤ, P.eval (k : ℂ) = j := graded.exists_eq_intCast ne (eigen k v hv)
  rw [eigen k v hv, integer, map_intCast]
end LieLattice
theorem AbsoluteValue.IsPadic.hasGoodReductionUpTo {n d l : ℕ} {L : LieLattice n} {K : Type}
    [Field K] {v : AbsoluteValue K ℝ} (hv : v.IsPadic l) (dim_lt : n < d)
    (not_dvd : ¬ l ∣ (2 * d).factorial * (L.killing ℤ).det.natAbs) : L.HasGoodReductionUpTo v d 1 :=
  ⟨dim_lt, by rw [hv.apply_natCast_eq_one_iff.2 not_dvd, one_mul]⟩
namespace HermitianDatum
variable {n s : ℕ} {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ}
  {ν : Fin n → ℂ} {τ : GrowthScale}
theorem matrixNorm_proj_le (Z : Submodule ℚ (Fin n → ℚ)) {l : ℕ} [Fact l.Prime] (v : PadicPlace l) :
    v.abs.matrixNorm (D.proj Z.complexSpan) ≤ (v.abs (D.den Z))⁻¹ := by
  refine (v.abs.matrixNorm_le_iff (by positivity)).2 fun i j ↦
    v.abs_le_inv_of_isIntegral (D.proj Z).den_pos ?_
  have entry : ((D.proj Z).num i j : ℂ) = D.den Z * D.proj Z.complexSpan i j :=
    (have eqStep1 := map_num_proj Z ℂ; congr(($eqStep1) i j))
  exact entry ▸ isIntegral_intCast _
variable (D 𝔷) in
noncomputable def splittingField : IntermediateField ℚ ℂ :=
  .adjoin ℚ (⋃ ν ∈ D.cocharacters 𝔷.complexSpan, Set.range ν)
theorem splittingField_le_iff {K : IntermediateField ℚ ℂ} :
    D.splittingField 𝔷 ≤ K ↔ ∀ ν ∈ D.cocharacters 𝔷.complexSpan, ∀ i, ν i ∈ K := by
  simp [splittingField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]
theorem apply_mem_splittingField (hν : ν ∈ D.cocharacters 𝔷.complexSpan) (i) :
    ν i ∈ D.splittingField 𝔷 :=
  splittingField_le_iff.1 le_rfl ν hν i
variable (D 𝔷) in
noncomputable abbrev cocharacterDen : ℕ := (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
theorem cocharacterDen_pos : 0 < D.cocharacterDen 𝔷 := by
  positivity [D.isKilling.det_ne_zero, (D.proj 𝔷.centralizer).den_pos]
namespace IsTorusAt
variable (torus : D.IsTorusAt 𝔷 x)
include torus
theorem star_eq_neg (hν : ν ∈ D.cocharacters 𝔷.complexSpan) : star ν = -ν := by
  obtain ⟨c, graded⟩ := hν.2.exists_isBoundedGrading
  have conj_mem : -star ν ∈ 𝔷.complexSpan :=
    neg_mem (𝔷.ringEquiv_comp_mem_complexSpan hν.1 starRingAut)
  have conj_graded : D.IsBoundedGrading c (-star ν) := .neg (graded.comp (starRingEnd ℂ))
  have difference := graded.sub conj_graded (torus.lie_eq_zero hν.1 conj_mem)
  have mem := sub_mem hν.1 conj_mem
  obtain ⟨a, real⟩ : ∃ a, ν - -star ν = Complex.ofRealHom ∘ a :=
    ⟨fun i ↦ 2 * (ν i).re, funext fun i ↦ by simp [Complex.add_conj]⟩
  rw [real] at difference mem
  replace difference : D.IsBoundedGrading (2 * c) a := (D.isGradingElement_comp_iff _).1 difference
  replace mem : a ∈ 𝔷.realSpan := (ringHom_comp_mem_piBaseChange_iff _).1 mem
  obtain ⟨P, k, ad_eq : D.ad ℝ a = conjDiagonal P k⟩ :=
    difference.isDiagonalizable.exists_eq_conjDiagonal
  have nonneg : 0 ≤ a ⬝ᵥ D.killing ℝ *ᵥ a := by
    rw [D.killing_self_of_ad_eq ad_eq]
    positivity
  have fixed : ⁅x, a⁆ = 0 := lie_eq_zero_of_le_stabilizer torus.le_stabilizer mem
  obtain rfl : a = 0 := by_contra fun ne ↦
    nonneg.not_gt (D.killing_neg_of_lie_eq_zero (mem_periodPoints torus.mem) fixed ne)
  simpa [eq_neg_iff_add_eq_zero, add_comm] using real
theorem supNorm_le_inv_abs_of_mem_cocharacters {l : ℕ} [Fact l.Prime] (v : PadicPlace l)
    (hν : ν ∈ D.cocharacters 𝔷.complexSpan) :
    v.abs.supNorm ν ≤ (v.abs (D.cocharacterDen 𝔷))⁻¹ := by
  have hZ := torus.isNormalisedSubalgebra.centralizer
  have regular := D.nondegenerateOn_piBaseChange hZ.nondegenerateOn_killing ℂ
  have central : ν ∈ 𝔷.centralizer.complexSpan ⊓ 𝔷.centralizer.complexSpan.centralizer :=
    ⟨piBaseChange_mono torus.le_centralizer hν.1,
      fun _ ↦ D.lie_eq_zero_of_le_centralizer le_rfl hν.1⟩
  have pairing : v.abs.supNorm (D.killing ℂ *ᵥ ν) ≤ (v.abs (D.den 𝔷.centralizer))⁻¹ :=
    (hν.2.supNorm_killing_mulVec_le regular central).trans (matrixNorm_proj_le _ v)
  have cramer : v.abs (D.killing ℤ).det * v.abs.supNorm ν ≤ (v.abs (D.den 𝔷.centralizer))⁻¹ :=
    (v.abs.abs_det_mul_supNorm_le _ ν).trans (by simpa using! pairing)
  have det_pos : 0 < v.abs (D.killing ℤ).det := v.abs.pos (mod_cast D.isKilling)
  rwa [Nat.cast_mul, map_mul, v.abs.apply_natAbs_eq, mul_inv, le_inv_mul_iff₀ det_pos]
variable (hτ : τ.DimAbsorbs (2 ^ ·)) (disc : D.DiscrLE τ s) (den : D.den 𝔷.centralizer ≤ τ s)
include hτ disc den
theorem exists_isSmallNumberField {c} (mem : ν ∈ 𝔷.complexSpan) (graded : D.IsBoundedGrading c ν)
    (le : c ≤ τ.dim s) : ∃ K : IntermediateField ℚ ℂ, K.IsSmallNumberField τ (s + 25) ∧
      ∃ h ∈ 𝔷.piBaseChange K, D.IsBoundedGrading c h ∧ algebraMap K ℂ ∘ h = ν := by
  have n_le := disc.dim_le
  obtain ⟨𝒮, card_le : 𝒮.card ≤ (2 * c + 1) ^ n, mem_iff⟩ :=
    D.isKilling.exists_finset_isBoundedGrading_card_le (fun _ ha _ ↦ torus.lie_eq_zero ha) c
  have conjugate (φ : ℂ ≃+* ℂ) : φ ∘ ν ∈ 𝒮 :=
    mem_iff.2 ⟨ringEquiv_comp_mem_complexSpan mem φ, graded.comp φ.toRingHom⟩
  let q := (2 * c).factorial * D.cocharacterDen 𝔷
  have hq : q ∈ Set.Ioc 0 (τ (s + 20)) :=
    ⟨mul_pos (Nat.factorial_pos _) cocharacterDen_pos,
      by (focus have := (τ.mul_le disc.natAbs_det_le den); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩
  have fixed (l) [Fact l.Prime] (v : PadicPlace l) (not_dvd : ¬ l ∣ q) (σ)
      (inertial : σ ∈ v.inertia) : σ ∘ ν = ν := by
    have unit {k : ℕ} (dvd : k ∣ q) : v.abs k = 1 :=
      v.isPadic_abs.apply_natCast_eq_one_iff.2 (mt (·.trans dvd) not_dvd)
    have integral : v.abs.supNorm ν ≤ 1 := by
      simpa only [unit (dvd_mul_left ..), inv_one] using
        torus.supNorm_le_inv_abs_of_mem_cocharacters v (graded.mem_cocharacters mem)
    obtain ⟨mem', graded'⟩ := mem_iff.1 (conjugate σ)
    refine D.isKilling.eq_of_abs_sub_lt (v := v) graded graded' (torus.lie_eq_zero mem mem')
      fun j ↦ ?_
    rw [unit (dvd_mul_right ..)]
    simpa using! inertial.abs_sub_lt _ ((v.abs.le_supNorm j).trans integral)
  let K := IntermediateField.adjoin ℚ (Set.range ν)
  let ι := algebraMap K ℂ
  have small : K.IsSmallNumberField τ (s + 25) :=
    IntermediateField.isSmallNumberField_adjoin_of_inertia_fixed (card_le.trans (by (focus (with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      conjugate hq fixed
  exact ⟨K, small, fun i ↦ ⟨ν i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (ringHom_comp_mem_piBaseChange_iff ι).1 mem, (D.isGradingElement_comp_iff ι).1 graded, rfl⟩
theorem exists_isSmallNumberField_le_polynomialsIn :
    ∃ K : IntermediateField ℚ ℂ, K.IsSmallNumberField τ (s + 35) ∧
      ∃ h ∈ 𝔷.centralizer.centralizer.piBaseChange K, D.IsBoundedGrading (8 ^ n) h ∧
        𝔷.complexSpan ≤ D.polynomialsIn (D.ad ℂ (algebraMap K ℂ ∘ h)) := by
  obtain ⟨ν, mem, graded, generates, -⟩ := torus.exists_forall_ad_mem_adjoin
  have den_le : D.den 𝔷.centralizer.centralizer.centralizer ≤ τ (s + 10) := by
    rw [D.centralizer_centralizer_centralizer]
    (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  have degree_le : 8 ^ n ≤ τ.dim (s + 10) := by (focus have := (disc.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨K, hK, h, h_mem, h_graded, descends : algebraMap K ℂ ∘ h = ν⟩ :=
    torus.centralizer_centralizer.exists_isSmallNumberField hτ (disc.mono le_self_add) den_le
      mem graded degree_le
  exact ⟨K, hK, h, h_mem, h_graded, descends ▸ generates⟩
theorem isSmallNumberField_splittingField :
    (D.splittingField 𝔷).IsSmallNumberField τ (s + 35) := by
  obtain ⟨K, hK, h, -, graded, generates⟩ :=
    torus.exists_isSmallNumberField_le_polynomialsIn hτ disc den
  refine hK.of_le (splittingField_le_iff.2 fun ν hν i ↦ ?_)
  have invariant (φ : ℂ ≃+* ℂ) (fixes : ∀ a ∈ K, φ a = a) : φ ∘ ν = ν :=
    D.isKilling.comp_eq_self_of_ad_mem_adjoin (graded.comp (algebraMap K ℂ)) hν.2
      (generates hν.1) (φ := φ) (funext fun j ↦ fixes _ (h j).2)
  exact K.mem_of_forall_ringEquiv_eq fun φ fixes ↦ congrFun (invariant φ fixes) i
end IsTorusAt
end HermitianDatum
end

-- Lib.Hermitian.Cusp.TranslateSize
section
open Matrix Complex
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n}
namespace Cusp
variable {c : D.Cusp} {x y : Fin n → ℝ}
variable {σ : GrowthScale} {s : ℕ} (size : D.toLieLattice.SizeIn σ s) (small : ‖c.N‖ ≤ σ s)
include size small
theorem norm_combination_le {𝕜 : Type} [RCLike 𝕜] (z : Fin c.m → 𝕜) :
    ‖c.combination z‖ ≤ σ (s + 1) * ‖z‖ := by
  have N_le (j : Fin c.m) : ‖((↑) : ℤ → 𝕜) ∘ c.N j‖ ≤ σ s := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Function.comp_apply, ← RCLike.ofReal_intCast, RCLike.norm_ofReal]
    exact (norm_le_pi_norm (c.N j) i).trans ((norm_le_pi_norm c.N j).trans small)
  have m_le := c.card_le.trans size.dim_le
  grw [combination_apply, norm_sum_smul_le_card_mul N_le z]
  gcongr
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
open scoped Matrix.Norms.Operator in
theorem norm_ad_combination_le (z : Fin c.m → ℂ) :
    ‖D.ad ℂ (c.combination z)‖ ≤ σ (s + 3) * ‖z‖ := by
  grw [size.norm_ad_le_growthScale, norm_combination_le size small, ← mul_assoc]
  gcongr
  (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))
variable (hx : x ∈ D.domainNormLE (σ s))
include hx
theorem hodgeNormSq_combination_le_one :
    D.hodgeNormSq x (c.combination fun _ ↦ (σ (s + 20) : ℝ)⁻¹) ≤ 1 :=
  calc _ ≤ σ (s + 10) * n * (σ (s + 1) * (σ (s + 20) : ℝ)⁻¹) ^ 2 := by
        grw [← one_smul (GL (Fin n) ℤ) (c.combination _),
          (isShortBasis_one_of_mem_domainNormLE size hx).hodgeNormSq_act_le,
          norm_combination_le size small, pi_norm_const_le, Real.norm_of_nonneg (by positivity)]
    _ = σ (s + 10) * n * σ (s + 1) ^ 2 / σ (s + 20) ^ 2 := by ring
    _ ≤ 1 := div_le_one_of_le₀ (le_trans (by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact Nat.cast_nonneg _); positivity)))
      (le_self_pow₀ (σ.one_le_cast _) two_ne_zero)) (by positivity)
theorem exists_isTranslate_one_le_mul_automorphyFactor (base : ‖D.base‖ ≤ σ s) :
    let g := c.translation fun _ ↦ -(I * ((σ (s + 20))⁻¹ : ℝ))
    ∃ y, D.IsTranslate g x y ∧ ‖y‖ ≤ σ (s + 20) ∧ 1 ≤ σ (s + 80) * ‖D.automorphyFactor g x‖ := by
  intro g
  obtain ⟨y, down, near, shrink⟩ := c.exists_isTranslate_neg hx.1 (fun _ ↦ by positivity)
    (hodgeNormSq_combination_le_one size small hx)
  have y_le : ‖y‖ ≤ σ (s + 9) * (1 + ‖x‖) * 2 := near.norm_right_le_mul_one_add_norm_left size
  refine ⟨y, down, y_le.trans (by (focus have := (hx.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; positivity))), ?_⟩
  set J := ‖D.automorphyFactor g x‖
  calc 1 ≤ σ (s + 20) * (1 + ‖x‖) ^ n * D.kernelMetric x := one_le_mul_kernelMetric size base hx.1
    _ ≤ σ (s + 20) * (1 + σ s) ^ n * 2 ^ n * J := by grw [shrink, hx.2, ← mul_assoc]
    _ ≤ σ (s + 80) * J := by
        gcongr
        (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity))
end Cusp
end HermitianDatum
end
end

-- New.WittVanishing.FractionHeight.Main
section
open NumberField Discrete CatZeroCone DigitHeight.DigitWeight Finset Function Subring
  FractionHeight FiltrationCone
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DigitHeight.HeightScales
variable {F ι γ : Type} [Field F] [NumberField F] {n j t₀ : ℕ} {S : HeightScales F n} [Fintype ι]
  [DecidableEq ι] [Fintype γ] [DecidableEq γ] {κ : γ → ℝ≥0} {D : 𝓞 F}
  {z : γ → 𝓞 F}
theorem IsSmallSystem.htSubExcess_le_of_two_centres {t q Ψ t' q' Ψ' a b}
    {T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ)} (h : IsSmallSystem t q Ψ κ T D z)
    (h' : IsSmallSystem t' q' Ψ' κ T D z) (prod_eq : ∏ i, q i = t₀ * 2 ^ a)
    (prod_eq' : ∏ i, q' i = t₀ * 3 ^ b) (pos : 0 < t₀) (hD : D ≠ 0) :
    htSubExcess 3 t₀ (T.point (flagWeight κ)) (T.pointWithNoise hD z) ≤ S.J / 2 := by
  set s := T.pointWithNoise hD z
  let c (u : ℕ) := htSubExcess 3 u (T.point (flagWeight κ)) s
  have upper : c (t₀ * 2 ^ a) ≤ S.J / S.U ^ 2 := prod_eq ▸ h.htSubExcess_pointWithNoise_le hD
  have upper' : c (t₀ * 3 ^ b) ≤ S.J / S.U ^ 2 := prod_eq' ▸ h'.htSubExcess_pointWithNoise_le hD
  have log_le : Real.log (t₀ * 2 ^ a * 3 ^ b : ℕ) ≤ S.U * S.J := by
    grw [Nat.le_mul_of_pos_left (3 ^ b) pos, Nat.cast_mul, Real.log_mul (by positivity)
      (by positivity), ← prod_eq, ← prod_eq', h.log_prod_le, h'.log_prod_le]
    exact S.scales.le_monomial
  have short : ‖s‖ ≤ S.U ^ 2 :=
    DigitUniformTuple.norm_point_le _ (h.isModerate (by simp [flagWeight_eq_add κ]))
  have lower : -S.θ ≤ c (t₀ * 2 ^ a * 3 ^ b) :=
    neg_θ_le_htSubExcess log_le (h.hasNegligibleHeight (by simp)) (by norm_num)
      (short.trans S.scales.le_monomial)
  have modular : c t₀ + c (t₀ * 2 ^ a * 3 ^ b) = c (t₀ * 2 ^ a) + c (t₀ * 3 ^ b) := by
    have coprime : (2 ^ a).Coprime (3 ^ b) := .pow _ _ rfl
    unfold c htSubExcess
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith [excess_add_excess (u := t₀) coprime.cast (by simp [pos.ne']) s
      (T.point (flagWeight κ))]
  linarith [(S.scales.le_monomial : S.J / S.U ^ 2 + S.J / S.U ^ 2 + S.θ ≤ S.J / 2)]
omit [DecidableEq γ] in
theorem pair_point_add_le {σ} [Fintype σ] (Y : S.DigitUniformTuple σ) (E : S.DigitUniformTuple γ)
    (B) {A B'} {a c : ℝ≥0} (hA : ∀ α, A α ≤ a • low n n)
    (hB' : ∀ β, B' β ≤ c • low n n) :
    letI b := (S.divisorPairing t₀).pair (Y.point A)
    b (E.point (B + B')) ≤
      b (E.point B) + Real.log t₀ * (n * (Fintype.card σ * a * (Fintype.card γ * c))) := by
  rw [← sub_le_iff_le_add']
  calc _ ≤ ‖Y.point A‖ * (Real.log t₀ * dist (E.point (B + B')) (E.point B)) := by
        simpa using (S.divisorPairing t₀).pair_sub_pair_le_mul_dist_right ..
    _ ≤ Real.log t₀ * (‖Y.point A‖ * ‖E.point B'‖) := by
        grw [E.point_add, dist_comm, dist_self_coneAdd, mul_left_comm]
    _ ≤ _ := by
        grw [Y.norm_point_le_sqrt_mul hA, E.norm_point_le_sqrt_mul hB', mul_mul_mul_comm,
          Real.mul_self_sqrt n.cast_nonneg]
        exact norm_nonneg _
section Noise
variable {T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ)}
  (fresh : Independent (T.restrict .inl) (T.restrict .inr)) (pos : 0 < j) (hD : D ≠ 0)
  {Y : S.DigitUniformTuple Unit} (hY : ∀ ω, Y ω () = ∑ β, z β * T.restrict .inr ω β)
include fresh pos hY
theorem ht_sub_pair_le_of_independent {B η} (hη : (T.restrict .inr).point B = η)
    (le : Real.log t₀ * ‖η‖ ≤ S.Λ) :
    letI ξ := Y.point fun _ => low n j
    letI s := T.pointWithNoise hD z
    S.ht ξ - (S.divisorPairing t₀).pair ξ η ≤
      lipschitzHeight (3 * S.Λ) s - (S.divisorPairing t₀).pair s η := by
  subst hη
  set a := T.restrict .inl
  set G := T.restrict .inr
  let T' := T.addConstant hD z
  let o : LowExponent ι S.U j := ⟨0, by simpa⟩
  let A := update (jetWeight + flagWeight (S := S) (0 : γ → _)) (.inl o) 0
  have weights : jetWeight + flagWeight 0 = Pi.single (.inl o) (low n j) + A := funext fun x => by
    obtain rfl | ne := eq_or_ne x (.inl o)
    · simp [A, jetWeight, flagWeight, o]
    · simp [A, ne]
  let N (x) (_ : Unit) := D * a x o
  have constant : ⇑(T'.restrict (.punit (.inl o))) = Y + N := by
    ext1 x
    ext1
    rw [Pi.add_apply, Pi.add_apply, hY]
    simpa [o, add_comm] using! T.addConstant_inl hD x o
  have others := calc T'.point A
    _ = T.point A := point_addConstant fun e eq => by simp [A, show e = o from Subtype.ext eq]
    _ = a.point (A ∘ .inl) := .symm <| T.point_restrict_comp .inl <|
        Sum.rec (by simp) (by simp [A, jetWeight, flagWeight])
  have s_eq : T.pointWithNoise hD z =
      (ConeAdd.coneAdd (S.digitPoint (fun _ => low n j) (⇑Y + N)) (a.point (A ∘ .inl))) := by
    rw [DigitUniformTuple.pointWithNoise, weights, T'.point_add, others, T'.point_single,
      DigitUniformTuple.point, constant]
  have on_G : FactorsThrough Y G := fun x y same => by simp [funext_iff, hY, same]
  have on_a : N.FactorsThrough a := fun x y same => by simp only [N, same]
  let b (x : S.toFiltrationCone) := (S.divisorPairing t₀).pair x (G.point B)
  have moved : IsLocalSum S.Λ b := isLocalSum_divisorPairing (by simpa)
  have invariant (g : LocalPerm) (fixes : g • ⇑G = G) : ∀ x, b (g • x) = b x :=
    divisorPairing_localPerm_smul _ (G.dependsOnVar_point g fixes)
  have acute : 0 ≤ b (ModP.info _ a) := by
    simpa [fresh.inner_eq_zero ModP.dependsOnVar_info G.dependsOnVar_point] using
      (S.divisorPairing t₀).inner_le (ModP.info _ a) (G.point B)
  set ξ := Y.point fun _ => low n j
  set s := T.pointWithNoise hD z
  calc S.ht ξ - b ξ
    _ ≤ lipschitzHeight (S.Λ + S.Λ) ξ b := moved.sub_le_lipschitzHeight
    _ ≤ lipschitzHeight (S.Λ + S.Λ) s b :=
        s_eq ▸ lipschitzHeight_le_of_independent (Y.hasFullNorm_weight _) on_G fresh.symm on_a
          a.dependsOnVar_point invariant acute
    _ ≤ lipschitzHeight (S.Λ + 2 * S.Λ) s - b s := moved.lipschitzHeight_le_sub
    _ = lipschitzHeight (3 * S.Λ) s - b s := by rw [show S.Λ + 2 * S.Λ = 3 * S.Λ by ring]
theorem IsSmallSystem.ht_sub_pair_le {t q Ψ} (h : IsSmallSystem t q Ψ κ T D z)
    (log_le : S.W ^ 4 * Real.log t₀ ≤ 2 * S.J) :
    letI ξ := Y.point fun _ => low n j
    S.ht ξ - (S.divisorPairing t₀).pair ξ ((T.restrict .inr).point (κ · • low n n)) ≤
      htSubExcess 3 t₀ (T.point (flagWeight κ)) (T.pointWithNoise hD z) + S.J / 2 := by
  let T' := T.addConstant hD z
  set s := T.pointWithNoise hD z
  set b := S.divisorPairing t₀
  set ω := T.point (flagWeight κ)
  set η := (T.restrict .inr).point (κ · • low n n)
  let B : LowExponent ι S.U j ⊕ γ → DigitWeight n := rightWeight κ
  have split : flagWeight κ = B + flagWeight 0 := flagWeight_eq_add κ
  have η_eq : η = T.point B := T.point_restrict_comp (A := B) .inr (by simp [B])
  have light (x : LowExponent ι S.U j ⊕ γ) :
      jetWeight x + flagWeight 0 x ≤ (n : ℝ≥0) • low n n :=
    jetWeight_add_flagWeight_le (mod_cast h.order_le) (fun _ => zero_le) x
  have J_pos := S.J_pos
  replace log_le : Real.log t₀ ≤ 2 * S.J / S.W ^ 4 :=
    (le_div_iff₀' S.scales.pos_of_isMonomial).2 log_le
  let N := Fintype.card (LowExponent ι S.U j ⊕ γ)
  have raised := calc b.pair s ω
    _ ≤ b.pair s η + Real.log t₀ * (n * (N * n) ^ 2) := by
        simpa only [η_eq, ω, split, sq] using!
          pair_point_add_le T' T B (B' := flagWeight 0) light fun x => (light x).trans' (by simp)
    _ ≤ b.pair s η + 2 * S.J / S.W ^ 4 * (n * (2 * S.W * n) ^ 2) := by
        grw [log_le, show (N : ℝ) ≤ 2 * S.W from mod_cast h.card_le_two_mul]
    _ ≤ b.pair s η + S.J / 2 := add_le_add_right S.scales.le_monomial _
  have acute : 0 ≤ ⟪s, ω⟫ := by
    have ω_eq : T'.point (flagWeight κ) = ω :=
      point_addConstant (by simp +contextual [flagWeight])
    rw [← ω_eq, T'.inner_point]
    exact profileInner_nonneg ..
  have η_le : Real.log t₀ * ‖η‖ ≤ S.Λ := by
    grw [η_eq, T.norm_point_le (h.isModerate (by simp [split, add_left_comm _ B])), log_le]
    exact S.scales.le_monomial
  calc _ ≤ lipschitzHeight (3 * S.Λ) s - b.pair s η :=
        ht_sub_pair_le_of_independent fresh pos hD hY rfl η_le
    _ ≤ lipschitzHeight (3 * S.Λ) s - b.pair s ω + S.J / 2 := by linarith [raised]
    _ ≤ lipschitzHeight (3 * S.Λ) s - b.excess s ω + S.J / 2 := by
        gcongr
        exact sub_le_self _ (mul_nonneg b.weight_nonneg acute)
end Noise
omit [DecidableEq γ] in
theorem SmallInterpolants.exists_isSmallSystem {R : Subring (𝓞 F)} (P : S.SmallInterpolants R)
    [DecidableEq P.Variable] {ℓ : ℕ} (hℓ : ℓ ∈ Set.Icc 2 3)
    (log_mem : S.W ^ 4 * Real.log t₀ ∈ Set.Icc S.J (2 * S.J)) (card_le : Fintype.card γ ≤ S.W)
    {T : S.DigitUniformTuple (LowExponent P.Variable S.U j ⊕ γ)}
    (small : ∀ ω x, T ω x ∈ logHouseBall ⊥ S.U) (κ_le : ∀ β, κ β ≤ S.W ^ 5)
    {d : ℕ} (fraction : ∀ β, S.IsSmallFraction R t₀ (κ β) (z β / t₀ ^ d)) (hj : j ≤ n) :
    ∃ t q Ψ, IsSmallSystem t q Ψ (κ · + 4 * S.W ^ 4) T (t₀ ^ (d + 3 * S.W ^ 4)) (P.m * z ·) ∧
      ∃ M : ℕ, ∏ i, q i = t₀ * ℓ ^ M := by
  obtain ⟨t, q, M, chain, prod_eq, centre⟩ := P.exists_isFarChain hℓ log_mem
  choose r r_le x hx fraction using fraction
  choose Ψ interpolates degree_le abs_le using fun β =>
    centre.hasInterpolant_div hℓ log_mem (hx β)
  have value (β) : ((P.m * z β : 𝓞 F) / (t₀ ^ (d + 3 * S.W ^ 4) : 𝓞 F) : F) =
      P.m * (x β / t₀ ^ r β) / t₀ ^ (3 * S.W ^ 4) := by
    simp [← fraction, div_div, mul_div_assoc, pow_add]
  refine ⟨t, q, Ψ, ?_, M, prod_eq⟩
  exact
    { chain with
      card_le, abs_le
      order_le := hj
      card_variable_le := P.card_variable_le
      degree_le β := calc ((Ψ β).totalDegree : ℝ≥0)
        _ ≤ r β + 4 * S.W ^ 4 := mod_cast degree_le β
        _ ≤ κ β + 4 * S.W ^ 4 := by grw [r_le]
      weight_le β := calc κ β + 4 * S.W ^ 4
        _ ≤ S.W ^ 5 + 4 * S.W ^ 4 := by grw [κ_le]
        _ ≤ S.U := S.scales.le_monomial (x := S.W ^ 5 + 4 * S.W ^ 4) (y := S.U)
      interpolates β := value β ▸ (interpolates β).mono hj
      mem := small }
theorem SmallInterpolants.ht_sub_pair_le {R : Subring (𝓞 F)} (P : S.SmallInterpolants R)
    (log_mem : S.W ^ 4 * Real.log t₀ ∈ Set.Icc S.J (2 * S.J)) (card_le : Fintype.card γ ≤ S.W)
    (G : S.DigitUniformTuple γ) (small : ∀ ω β, G ω β ∈ Subring.logHouseBall ⊥ S.U)
    (κ_le : ∀ β, κ β ≤ S.W ^ 5) {d : ℕ}
    (fraction : ∀ β, S.IsSmallFraction R t₀ (κ β) (z β / t₀ ^ d)) (hj : j ∈ Set.Ioc 0 n)
    {Y : S.DigitUniformTuple Unit} (hY : ∀ ω, Y ω () = ∑ β, z β * G ω β) :
    letI ξ := Y.point fun _ => low n j
    S.ht ξ - (S.divisorPairing t₀).pair ξ (G.point (κ · • low n n)) ≤
      (1 + 8 * n * Fintype.card γ) * S.J := by
  classical
  obtain ⟨a, indep, -, a_small⟩ :=
    S.exists_independent (LowExponent P.Variable S.U j) G.dependsOnFinite
  have full : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) (concat a G) := by
    convert a.hasFullNorm.sumElim (V' := 0) G.hasFullNorm (indep.comp id (0, ·)) (by simp)
    all_goals simp
  let T : S.DigitUniformTuple (_ ⊕ γ) := ⟨concat a G, full⟩
  have pos : 0 < t₀ := S.pos_of_le_mul_log log_mem.1
  let κ' (β) := κ β + 4 * S.W ^ 4
  let D' := (t₀ : 𝓞 F) ^ (d + 3 * S.W ^ 4)
  have hD' : D' ≠ 0 := pow_ne_zero _ (mod_cast pos.ne')
  have system (ℓ) (hℓ : ℓ ∈ Set.Icc 2 3) :
      ∃ t q Ψ, IsSmallSystem t q Ψ κ' T D' (P.m * z ·) ∧ ∃ M : ℕ, ∏ i, q i = t₀ * ℓ ^ M :=
    P.exists_isSmallSystem hℓ log_mem card_le (fun ω => Sum.rec (a_small ω) (small ω)) κ_le
      fraction hj.2
  obtain ⟨t, q, Ψ, h, M, prod_eq⟩ := system 2 (by simp)
  obtain ⟨t', q', Ψ', h', M', prod_eq'⟩ := system 3 (by simp)
  set ξ := Y.point fun _ => low n j
  let b := (S.divisorPairing t₀).pair ξ
  let Y' := Y.map (P.m • .id) (by simp [P.m_ne])
  have hY' (ω) : Y' ω () = ∑ β, P.m * z β * G ω β := by
    simpa [mul_sum, mul_assoc] using! (have eqStep1 := hY ω; congr(P.m * ($eqStep1)))
  have ξ_eq : (Y'.point fun _ => low n j) = ξ := Y.point_map fun _ _ _ => le_rfl
  let s := T.pointWithNoise hD' (P.m * z ·)
  have raised := calc S.ht ξ - b (G.point (κ' · • low n n))
    _ ≤ htSubExcess 3 t₀ (T.point (flagWeight κ')) s + S.J / 2 := by
        simpa only [ξ_eq] using! h.ht_sub_pair_le (T := T) indep hj.1 hD' hY' log_mem.2
    _ ≤ S.J / 2 + S.J / 2 := add_le_add_left (h.htSubExcess_le_of_two_centres h' prod_eq prod_eq' pos hD') _
  have dropped : b (G.point (κ' · • low n n)) ≤
      b (G.point (κ · • low n n)) + Real.log t₀ * (n * (Fintype.card γ * (4 * S.W ^ 4))) := by
    let B' (_ : γ) := (4 * S.W ^ 4 : ℝ≥0) • low n n
    rw [show (κ' · • low n n) = (κ · • low n n) + B' from funext fun _ => add_smul ..]
    simpa using! pair_point_add_le Y G _ (B' := B') (fun _ => low_le_smul le_rfl) fun _ => le_rfl
  linear_combination raised + dropped + 4 * (n * Fintype.card γ : ℝ) * log_mem.2
end DigitHeight.HeightScales
end
end

-- New.WittVanishing.Interpolant.Subrings
section
open NumberField Module FractionHeight Real DigitHeight WittVanishing IntegerVarPolynomial Finset
  Subring
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {E : ℝ} {R : Subring (𝓞 F)}
variable (R n E) in
def SmallInterpolantsAbove : Prop := ∀ S : HeightScales F n,
  logDegreeRootDiscr F ≤ S.W * S.J → 2 * (n ^ 2 + 1) * E ≤ S.J → Nonempty (S.SmallInterpolants R)
theorem smallInterpolantsAbove_of_isCriticalValue {m : 𝓞 F} (m_ne : m ≠ 0)
    (m_le : house (m : F) ≤ exp ((n ^ 2 + 1) * E))
    (critical : ∀ x ∈ R, IsCriticalValue n (m * x)) : SmallInterpolantsAbove n E R := by
  intro S discr_le small
  have size_le := calc 2 * S.L ^ 9 * logDegreeRootDiscr F
    _ ≤ 2 * S.L ^ 9 * (S.W * S.J) := by grw [discr_le]
    _ ≤ S.W ^ 2 * S.J := S.scales.le_monomial
  obtain ⟨s, few, presents⟩ :=
    exists_small_interpolant_of_isCriticalValue S.depth_pos S.log_finrank_le S.le_L size_le
  refine ⟨{ s, m, m_ne, few, interpolates x hx := ?_ }⟩
  obtain ⟨P, hP, vanishes, norm_le⟩ := presents _ (critical x hx)
  refine ⟨P, hP, vanishes, ?_⟩
  have loss_le : S.L ^ 3 * 3 ≤ S.J / 2 := S.scales.le_monomial
  have factor_le := calc 3 ^ S.L ^ 3 * house (m : F)
    _ ≤ exp (S.L ^ 3 * 3 + (n ^ 2 + 1) * E) := by
        grw [m_le, pow_le_exp_mul zero_le_three, exp_add, Nat.cast_pow]
    _ ≤ exp S.J := exp_le_exp.2 (by linarith only [small, loss_le])
  calc houseNorm P
    _ ≤ 3 ^ S.L ^ 3 * house (m * x : F) + exp (S.W ^ 2 * S.J) := norm_le
    _ ≤ exp S.J * house (x : F) + exp (S.W ^ 2 * S.J) := by
        grw [house_mul_le, ← mul_assoc, factor_le]
        exact house_nonneg _
theorem smallInterpolantsAbove_rat : SmallInterpolantsAbove n E (⊤ : Subring (𝓞 ℚ)) := by
  refine fun S _ _ => ⟨∅, 1, ⟨by simp, nofun⟩, one_ne_zero, fun x _ => ?_⟩
  obtain ⟨c, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  refine ⟨.C c, C_mem_ofDegreeLE c, by simp [MvPolynomial.Interpolates],
    le_add_of_le_of_nonneg ?_ (exp_nonneg _)⟩
  rw [houseNorm_C]
  simpa using le_mul_of_one_le_left (house_nonneg (c : ℚ)) (one_le_exp S.J_pos.le)
end WittVanishing
end
end

-- New.Shimura.GaloisOrbit.UniformizedModel.Basic
section
abbrev sourceTypeUp1061.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial Filter Set Topology
noncomputable section
structure UniformizedModel (Pt : Type) [TopologicalSpace Pt] where
  [connected : ConnectedSpace Pt]
  κ : Type
  [fintype : Fintype κ]
  θ : Pt → κ → ℂ
  boundary : Set (Finset κ)
  Γ : Type
  [deck : Group Γ]
  [action : MulAction Γ Pt]
  ζ : ℂ
  isUniformization : IsUniformization Γ θ
  isBoundary : IsBoundary θ univ boundary
  isIntegral_ζ : IsIntegral ℤ ζ
  exists_proportional : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x, ∃ x', Proportional (σ ∘ θ x) (θ x')
instance srcUp10611 : sourceTypeUp1061 (@UniformizedModel.fintype) := @UniformizedModel.fintype
instance srcUp10612 : sourceTypeUp1061 (@UniformizedModel.deck) := @UniformizedModel.deck
instance srcUp10613 : sourceTypeUp1061 (@UniformizedModel.action) := @UniformizedModel.action
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] (M : UniformizedModel Pt)
theorem continuous_θ : Continuous M.θ := M.isUniformization.continuous_θ
theorem ne_zero (x : Pt) : M.θ x ≠ 0 := M.isUniformization.ne_zero x
theorem isOffZeroLocus (x : Pt) : IsOffZeroLocus M.boundary (M.θ x) :=
  M.isBoundary.isOffZeroLocus x trivial
theorem mem_coneOver_of_mem_closure {v} (interior : IsOffZeroLocus M.boundary v)
    (mem : v ∈ closure (coneOver M.θ univ)) : v ∈ coneOver M.θ univ :=
  (M.isBoundary.isSemiproperAt v interior).mem_coneOver_of_mem_closure
    M.continuous_θ.continuousOn (fun x _ ↦ M.ne_zero x) mem
instance : ContinuousConstSMul M.Γ Pt :=
  ⟨M.isUniformization.isQuotientCoveringMap.continuous_const_smul⟩
instance : IsCancelSMul M.Γ Pt := M.isUniformization.isQuotientCoveringMap.isCancelSMul
def ratio (i₀ : M.κ) (x : Pt) (i : M.κ) : ℂ := M.θ x i / M.θ x i₀
structure IsConjugate (σ : ℂ ≃+* ℂ) (x x' : Pt) : Prop where
  map_ζ : σ M.ζ = M.ζ
  proportional : Proportional (σ ∘ M.θ x) (M.θ x')
structure HasEquationsOfSize (b : ℕ) : Prop where
  card_le : Fintype.card M.κ ≤ b
  ζ_mem_smallPolyRoots : M.ζ ∈ Size.smallPolyRoots b ∅
  isSmallConstructible : Size.IsSmallConstructible b (coneOver M.θ Set.univ)
structure Cover where
  Index : Type
  [finite : Finite Index]
  value (i₀ : M.κ) (x : Pt) : Index → ℂ
  twists : Set (Index → Index)
  id_mem : id ∈ twists
  exists_map_value {σ x x'} : M.IsConjugate σ x x' →
    ∃ π ∈ twists, ∀ i₀ a, σ (value i₀ x a) = value i₀ x' (π a)
  continuousAt_value {i₀ x} : M.θ x i₀ ≠ 0 → ∀ a, ContinuousAt (value i₀ · a) x
  size : ℕ
  ncard_twists_le : twists.ncard ≤ size
  isIntegralOfGrowth_value {i₀ x} : M.θ x i₀ ≠ 0 → ∀ a,
    Size.IsIntegralOfGrowth size size (M.ratio i₀ x) (value i₀ x a)
  N : ℕ+
  separated {i₀ x} {O : ValuationSubring ℂ} {π π'} : M.θ x i₀ ≠ 0 →
    IsOffZeroLocus M.boundary (M.θ x) O → O.valuation (N : ℕ) = 1 → π ∈ twists → π' ∈ twists →
    (∀ a, O.valuation (value i₀ x (π a) - value i₀ x (π' a)) < 1) → π = π'
instance srcUp10614 : sourceTypeUp1061 (@Cover.finite) := @Cover.finite
namespace Cover
variable {M} (Λ : M.Cover)
theorem size_pos : 0 < Λ.size :=
  ((ncard_pos (toFinite _)).2 ⟨_, Λ.id_mem⟩).trans_le Λ.ncard_twists_le
def group : Subgroup M.Γ where
  carrier := {γ | ∀ i₀ x a, Λ.value i₀ (γ • x) a = Λ.value i₀ x a}
  mul_mem' hγ hδ i₀ x a := by rw [mul_smul, hγ, hδ]
  one_mem' i₀ x a := by rw [one_smul]
  inv_mem' hγ i₀ x a := by rw [← hγ, smul_inv_smul]
structure IsConjugate (σ : ℂ ≃+* ℂ) (x x' : Pt) : Prop extends M.IsConjugate σ x x' where
  map_value (i₀ a) : σ (Λ.value i₀ x a) = Λ.value i₀ x' a
end Cover
end UniformizedModel
open NumberField
variable {Pt κ : Type} {θ : Pt → κ → ℂ} {b d : ℕ}
variable (θ b) in
def HasSzpiroBound : Prop :=
  ∀ (k : IntermediateField ℚ ℂ) [NumberField k] p,
    HasRatiosIn k (θ p) → absLogHeight (θ p) ≤ b * degreeDiscrError k b
theorem HasSzpiroBound.mono (h : HasSzpiroBound θ b) (le : b ≤ d) : HasSzpiroBound θ d :=
  fun k _ p hp ↦ (h k p hp).trans (mul_degreeDiscrError_mono le le)
end
end

-- Lib.Theta.NullCone.ModularFamily
alias Up0726_funext_iff := funext_iff
section
open Complex Filter Matrix MvPolynomial Size Topology
open scoped Real
noncomputable section
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : ℕ}
variable {f : SiegelSpace ι → κ → ℂ} {w b s : ℕ} {σ : GrowthScale}
variable (M) in
structure SiegelSpace.IsModularImmersion (w b : ℕ) (f : SiegelSpace ι → κ → ℂ) : Prop where
  four_dvd : 4 ∣ M
  polynomial (i) : ∃ Q ∈ smallPolysOver b ∅ _, ∀ τ : SiegelSpace ι,
  eval (τ.thetaNullJet M) Q = f τ i
  law : ∃ t : symplecticGroup ι ℤ → κ → rootsOfUnity (2 * M ^ 2) ℂ × κ,
    IsModularForm w f fun γ τ i ↦ (t γ i).1 • f τ (t γ i).2
  refines : RefinesCoords .univ f (thetaNull · M)
variable [NeZero M]
theorem Siegel.thetaRootOfUnity_mem_smallPolyRoots {σ : GrowthScale} {s : ℕ} (hM : M ≤ σ s) :
    thetaRootOfUnity M ∈ smallPolyRoots (σ (s + 10)) ∅ :=
  mem_smallPolyRoots_of_pow_eq_one (NeZero.pos _) (by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))
    isPrimitiveRoot_thetaRootOfUnity.pow_eq_one
theorem isModularImmersion_thetaNull (dvd : 4 ∣ M) :
    IsModularImmersion M 1 1 (thetaNull (ι := ι) · M) where
  four_dvd := dvd
  polynomial c := ⟨X (c, none), X_mem_smallPolysOver _, by simp [thetaNullJet, thetaNull]⟩
  law := by
    choose ζ φ law using
      (exists_unitaryThetaVector_eq_thetaMultiplier_mul (ι := ι) (M := M) · (by grind))
    have nulls (γ) (τ : SiegelSpace ι) (c) :
        τ.thetaNull M c = τ.thetaMultiplier γ * ζ γ c • (γ • τ).thetaNull M (φ γ c) := by
      simpa [mul_assoc] using! law γ c τ 0
    exact ⟨fun γ c ↦ (ζ γ c, φ γ c), fun γ τ ↦ ⟨τ.thetaMultiplier γ, by simp, funext (nulls γ τ)⟩⟩
  refines := .refl fun τ _ ↦ τ.thetaNull_ne_zero_of_even (by grind)
section
namespace SiegelSpace.IsModularImmersion
end SiegelSpace.IsModularImmersion
open SiegelSpace.IsModularImmersion
theorem SiegelSpace.IsModularImmersion.analyticAt (hf : IsModularImmersion M w b f) (τ : SiegelSpace ι) :
    AnalyticAt ℂ (f ∘ coord.invFun) τ.coord := .pi fun i ↦ by
  obtain ⟨Q, -, value⟩ := hf.polynomial i
  simpa only [Function.comp_apply, ← value] using!
    (AnalyticOnNhd.eval_mvPolynomial Q _ trivial).comp <|
      .pi fun _ ↦ τ.analyticAt_weightedTheta ..
theorem SiegelSpace.IsModularImmersion.continuous (hf : IsModularImmersion M w b f) : Continuous f :=
  continuous_iff_continuousAt.2 fun τ => by
    simpa [Function.comp_def] using
      (hf.analyticAt τ).continuousAt.comp isOpenEmbedding_coord.continuous.continuousAt
theorem SiegelSpace.IsModularImmersion.immersion (hf : IsModularImmersion M w b f) (τ : SiegelSpace ι) :
    IsProjectiveImmersionAt (f ∘ coord.invFun) τ.coord := by
  obtain ⟨e, ne, multiple⟩ := hf.refines (coord.invFun τ.coord) trivial
  exact (τ.isProjectiveImmersionAt_thetaNull hf.four_dvd).of_refines (hf.analyticAt τ) e ne
    (.of_forall fun _ ↦ multiple _ trivial)
theorem SiegelSpace.IsModularImmersion.exists_norm_le (hf : IsModularImmersion M w b f) :
    ∃ C, ∀ τ, ‖f τ‖ ≤ C * ‖τ.thetaNull M‖ ^ w := by
  obtain ⟨t, modular⟩ := hf.law
  choose Q _ value using hf.polynomial
  obtain ⟨S, S_pos, bound⟩ := exists_norm_eval_thetaNullJet_le Q
  have le_thetaMax : ∀ τ, ‖f τ‖ / τ.thetaMax ^ w ≤ S :=
    modular.norm_div_le fun γ τ reduced ↦ (pi_norm_le_iff_of_nonneg S_pos.le).2 fun i ↦ by
      simpa [value, Subgroup.smul_def, Units.smul_def,
        norm_eq_one_of_mem_rootsOfUnity (t γ i).1.2] using bound (t γ i).2 τ reduced
  refine ⟨S * Real.exp (Fintype.card ι) ^ w, fun τ ↦ ?_⟩
  have pos := τ.thetaMax_pos
  have even : Even M := by grind [hf.four_dvd]
  calc ‖f τ‖ ≤ S * τ.thetaMax ^ w := (div_le_iff₀ (by positivity)).1 (le_thetaMax τ)
    _ ≤ _ := by grw [τ.thetaMax_le_mul_norm_thetaNull even, mul_pow, mul_assoc]
theorem SiegelSpace.IsModularImmersion.isSemiproperAt (hf : IsModularImmersion M w b f) {e : ThetaChar ι M → κ}
    (nulls : ∀ τ, f τ ∘ e ∈ ℂ ∙ τ.thetaNull M) {y : κ → ℂ}
    (off : IsOffZeroLocus (cuspSupports ι M) (y ∘ e)) : IsSemiproperAt f .univ y := by
  obtain ⟨t, modular⟩ := hf.law
  have translate (γ) (τ : SiegelSpace ι) :
      Proportional (fun i ↦ (t γ i).1 • f τ (t γ i).2) (f (γ⁻¹ • τ)) :=
    have ⟨j, _, law⟩ := modular γ (γ⁻¹ • τ)
    ⟨j, left_ne_zero_of_smul (law.symm.trans_ne (hf.refines.ne_zero _ trivial)), by simpa using law⟩
  have same {γ γ'} (eq : t γ = t γ') (τ) : Proportional (f (γ⁻¹ • τ)) (f (γ'⁻¹ • τ)) :=
    (translate γ τ).symm.trans (by simpa only [eq] using translate γ' τ)
  obtain ⟨Y, near⟩ := off.exists_eventually_isFarFromZeroLocus
  obtain ⟨K₀, compact, represent⟩ := exists_isCompact_smul_mem (ι := ι) hf.four_dvd Y
  let δ := Function.invFun t
  let K := ⋃ q, ((δ q)⁻¹ • ·) '' K₀
  have moved (γ : symplecticGroup ι ℤ) (τ) (mem : τ ∈ K₀) : f (γ⁻¹ • τ) ∈ coneOver f K :=
    ⟨_, Set.mem_iUnion_of_mem (t γ) ⟨τ, mem, rfl⟩, same Function.apply_invFun_apply τ⟩
  have y_ne : y ≠ 0 :=
    have ⟨_, _, chart⟩ := exists_mem_cuspSupports_iff.1 off 0
    Function.ne_iff.2 ⟨_, chart.1⟩
  refine ⟨y_ne, K, K.subset_univ, isCompact_iUnion fun q => compact.image (continuous_const_smul _),
    ?_⟩
  filter_upwards [(Pi.continuous_precomp e).continuousAt.eventually near] with z far τ _ line
  obtain ⟨γ, mem⟩ := represent τ (far.of_mem_span (mapsTo_comp_span (nulls τ) line))
  simpa using moved γ _ mem
theorem SiegelSpace.IsModularImmersion.isImmersed (hf : IsModularImmersion M w b f) :
    (coneOver f .univ).IsImmersed (Fintype.card (Sym2 ι) + 1) := by
  have onto : coord.invFun '' .range (coord (ι := ι)) = .univ :=
    Set.eq_univ_of_forall fun τ => ⟨_, ⟨τ, rfl⟩, τ.invFun_coord⟩
  simpa [← onto, coneOver_image] using Up0706_isImmersed_coneOver isOpen_range_coord
    (isConnected_range isOpenEmbedding_coord.continuous) (Set.forall_mem_range.2 hf.immersion)
theorem isBoundary_thetaNull (dvd : 4 ∣ M) :
    IsBoundary (thetaNull (ι := ι) · M) .univ (cuspSupports ι M) where
  isOffZeroLocus τ _ := τ.isOffZeroLocus_thetaNull dvd
  isSemiproperAt _ := (isModularImmersion_thetaNull dvd).isSemiproperAt (e := id)
    fun _ ↦ Submodule.mem_span_singleton_self _
theorem SiegelSpace.IsModularImmersion.isBoundary (hf : IsModularImmersion M w b f) :
    IsBoundary f .univ {T | ∃ τ, ∀ i, f τ i ≠ 0 → i ∈ T} where
  isOffZeroLocus τ _ := ⟨.filter (f τ · ≠ 0) .univ, ⟨τ, by simp⟩, by simp⟩
  isSemiproperAt y := by
    rintro ⟨T, ⟨τ, support⟩, off⟩
    obtain ⟨e, ne, nulls⟩ := hf.refines τ trivial
    have mem : f τ ∘ e ∈ thetaNullCone ι M := ⟨τ, trivial, .of_mem_span (nulls τ trivial) ne⟩
    exact hf.isSemiproperAt (nulls · trivial) <|
      (isBoundary_thetaNull hf.four_dvd).isOffZeroLocus_of_forall mem
        fun c ne ↦ (off _ (support _ ne)).1
variable (hf : IsModularImmersion M w b f) (hσ : σ.Absorbs id)
  (data_le : Fintype.card ι + Fintype.card κ + M + w + b ≤ σ s)
include hf hσ data_le
theorem SiegelSpace.IsModularImmersion.exists_linearMap_eq_zero_iff_eval_eq_zero {k : ℕ} (hk : k ≤ σ (s + 110)) :
    ∃ (ρ : Type) (_ : Fintype ρ) (L : MvPolynomial κ ℂ →ₗ[ℂ] ρ → ℂ),
    Fintype.card ρ ≤ σ (s + 30) * (k + 1) ^ Fintype.card (Sym2 ι) ∧
    (∀ m, m.degree = k →
    ∀ r, L (monomial m 1) r ∈ smallPolyValues (σ (s + 130)) {thetaRootOfUnity M}) ∧
    ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous k →
      (L P = 0 ↔ P ∈ vanishingIdeal ℂ (coneOver f .univ)) := by
  classical
  set g := Fintype.card ι
  obtain ⟨hι, hκ, hM, hw, hb⟩ :
      g ≤ σ s ∧ Fintype.card κ ≤ σ s ∧ M ≤ σ s ∧ w ≤ σ s ∧ b ≤ σ s := by omega
  obtain ⟨t, law⟩ := hf.law
  let G := Set.range t
  have := Fintype.ofFinite (rootsOfUnity (2 * M ^ 2) ℂ)
  have card_G : Fintype.card G ≤ σ (s + 25) := by
    grw [set_fintype_card_le_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_eq_nat_card,
      Complex.card_rootsOfUnity]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  choose Q Q_small value using hf.polynomial
  let R : rootsOfUnity (2 * M ^ 2) ℂ × κ → _ := fun (ω, i) ↦ C ((ω : ℂˣ) : ℂ) * Q i
  let A (q : κ → rootsOfUnity (2 * M ^ 2) ℂ × κ) := bind₁ (R <| q ·)
  have modular {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous k) : IsModularForm (w * k)
      (fun τ ↦ eval (f τ) P) fun γ τ ↦ eval (τ.thetaNullJet M) (A (t γ) P) := by
    simpa [A, R, ← value, ← aeval_eq_eval, aeval_bind₁] using! law.eval hP
  let c := 4 * reductionConstant g * M ^ 2 * (36 * reductionConstant g * g * w + 1)
  have hc : c ≤ σ (s + 20) := by (focus have := (c); have := (reductionConstant_le σ (hσ.le_dim_succ_of_le_size hι)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  let B := c * (k + 1)
  obtain ⟨S, mem, card_S⟩ : ∃ S : Finset (FourierExponent ι), (∀ T, T ∈ S ↔ T.1.trace ≤ B) ∧
      S.card ≤ (2 * B + 1) ^ Fintype.card (Sym2 ι) := exists_finset_trace_le B
  obtain ⟨E, E_small, series⟩ := exists_linearMap_hasFourierSeries (M := M)
    (fun (i : ThetaChar ι M × Option ι) s ↦ (i.1 s).val) Prod.snd
  replace series (P) : HasFourierSeries M (fun τ ↦ eval (τ.thetaNullJet M) P) (E P) := by
    simpa only [twistChar_one, MvPolynomial.map_id, Int.cast_natCast]
      using! series (.id ℂ) 1 (by simp) P
  let L : MvPolynomial κ ℂ →ₗ[ℂ] G × S → ℂ :=
    .pi fun (q, T) => .proj T.1 ∘ₗ E ∘ₗ (A q).toLinearMap
  refine ⟨G × S, inferInstance, L, ?card, ?size, fun P hP => ?siegel⟩
  case card =>
    calc Fintype.card (G × S)
      _ ≤ σ (s + 25) * ((2 * c + 1) * (k + 1)) ^ Fintype.card (Sym2 ι) := by
        grw [Fintype.card_prod, Fintype.card_coe, card_G, card_S]
        gcongr
        lia
      _ ≤ σ (s + 30) * (k + 1) ^ Fintype.card (Sym2 ι) := by
        rw [mul_pow, ← mul_assoc]
        gcongr
        (focus have := (card_sym2_le hι); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  case size =>
    rintro m rfl ⟨q, T, hT⟩
    have monomial_small : monomial m 1 ∈ smallPolysOver m.degree {thetaRootOfUnity M} κ := by
      simpa using monomial_mem_smallPolysOver_add (g := 0) (m := m) one_mem_smallPolyValues le_rfl
    have root_small (ω : rootsOfUnity (2 * M ^ 2) ℂ) :
        ((ω : ℂˣ) : ℂ) ∈ smallPolyValues (σ (s + 5)) {thetaRootOfUnity M} :=
      mem_smallPolyValues_of_pow_eq_one (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))) ((mem_rootsOfUnity' ..).1 ω.2)
    have R_small : ∀ p, R p ∈ smallPolysOver (σ (s + 10)) {thetaRootOfUnity M} _ := fun (ω, i) ↦ by
      (focus have := (R); have := (smallPolysOver_mono hb subset_rfl (Q_small i)); have := (root_small ω); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply C_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))
    have translate_small : A q (monomial m 1) ∈ smallPolysOver (σ (s + 115)) _ _ :=
      smallPolysOver_mono (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) subset_rfl (bind₁_mem_smallPolysOver monomial_small
        (σ.one_le (s + 10)) fun i ↦ R_small _)
    have trace_le : T.1.trace ≤ σ (s + 115) := ((mem T).1 hT).trans (mod_cast by (focus have := (B); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)))
    show E (A q (monomial m 1)) T ∈ smallPolyValues (σ (s + 115 + 15)) _
    exact E_small (by (focus have := ((ZMod.card M).trans_le hM); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) _ translate_small T trace_le
  case siegel =>
    obtain ⟨C, -, bound⟩ := exists_norm_eval_thetaNullJet_le (A · P)
    have large : 4 * reductionConstant g * M ^ 2 *
        (36 * reductionConstant g * g * (w * k) + 1) ≤ B := by
      grind
    have siegel : (fun τ ↦ eval (f τ) P) = 0 ↔
        ∀ γ (T : FourierExponent ι), T.1.trace ≤ B → E (A (t γ) P) T = 0 :=
      (modular hP).eq_zero_iff (fun γ ↦ bound (t γ)) (fun _ ↦ series _) large
    have coordinates : L P = 0 ↔
        ∀ γ (T : FourierExponent ι), T.1.trace ≤ B → E (A (t γ) P) T = 0 := by
      simp [L, G, Up0726_funext_iff, mem, ↓Set.forall_subtype_range_iff]
    rw [coordinates, ← siegel, hP.mem_vanishingIdeal_coneOver_iff]
    simp [Up0726_funext_iff]
theorem SiegelSpace.IsModularImmersion.projectsToDegree : (vanishingIdeal ℂ (coneOver f .univ)).ProjectsToDegree
    (Fintype.card (Sym2 ι) + 1) (σ (s + 110)) := by
  have hι : Fintype.card ι ≤ σ s := by omega
  obtain ⟨ρ, _, L, rows, -, vanish⟩ :=
    hf.exists_linearMap_eq_zero_iff_eval_eq_zero hσ data_le le_rfl
  refine Up0706_projectsToDegree_coneOver (δ := σ (s + 30)) L ?large ?rank ?kernel
  case large =>
    show (Fintype.card (Sym2 ι) + 1).factorial * σ (s + 30) ≤ σ (s + 110)
    (focus have := (card_sym2_le hι); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  case rank =>
    grw [Submodule.rank_le, rank_fun']
    exact_mod_cast rows
  case kernel => exact fun P hP zero τ _ => (vanish P hP).1 zero _ ⟨τ, trivial, .rfl⟩
omit hσ data_le in
theorem SiegelSpace.IsModularImmersion.mem_coneOver {p : κ → ℂ} (at_p : IsSemiproperAt f .univ p)
    (zariski : p ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver f .univ))) : p ∈ coneOver f .univ := by
  have mem : f (imDiagonal 1) ∈ coneOver f .univ := ⟨_, trivial, .rfl⟩
  obtain ⟨h, ne, proper⟩ := hf.isBoundary.exists_isSemiproperAt_off_hypersurface _ mem
  exact hf.isImmersed.mem_coneOver_of_isSemiproperAt
    (hf.projectsToDegree Size.absorbs_id Size.𝒮.strictMono.le_apply)
    hf.continuous.continuousOn hf.refines.ne_zero proper (ne <| · _ mem) at_p zariski
theorem SiegelSpace.IsModularImmersion.isConstructibleOfSize :
    IsConstructibleOfSize (σ (s + 140)) {thetaRootOfUnity M} (coneOver f .univ) := by
  intro z p alike mem
  have hκ : Fintype.card κ ≤ σ s := by omega
  have proper : IsSemiproperAt f .univ p := hf.isBoundary.isSemiproperAt p <|
    hf.isBoundary.isOffZeroLocus_of_forall mem fun i ↦ mt (alike.eq_zero_iff (.inr ⟨i, rfl⟩)).2
  have cut_out : (vanishingIdeal ℂ (coneOver f .univ)).IsCutOutBy
      {P | ∃ k ≤ σ (s + 110), P.IsHomogeneous k} :=
    hf.isImmersed.isCutOutBy_forms (hf.projectsToDegree hσ data_le)
  refine hf.mem_coneOver proper (cut_out p fun P zero ⟨k, hk, hP⟩ => ?_)
  obtain ⟨ρ, _, L, -, small, vanish⟩ := hf.exists_linearMap_eq_zero_iff_eval_eq_zero hσ data_le hk
  have cramer : HasSmallLinearRelations (σ (s + 128 + 2))
      (smallPolyValues (σ (s + 138)) {thetaRootOfUnity M})
      {c : ρ → ℂ | ∀ r, c r ∈ smallPolyValues (σ (s + 130)) {thetaRootOfUnity M}} :=
    hasSmallLinearRelations_pi ρ (by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega)))
  have spanned : P ∈ Submodule.span ℂ {Q ∈ smallPolysOver (σ (s + 140)) {thetaRootOfUnity M} κ |
      Q.support ⊆ P.support ∧ L Q = 0} :=
    cramer.mem_span_smallPolysOver (by omega) (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus have := (hP.totalDegree_le); open Size in ((try unfold smallPolysOver at *); grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size])))
      (fun m hm ↦ small m (hP.degree_eq_sum_deg_support hm).symm) ((vanish P hP).2 zero)
  refine LinearMap.eqOn_span (f := (aeval p).toLinearMap) (g := 0) ?_ spanned
  intro Q ⟨Q_small, support, solution⟩
  exact (sameSmallRelations_graph_id_union_pairs_iff.1 alike Q Q_small).1
    ((vanish Q (hP.of_support_subset support)).1 solution z mem)
end
variable (dvd : 4 ∣ M) (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s) (hM : M ≤ σ s)
include hσ hι hM
theorem card_thetaChar_le : Fintype.card (ThetaChar ι M) ≤ σ (s + 10) := by
  simp only [Fintype.card_fun, ZMod.card]
  (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
include dvd in
theorem isSmallConstructible_thetaNullCone :
    IsSmallConstructible (σ (s + 150)) (thetaNullCone ι M) :=
  ((isModularImmersion_thetaNull dvd).isConstructibleOfSize (s := s + 10) hσ
    (by (focus have := ((ZMod.card M).trans_le hM); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)))).mono le_rfl
      (Set.singleton_subset_iff.2 (by (focus have := (Siegel.thetaRootOfUnity_mem_smallPolyRoots hM); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
end
end
end
