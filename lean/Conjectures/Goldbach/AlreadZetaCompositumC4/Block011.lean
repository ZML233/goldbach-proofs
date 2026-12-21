import Conjectures.Goldbach.AlreadZetaCompositumC4.Block010

section FileZeroUnfold
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 锥级数的绝对收敛及展开

平凡特征给出理想计数级数。按单位轨道拆分积分，辨认 Gamma 因子和锥级数。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M58045 · 1 项 -/
namespace Goldbach.Dedekind

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace RayCharacter

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- 平凡理想特征，模为单位理想且没有奇实位。 -/
def trivial : RayCharacter K where
  toFun _ := 1
  modulus := ⊤
  oddPlaces := ∅
  modulus_ne_bot := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end RayCharacter

namespace IdealSeries

end IdealSeries

end Goldbach.Dedekind

/- P.M64010 · 4 项 -/
namespace Goldbach.Dedekind

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace RayCharacter

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4264_coeffEqIdeal (c : RayCharacter K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold RayCharacter.coeff
  exact finsum_mem_eq_finite_toFinset_sum c.toFun
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n)

private lemma aux4265_cardEqIdeal (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n)

/-- 平凡特征的系数就是范数给定的理想数。 -/
theorem trivial_coeff (n : ℕ) :
    (trivial K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [aux4264_coeffEqIdeal, aux4265_cardEqIdeal]
  simp [RayCharacter.trivial]

/-- 平凡特征的级数等于 Mathlib 的 Dedekind ζ。 -/
theorem trivial_series (s : ℂ) : (trivial K).dirichletSeries s = dedekindZeta K s := by
  simp only [RayCharacter.dirichletSeries, dedekindZeta]
  congr 1
  funext n
  exact trivial_coeff n

end RayCharacter

end Goldbach.Dedekind

/- P.M24093 · 1 项 -/
namespace Goldbach.Dedekind

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace IdealSeries

variable {K : Type*} [Field K] [NumberField K]

/-- 实部大于一时理想数级数绝对收敛。 -/
theorem summable_idealCounts {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hS⟩ : ∃ l, Filter.Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      Filter.atTop (nhds l) := by
    refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_⟩
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦
      ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    have h2 := (hS.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop)
    refine h2.congr' ?_ (Filter.Eventually.of_forall fun n ↦ by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun n ↦ Nat.cast_nonneg _)
    zero_le_one (s := s) hs
  simpa using h

end IdealSeries

namespace RayCharacter

variable {K : Type*} [Field K] [NumberField K]

end RayCharacter

end Goldbach.Dedekind

/- P.M86112 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4719_torsionEqA (b a : K)
    (hb : mixedEmbedding K b ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K)
    (h : FractionalIdeal.spanSingleton (𝓞 K)⁰ b = FractionalIdeal.spanSingleton (𝓞 K)⁰ a) :
    ∃ z : (𝓞 K)ˣ, z ∈ torsion K ∧ ((z : 𝓞 K) : K) * b = a := by
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h
  have hz' : ((z : 𝓞 K) : K) * b = a := by
    rw [← hz, Units.smul_def, Algebra.smul_def]
  refine ⟨z, ?_, hz'⟩
  rw [← NumberField.mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion hb,
    NumberField.mixedEmbedding.unitSMul_smul, ← map_mul, hz']
  exact ha

private theorem aux4720_summableGtIdeal (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  have h := Goldbach.Dedekind.IdealSeries.summable_idealCounts (K := K) (s := (σ : ℂ)) (by simpa using hσ)
  have hr : Summable (fun n : ℕ ↦
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine h.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · simp only [hn, ↓reduceIte]
      rw [Complex.ofReal_re, Complex.norm_natCast, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
  rw [← (Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
    ⟨fun n ↦ ?_, ?_⟩
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · refine hr.congr fun n ↦ ?_
    have hc : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        (Ideal.absNorm ((Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)) ⟨n, y⟩) :
          ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := fun y ↦ by
      simp [Equiv.sigmaFiberEquiv, y.2]
    rw [tsum_congr hc, tsum_const, nsmul_eq_mul]

set_option maxHeartbeats 600000 in
/-- 基本锥上范数的实负幂可和。 -/
theorem summable_coneNorm (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-σ)) := by
  classical
  have hle : ∀ a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * S⁻¹ ≤ 1 := fun a ↦ by
    rw [← mul_inv_cancel₀ hS]
    have h0 := FractionalIdeal.spanSingleton_le_iff_mem.mpr a.2.1
    gcongr
  choose φ hφ using fun a ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle a)
  have hS0 : FractionalIdeal.absNorm S ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.absNorm_eq_zero_iff]
  have hnorm : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, |Algebra.norm ℚ a.1| =
      (Ideal.absNorm (φ a) : ℚ) * FractionalIdeal.absNorm S := fun a ↦ by
    have := congrArg FractionalIdeal.absNorm (hφ a)
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_inv₀,
      FractionalIdeal.absNorm_span_singleton] at this
    rw [this, inv_mul_cancel_right₀ hS0]
  have auxStep1 : (0 : ℝ) ≤ (FractionalIdeal.absNorm S : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg S)
  suffices hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (Ideal.absNorm (φ a) : ℝ) ^ (-σ)) by
    refine (hsum.mul_right (((FractionalIdeal.absNorm S : ℚ) : ℝ) ^ (-σ))).congr fun a ↦ ?_
    have h2 : (|Algebra.norm ℚ (a : K)| : ℝ) =
        (Ideal.absNorm (φ a) : ℝ) * ((FractionalIdeal.absNorm S : ℚ) : ℝ) := by
      have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hnorm a)
      push_cast at this
      exact this
    rw [h2, Real.mul_rpow (Nat.cast_nonneg _) auxStep1]
  rcases isEmpty_or_nonempty {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} with hC | hC
  · exact Summable.of_finite
  have hr : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, φ (Function.invFun φ (φ a)) = φ a := fun a ↦ Function.invFun_eq ⟨a, rfl⟩
  have auxStep2 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∃ z : (𝓞 K)ˣ, z ∈ torsion K ∧
      ((z : 𝓞 K) : K) * (Function.invFun φ (φ a)).1 = a.1 := fun a ↦ by
    refine aux4719_torsionEqA _ _ (Function.invFun φ (φ a)).2.2 a.2.2 ?_
    have h1 := hφ (Function.invFun φ (φ a))
    rw [hr a, hφ a] at h1
    have h3 := congrArg (· * S) h1
    simpa [mul_assoc, inv_mul_cancel₀ hS] using h3.symm
  choose z hz using auxStep2
  let ψ : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} →
      Ideal (𝓞 K) × torsion K := fun a ↦ (φ a, ⟨z a, (hz a).1⟩)
  have hinj : Function.Injective ψ := by
    intro a b hab
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    apply Subtype.ext
    rw [← (hz a).2, ← (hz b).2, h2, h1]
  have hsum : Summable (fun p : Ideal (𝓞 K) × torsion K ↦ (Ideal.absNorm p.1 : ℝ) ^ (-σ)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_const, nsmul_eq_mul]
    exact (aux4720_summableGtIdeal σ hσ).mul_left _
  exact (hsum.comp_injective hinj).congr fun a ↦ rfl

end Completion

end Goldbach.Dedekind

/- P.M30315 · 7 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4663_countableInProof_23 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma aux4664_sumIdentity_559 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma aux4665_sumIdentity_440 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (aux4664_sumIdentity_559 T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma aux4666_volumeLtTop : volume (unitDomain K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma aux4667_evalIdentityTermGt (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (oddScale A y * thetaTerm A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [oddScale, thetaTerm]
  · obtain ⟨v, auxStep1⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [thetaTerm, hA, ite_false]
    rw [Finset.prod_eq_zero auxStep1 (by simp)]
    simp

private lemma aux4668_continuousLogSpace_4 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (oddScale A y * thetaTerm A a (fun v ↦ t * placeScale y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ logScale y v := continuous_logScale
  unfold oddScale thetaTerm placeScale
  fun_prop

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- 去掉常数项后将积分与非零格点之和交换。 -/
theorem average_removeOrigin (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in unitDomain K,
      ‖w b * (oddScale A y * thetaTerm A (b : K) (fun v ↦ t * placeScale y v))‖ₑ ≠ ⊤) :
    thetaAverage (S : Set K) w A t - thetaConstant K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in unitDomain K,
        w b * (oddScale A y * thetaTerm A (b : K) (fun v ↦ t * placeScale y v)) := by
  have := aux4663_countableInProof_23 (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (oddScale A y * thetaTerm A a (fun v ↦ t * placeScale y v)) with hF
  set μ := volume.restrict (unitDomain K) with hμ
  have auxStep2 : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : thetaAverage (S : Set K) w A t = ∫ y in unitDomain K, ∑' a : (S : Set K), F a y := by
    unfold thetaAverage
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [weightedTheta_terms, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp only [hF, oddScale]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ aux4667_evalIdentityTermGt w A y _
  have auxStep3 : ∫⁻ y in unitDomain K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top eNorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (aux4666_volumeLtTop (K := K)).ne)
  have auxStep4 : ∑' a : (S : Set K), ∫⁻ y in unitDomain K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [aux4665_sumIdentity_440 (S : Set K) auxStep2 (fun a ↦ ∫⁻ y in unitDomain K, ‖F a y‖ₑ)
      CompleteLattice.summable]
    exact ENNReal.add_ne_top.mpr ⟨auxStep3, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (aux4668_continuousLogSpace_4 w A t a).aestronglyMeasurable) auxStep4]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in unitDomain K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal auxStep4) (fun a ↦ ?_)
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top auxStep4 (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in unitDomain K, ‖F a y‖ₑ) a))
      (eNorm_integral_le_lintegral_eNorm _)
  have hI0 : ∫ y in unitDomain K, F 0 y = thetaConstant K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, thetaConstant]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [aux4665_sumIdentity_440 (S : Set K) auxStep2 (fun a ↦ ∫ y in unitDomain K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end Completion

end Goldbach.Dedekind

/- P.M82348 · 11 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4597_mulEqOne_76 (x : ℝ) : realSign x * realSign x = 1 := by
  unfold realSign; split_ifs <;> norm_num

private theorem aux4598_mulEqOne_125 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    signWeight A x * signWeight A x = 1 := by
  unfold signWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ aux4597_mulEqOne_76 _

private theorem aux4599_mulIdentity_1109 (x : ℝ) : realSign x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold realSign
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem aux4600_finrankCardIdentity_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    mellinParameter K A (s.re : ℂ) = (((mellinParameter K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [mellinParameter]

private theorem aux4601_finrankCardIdentity (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A y * thetaTerm A a (fun v ↦ t * placeScale y v))‖ : ℝ) : ℂ) =
      signWeight A a * ((t : ℂ) ^ (mellinParameter K A (s.re : ℂ) - 1) *
        (oddScale A y * thetaTerm A a (fun v ↦ t * placeScale y v))) := by
  have h1 : mellinParameter K A (s.re : ℂ) - 1 = (((mellinParameter K A s).re - 1 : ℝ) : ℂ) := by
    rw [aux4600_finrankCardIdentity_2]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [oddScale, thetaTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : signWeight A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold signWeight; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ aux4599_mulIdentity_1109 _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section

open scoped Classical

private theorem aux4602_logSpaceEqFinrank (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (integral_mellinKernel A s hs a ha).1
  have auxStep1 := (integral_mellinKernel A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v))‖ : ℝ) : ℂ) =
      signWeight A a * ((p.1 : ℂ) ^ (mellinParameter K A (s.re : ℂ) - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact aux4601_finrankCardIdentity A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, auxStep1]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * aux4598_mulEqOne_125 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, eNorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem aux4603_continuousLogSpace_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      oddScale A p.2 * thetaTerm A b (fun v ↦ p.1 * placeScale p.2 v)) := by
  have hl := continuous_logScale (K := K)
  unfold oddScale thetaTerm placeScale
  fun_prop

private theorem aux4604_measurableKernel (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (oddScale A p.2 * thetaTerm A b (fun v ↦ p.1 * placeScale p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (aux4603_continuousLogSpace_2 A b).measurable

private instance aux4605_instCountableInProof_2 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem aux4606_xNeZero_8 (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

set_option maxHeartbeats 1000000 in
/-- 平均 theta 的 Mellin 变换给出带 Gamma 因子的锥级数。 -/
theorem mellin_thetaAverage (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ thetaAverage (S : Set K) w A t - thetaConstant K w A) (mellinParameter K A s) ∧
    mellin (fun t ↦ thetaAverage (S : Set K) w A t - thetaConstant K w A) (mellinParameter K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A s *
        coneSeries (S : Set K) (fun a ↦ w a * signWeight A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (mellinParameter K A s - 1) *
    (oddScale A p.2 * thetaTerm A b (fun v ↦ p.1 * placeScale p.2 v))) with auxStep2
  have auxStep3 : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (aux4604_measurableKernel A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [auxStep2]
    rw [thetaTerm_translate, ← hunit ε a ha]
    ring
  have auxStep4 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [auxStep2, eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    simp only [← eNorm_mul]
    rw [aux4602_logSpaceEqFinrank A s hs0 a (aux4606_xNeZero_8 _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [auxStep4]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (summable_coneNorm S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top eNorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := integral_cone (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (auxStep3 b).aestronglyMeasurable) hinv hfin
  have hU' := lintegral_cone (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (auxStep3 b).eNorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ unitDomain K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have auxStep5 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have auxStep6 := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (auxStep3 b).aestronglyMeasurable) auxStep5
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K))) := fun b ↦
    ⟨(auxStep3 b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K)))) b)
      (lt_top_iff_ne_top.mpr auxStep5)⟩
  have auxStep7 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (unitDomain K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (unitDomain K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (auxStep3 b).aestronglyMeasurable.integral_prod_right'
  have auxStep8 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitDomain K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitDomain K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (auxStep3 b).eNorm.aemeasurable
  have auxStep9 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (unitDomain K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top auxStep5 (ENNReal.tsum_le_tsum fun b ↦ by
      rw [auxStep8]; exact lintegral_mono fun t ↦ eNorm_integral_le_lintegral_eNorm _)
  have auxStep10 := integral_tsum hgm auxStep9
  have auxStep11 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitDomain K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (auxStep3 b).eNorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitDomain K)))
      fun b ↦ ((auxStep3 b).eNorm.lintegral_prod_right').aemeasurable]
    simp only [← auxStep8]
    exact auxStep5
  have auxStep12 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (mellinParameter K A s - 1) • (thetaAverage (S : Set K) w A t - thetaConstant K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitDomain K)) := by
    filter_upwards [auxStep11, ae_restrict_mem measurableSet_Ioi] with t auxStep13 auxStep14
    have ht : (0 : ℝ) < t := auxStep14
    have hc : (t : ℂ) ^ (mellinParameter K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have auxStep15 : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (mellinParameter K A s - 1) *
        (w b * (oddScale A y * thetaTerm A b (fun v ↦ t * placeScale y v))) := fun b y ↦ by
      simp only [auxStep2]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitDomain K)) =
        ‖(t : ℂ) ^ (mellinParameter K A s - 1)‖ₑ * ∫⁻ y in unitDomain K,
          ‖w b * (oddScale A y * thetaTerm A (b : K) (fun v ↦ t * placeScale y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [auxStep15, eNorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in unitDomain K,
        ‖w b * (oddScale A y * thetaTerm A (b : K) (fun v ↦ t * placeScale y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (eNorm_ne_zero.mpr hc)] at auxStep13
      exact lt_irrefl _ auxStep13
    rw [average_removeOrigin S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [auxStep15]
    exact (integral_const_mul _ _).symm
  have auxStep16 : mellin (fun t ↦ thetaAverage (S : Set K) w A t - thetaConstant K w A) (mellinParameter K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitDomain K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae auxStep12
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (mellinParameter K A s - 1) •
        (thetaAverage (S : Set K) w A t - thetaConstant K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((continuous_thetaAverage S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (mellinParameter K A s - 1) • (thetaAverage (S : Set K) w A t - thetaConstant K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitDomain K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (auxStep12.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (unitDomain K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (unitDomain K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr auxStep9
  · rw [auxStep16, auxStep10]
    simp only [← auxStep7]
    rw [← auxStep6, hU]
    have auxStep17 : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A s *
            ((w a * signWeight A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [auxStep2]
      rw [integral_const_mul, (integral_mellinKernel A s hs0 a (aux4606_xNeZero_8 _ a.2.2)).2]
      ring
    rw [tsum_congr auxStep17, tsum_mul_left]
    rfl

end Completion

end Goldbach.Dedekind
end FileZeroUnfold

section FileZeroReflection
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 去极点与对偶延拓

对弱函数方程作 Mellin 延拓，同时消去两端极点，得到一对互相反射的整函数。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M02598 · 4 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4631_expBound_241 (c : ℝ) (hc : 0 < c) (b : ℝ) (hb : 0 ≤ b) (u : ℝ)
    (hu : 1 ≤ u) :
    u ^ b * Real.exp (-c * u) ≤
      Real.exp ((|Real.log (2 / c)| + 2) * (b + 1) ^ (3 / 2 : ℝ)) * Real.exp (-(c / 2) * u) := by
  have hu0 : 0 < u := by linarith
  have hb1 : 0 < b + 1 := by linarith
  obtain ⟨M, auxStep1⟩ : ∃ M : ℝ, M = 2 * (b + 1) / c := ⟨_, rfl⟩
  have hM : 0 < M := by rw [auxStep1]; positivity
  have h1 : Real.log u ≤ u / M + Real.log M := by
    have := Real.log_le_sub_one_of_pos (div_pos hu0 hM)
    rw [Real.log_div hu0.ne' hM.ne'] at this
    linarith
  have h2 : b * (u / M) ≤ c / 2 * u := by
    have e : u / M = c * u / (2 * (b + 1)) := by
      rw [auxStep1]; field_simp
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hc hu0]
  have hs0 : 0 ≤ (b + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hb1.le _
  have h3 : Real.log M ≤ |Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ) := by
    have e : Real.log M = Real.log (2 / c) + Real.log (b + 1) := by
      rw [auxStep1, mul_div_right_comm, Real.log_mul (by positivity) hb1.ne']
    have h := Real.log_le_rpow_div hb1.le (by norm_num : (0:ℝ) < 1 / 2)
    rw [div_div_eq_mul_div, div_one] at h
    rw [e]
    linarith [le_abs_self (Real.log (2 / c))]
  have h32 : (b + 1) ^ (3 / 2 : ℝ) = (b + 1) * (b + 1) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb1, Real.rpow_one]
  have auxStep2 : b + 1 ≤ (b + 1) ^ (3 / 2 : ℝ) := by
    calc b + 1 = (b + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (b + 1) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL : 0 ≤ |Real.log (2 / c)| := abs_nonneg _
  have h4 : b * Real.log u ≤ c / 2 * u + (|Real.log (2 / c)| + 2) * (b + 1) ^ (3 / 2 : ℝ) := by
    have auxStep3 : b * Real.log u ≤ b * (u / M) + b * Real.log M := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hb
    have auxStep4 : b * Real.log M ≤ (b + 1) * (|Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ)) := by
      calc b * Real.log M ≤ b * (|Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hb
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have auxStep5 : (b + 1) * |Real.log (2 / c)| ≤ (b + 1) ^ (3 / 2 : ℝ) * |Real.log (2 / c)| :=
      mul_le_mul_of_nonneg_right auxStep2 hL
    nlinarith
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

private lemma aux4632_ioiLeExp_2 (c : ℝ) (hc : 0 < c) (C a : ℝ) (Φ : ℝ → ℝ)
    (hΦ : ∀ t : ℝ, 1 < t → 0 ≤ Φ t ∧ Φ t ≤ C * (t ^ a * Real.exp (-c * t))) (hC : 0 ≤ C) :
    ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator Φ t ≤
      C * Real.exp ((|Real.log (2 / c)| + 2) * (max a 0 + 1) ^ (3 / 2 : ℝ)) *
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c / 2) * t) := by
  have hI : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, hI,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_of_nonneg ?_
    ((exp_neg_integrableOn_Ioi 1 (half_pos hc)).const_mul _) ?_
  · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => by simpa using (hΦ t ht).1)
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht' : (1 : ℝ) < t := ht
    have key := aux4631_expBound_241 c hc (max a 0) (le_max_right _ _) t ht'.le
    have h2 : t ^ a ≤ t ^ max a 0 := Real.rpow_le_rpow_of_exponent_le ht'.le (le_max_left _ _)
    calc Φ t ≤ C * (t ^ a * Real.exp (-c * t)) := (hΦ t ht').2
      _ ≤ C * (t ^ max a 0 * Real.exp (-c * t)) := by gcongr
      _ ≤ C * (Real.exp ((|Real.log (2 / c)| + 2) * (max a 0 + 1) ^ (3 / 2 : ℝ)) *
            Real.exp (-(c / 2) * t)) := by gcongr
      _ = _ := by ring

private lemma aux4633_powBoundInProof_1634 (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (x + m) ^ (3 / 2 : ℝ) ≤ 4 * (x ^ (3 / 2 : ℝ) + m ^ (3 / 2 : ℝ)) := by
  have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have hxp := Real.rpow_nonneg hx (3 / 2 : ℝ)
  have hmp := Real.rpow_nonneg hm (3 / 2 : ℝ)
  rcases le_total x m with h | h
  · calc (x + m) ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hm
      _ ≤ 4 * m ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 hmp
      _ ≤ _ := by linarith
  · calc (x + m) ^ (3 / 2 : ℝ) ≤ (2 * x) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx
      _ ≤ 4 * x ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 hxp
      _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- 由尾部指数衰减估计弱函数方程整部的增长。 -/
theorem Mellin.entirePart_growth (P : WeakFEPair ℂ)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ C : ℝ, ∀ z : ℂ, ‖P.Λ₀ z‖ ≤ C * Real.exp (C * ‖z‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := hg
  have hC₁ : 0 ≤ C₁ := by
    have h := h₁ 1 le_rfl
    have h0 := norm_nonneg (P.f 1 - P.f₀)
    have he := Real.exp_pos (-c₁ * 1)
    nlinarith
  have hC₂ : 0 ≤ C₂ := by
    have h := h₂ 1 le_rfl
    have h0 := norm_nonneg (P.g 1 - P.g₀)
    have he := Real.exp_pos (-c₂ * 1)
    nlinarith
  have auxStep6 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
  have auxStep7 : P.g_modif 1 = 0 := by simp [WeakFEPair.g_modif]
  have hF : ∀ t : ℝ, 1 ≤ t → ‖P.f_modif t‖ ≤ C₁ * Real.exp (-c₁ * t) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have e : P.f_modif t = P.f t - P.f₀ := by
        simp [WeakFEPair.f_modif, Set.mem_Ioi.mpr ht, Set.notMem_Ioo_of_ge ht.le]
      rw [e]; exact h₁ t ht.le
    · subst ht; rw [auxStep6, norm_zero]; exact mul_nonneg hC₁ (Real.exp_pos _).le
  have hG : ∀ t : ℝ, 1 ≤ t → ‖P.g_modif t‖ ≤ C₂ * Real.exp (-c₂ * t) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have e : P.g_modif t = P.g t - P.g₀ := by
        simp [WeakFEPair.g_modif, Set.mem_Ioi.mpr ht, Set.notMem_Ioo_of_ge ht.le]
      rw [e]; exact h₂ t ht.le
    · subst ht; rw [auxStep7, norm_zero]; exact mul_nonneg hC₂ (Real.exp_pos _).le
  obtain ⟨I₁, auxStep8⟩ : ∃ I : ℝ, I = ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c₁ / 2) * t) := ⟨_, rfl⟩
  obtain ⟨I₂, auxStep9⟩ : ∃ I : ℝ, I = ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c₂ / 2) * t) := ⟨_, rfl⟩
  have hI₁ : 0 ≤ I₁ := by
    rw [auxStep8]; exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun t _ => (Real.exp_pos _).le)
  have hI₂ : 0 ≤ I₂ := by
    rw [auxStep9]; exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun t _ => (Real.exp_pos _).le)
  obtain ⟨D₁, auxStep10⟩ : ∃ D : ℝ, D = |Real.log (2 / c₁)| + 2 := ⟨_, rfl⟩
  obtain ⟨D₂, auxStep11⟩ : ∃ D : ℝ, D = |Real.log (2 / c₂)| + 2 := ⟨_, rfl⟩
  have auxStep12 : 0 ≤ D₁ := by rw [auxStep10]; positivity
  have auxStep13 : 0 ≤ D₂ := by rw [auxStep11]; positivity
  have hA₂ : 0 ≤ ‖P.ε‖ * C₂ := mul_nonneg (norm_nonneg _) hC₂
  obtain ⟨A, auxStep14⟩ : ∃ A : ℝ, A = C₁ * I₁ + ‖P.ε‖ * C₂ * I₂ := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [auxStep14]; positivity
  obtain ⟨m, auxStep15⟩ : ∃ m : ℝ, m = P.k + 1 := ⟨_, rfl⟩
  have hm : 0 ≤ m := by rw [auxStep15]; linarith [P.hk]
  refine ⟨max (A * Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ))) (4 * (D₁ + D₂)), fun z => ?_⟩
  obtain ⟨φ, auxStep16⟩ : ∃ φ : ℝ → ℝ, φ = fun t : ℝ => ‖(t : ℂ) ^ (z - 1) • P.f_modif t‖ := ⟨_, rfl⟩
  have hφ : ∀ t : ℝ, 0 < t → φ t = t ^ (z.re - 1) * ‖P.f_modif t‖ := by
    intro t ht
    rw [auxStep16]; dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have hnorm : ‖P.Λ₀ z‖ ≤ ∫ t in Set.Ioi (0 : ℝ), φ t := by
    rw [auxStep16]
    exact MeasureTheory.norm_integral_le_integral_norm _
  obtain ⟨Φ, auxStep17⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      (Set.Ioc (0 : ℝ) 1).indicator φ (x ^ (-1 : ℝ)) := ⟨_, rfl⟩
  have hsub : ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator φ t =
      ∫ x in Set.Ioi (0 : ℝ), Φ x := by
    rw [auxStep17]; exact (integral_comp_rpow_Ioi _ (by norm_num)).symm
  have auxStep18 : ∀ x : ℝ, 1 < x → Φ x = ‖P.ε‖ * x ^ (P.k - z.re - 1) * ‖P.g_modif x‖ := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hmem : x⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx.le⟩
    have hFE := P.hf_modif_FE x hx0
    rw [one_div] at hFE
    rw [auxStep17]; dsimp only
    rw [smul_eq_mul, Real.rpow_neg_one, Set.indicator_of_mem hmem, hφ _ (inv_pos.2 hx0), hFE,
      norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_neg, abs_one, one_mul]
    have e : x ^ ((-1 : ℝ) - 1) * x⁻¹ ^ (z.re - 1) * x ^ P.k = x ^ (P.k - z.re - 1) := by
      simp only [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos (inv_pos.2 hx0), Real.log_inv,
        ← Real.exp_add]
      congr 1; ring
    rw [← e]; ring
  have auxStep19 : ∫ x in Set.Ioi (0 : ℝ), Φ x =
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator Φ x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    by_cases h : 1 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (1 : ℝ) from h)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (1 : ℝ) from h), auxStep17]
      dsimp only
      rw [Real.rpow_neg_one]
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · have : 1 < x⁻¹ := (one_lt_inv₀ hx0).2 h'
        have hout : x⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := fun hm => (not_le.2 this) hm.2
        rw [Set.indicator_of_notMem hout, smul_zero]
      · subst h'
        rw [inv_one, Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩),
          hφ 1 one_pos, auxStep6, norm_zero, mul_zero, smul_zero]
  have hA1 := aux4632_ioiLeExp_2 c₁ hc₁ C₁ (z.re - 1) φ (fun t ht =>
    ⟨by rw [auxStep16]; exact norm_nonneg _, by
      rw [hφ t (by linarith)]
      calc t ^ (z.re - 1) * ‖P.f_modif t‖ ≤ t ^ (z.re - 1) * (C₁ * Real.exp (-c₁ * t)) :=
            mul_le_mul_of_nonneg_left (hF t ht.le) (Real.rpow_nonneg (by linarith) _)
        _ = C₁ * (t ^ (z.re - 1) * Real.exp (-c₁ * t)) := by ring⟩) hC₁
  have hB1 := aux4632_ioiLeExp_2 c₂ hc₂ (‖P.ε‖ * C₂) (P.k - z.re - 1) Φ (fun x hx => by
      have hx0 : 0 < x := by linarith
      rw [auxStep18 x hx]
      refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _)) (norm_nonneg _), ?_⟩
      calc ‖P.ε‖ * x ^ (P.k - z.re - 1) * ‖P.g_modif x‖ ≤
            ‖P.ε‖ * x ^ (P.k - z.re - 1) * (C₂ * Real.exp (-c₂ * x)) :=
            mul_le_mul_of_nonneg_left (hG x hx.le)
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _))
        _ = ‖P.ε‖ * C₂ * (x ^ (P.k - z.re - 1) * Real.exp (-c₂ * x)) := by ring) hA₂
  rw [← auxStep8, ← auxStep10] at hA1
  rw [← auxStep9, ← auxStep11] at hB1
  have auxStep20 : ∫ t in Set.Ioi (0 : ℝ), φ t ≤
      C₁ * Real.exp (D₁ * (max (z.re - 1) 0 + 1) ^ (3 / 2 : ℝ)) * I₁ +
      ‖P.ε‖ * C₂ * Real.exp (D₂ * (max (P.k - z.re - 1) 0 + 1) ^ (3 / 2 : ℝ)) * I₂ := by
    by_cases hint : MeasureTheory.IntegrableOn φ (Set.Ioi 0)
    · have hsplit : ∫ t in Set.Ioi (0 : ℝ), φ t =
          (∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator φ t) +
            ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator φ t := by
        refine Eq.trans ?_ (MeasureTheory.integral_add (hint.indicator measurableSet_Ioc)
          (hint.indicator measurableSet_Ioi))
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have auxStep21 : (0 : ℝ) < t := ht
        rcases le_or_gt t 1 with h | h
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨auxStep21, h⟩),
            Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) from not_lt.2 h), add_zero]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) 1 from
              fun hm => absurd hm.2 (not_le.2 h)),
            Set.indicator_of_mem (show t ∈ Set.Ioi (1 : ℝ) from h), zero_add]
      have h1 := (hsub.trans auxStep19).trans_le hB1
      calc _ = _ := hsplit
        _ ≤ _ := add_le_add h1 hA1
        _ = _ := add_comm _ _
    · rw [MeasureTheory.integral_undef hint]
      exact add_nonneg (mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) hI₁)
        (mul_nonneg (mul_nonneg hA₂ (Real.exp_pos _).le) hI₂)
  have hy₁ : max (z.re - 1) 0 + 1 ≤ ‖z‖ + m := by
    have := max_le (show z.re - 1 ≤ ‖z‖ + P.k by
        linarith [le_abs_self z.re, Complex.abs_re_le_norm z, P.hk])
      (show (0 : ℝ) ≤ ‖z‖ + P.k by linarith [norm_nonneg z, P.hk])
    rw [auxStep15]; linarith
  have hy₂ : max (P.k - z.re - 1) 0 + 1 ≤ ‖z‖ + m := by
    have := max_le (show P.k - z.re - 1 ≤ ‖z‖ + P.k by
        linarith [neg_abs_le z.re, Complex.abs_re_le_norm z, P.hk])
      (show (0 : ℝ) ≤ ‖z‖ + P.k by linarith [norm_nonneg z, P.hk])
    rw [auxStep15]; linarith
  obtain ⟨X, auxStep22⟩ : ∃ X : ℝ, X = ‖z‖ ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have auxStep23 := aux4633_powBoundInProof_1634 ‖z‖ m (norm_nonneg _) hm
  rw [← auxStep22] at auxStep23
  have hmp : 0 ≤ m ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm _
  have he : ∀ (auxStep24 y : ℝ), 0 ≤ auxStep24 → auxStep24 ≤ D₁ + D₂ → 0 ≤ y → y ≤ ‖z‖ + m →
      Real.exp (auxStep24 * y ^ (3 / 2 : ℝ)) ≤
        Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X) := by
    intro auxStep24 y auxStep25 auxStep26 hy0 hy
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : y ^ (3 / 2 : ℝ) ≤ (‖z‖ + m) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hy0 hy (by norm_num)
    have h2 : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    nlinarith [mul_le_mul_of_nonneg_right auxStep26 h2,
      mul_le_mul_of_nonneg_left (h1.trans auxStep23) (add_nonneg auxStep12 auxStep13)]
  have e1 := he D₁ _ auxStep12 (by linarith) (by have := le_max_right (z.re - 1) 0; linarith) hy₁
  have e2 := he D₂ _ auxStep13 (by linarith)
    (by have := le_max_right (P.k - z.re - 1) 0; linarith) hy₂
  calc ‖P.Λ₀ z‖ ≤ _ := hnorm.trans auxStep20
    _ ≤ C₁ * (Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X)) * I₁ +
        ‖P.ε‖ * C₂ * (Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) *
          Real.exp (4 * (D₁ + D₂) * X)) * I₂ := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC₁) hI₁)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hA₂) hI₂)
    _ = A * Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X) := by
      rw [auxStep14]; ring
    _ ≤ _ := by
      rw [auxStep22]
      exact mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg z) _)))
        (Real.exp_pos _).le
        (le_trans (by linarith : (0 : ℝ) ≤ 4 * (D₁ + D₂)) (le_max_right _ _))

end Completion

end Goldbach.Dedekind

/- P.M58652 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4436_addEqMellin (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ) (hk : P.k = n / 2 + a)
    (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0) (s : ℂ) (hs : 1 < s.re) :
    s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀ =
      s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hs; norm_num at hs
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_ne a 0 with rfl | ha
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have auxStep1 : P.k < ((n : ℂ) * s / 2 + ((0 : ℕ) : ℂ) / 2).re := by
      rw [hk]; simp; nlinarith
    rw [(P.hasMellin auxStep1).2]
    have auxStep2 : (P.k : ℂ) = n / 2 := by rw [hk]; push_cast; ring
    simp only [WeakFEPair.Λ, auxStep2, smul_eq_mul, Nat.cast_zero, zero_div, add_zero]
    rw [show (n : ℂ) / 2 - n * s / 2 = n * (1 - s) / 2 by ring]
    field_simp
    ring
  · obtain ⟨auxStep3, hg0⟩ := h0 ha
    have hP : IsStrongFEPair P := ⟨auxStep3, hg0⟩
    simp only [auxStep3, hg0, sub_zero, mul_zero, add_zero]
    rw [← hP.Λ_eq]
    simp [WeakFEPair.Λ, auxStep3, hg0]

set_option maxHeartbeats 600000 in
private lemma aux4437_normLeExp_46 (P : WeakFEPair ℂ) (n a : ℕ) (hn : 0 < n) (C0 : ℝ)
    (auxStep4 : ∀ z : ℂ, ‖P.Λ₀ z‖ ≤ C0 * Real.exp (C0 * ‖z‖ ^ (3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ s : ℂ, ‖s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  obtain ⟨C1, auxStep5, auxStep6⟩ : ∃ C1 : ℝ, 1 ≤ C1 ∧ C0 ≤ C1 :=
    ⟨max C0 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨A, hA1, auxStep7⟩ : ∃ A : ℝ, 1 ≤ A ∧ A = n + a := ⟨n + a, by linarith, rfl⟩
  obtain ⟨D, hD, auxStep8⟩ : ∃ D : ℝ, 0 ≤ D ∧ D = A ^ (3 / 2 : ℝ) :=
    ⟨_, Real.rpow_nonneg (by linarith) _, rfl⟩
  obtain ⟨M, hM1, auxStep9⟩ : ∃ M : ℝ, 1 ≤ M ∧ M = 1 + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖ :=
    ⟨_, by
      have := norm_nonneg P.f₀
      have := mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀)
      linarith, rfl⟩
  obtain ⟨K, hK, auxStep10⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = 2 * Real.exp 2 * (C1 + 2 * M) * Real.exp (C1 * D) :=
    ⟨_, mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le, rfl⟩
  refine ⟨max K (C1 * D + 1), fun s ↦ ?_⟩
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  obtain ⟨y, auxStep11⟩ : ∃ y : ℝ, y = ‖s‖ ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← auxStep11]
  have hy : 0 ≤ y := by rw [auxStep11]; exact Real.rpow_nonneg hx _
  have hmax : max 1 ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + y := by
    rcases le_total ‖s‖ 1 with h | h
    · rw [max_eq_left h, Real.one_rpow]; linarith
    · rw [max_eq_right h, auxStep11]; linarith
  have hxy : ‖s‖ ≤ 1 + y := by
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · have h' : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_one, ← auxStep11] at h'; linarith
  have hz : ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ≤ A * max 1 ‖s‖ := by
    have h1 : ‖s‖ ≤ max 1 ‖s‖ := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max 1 ‖s‖ := le_max_left _ _
    calc ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ≤ ‖(n : ℂ) * s / 2‖ + ‖(a : ℂ) / 2‖ := norm_add_le _ _
      _ = n * ‖s‖ / 2 + a / 2 := by simp
      _ ≤ A * max 1 ‖s‖ := by rw [auxStep7]; nlinarith
  have auxStep12 : ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ) ≤ D * (1 + y) := by
    calc _ ≤ (A * max 1 ‖s‖) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num)
      _ = D * max 1 ‖s‖ ^ (3 / 2 : ℝ) := by
        rw [auxStep8]; exact Real.mul_rpow (by linarith) (zero_le_one.trans (le_max_left _ _))
      _ ≤ D * (1 + y) := mul_le_mul_of_nonneg_left hmax hD
  obtain ⟨e, auxStep13⟩ : ∃ e : ℝ, e = Real.exp (C1 * (D * (1 + y))) := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by
    rw [auxStep13]; exact Real.one_le_exp (mul_nonneg (by linarith) (mul_nonneg hD (by linarith)))
  have hΛ : ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖ ≤ C1 * e := by
    have hr := Real.rpow_nonneg (norm_nonneg ((n : ℂ) * s / 2 + (a : ℂ) / 2)) (3 / 2 : ℝ)
    rw [auxStep13]
    calc _ ≤ C0 * Real.exp (C0 * ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ)) := auxStep4 _
      _ ≤ C1 * Real.exp (C1 * (D * (1 + y))) := by
        refine mul_le_mul auxStep6 ?_ (Real.exp_pos _).le (by linarith)
        apply Real.exp_le_exp.2
        calc C0 * _ ≤ C1 * ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right auxStep6 hr
          _ ≤ _ := mul_le_mul_of_nonneg_left auxStep12 (by linarith)
  have h2n : ‖(2 : ℂ) / n‖ ≤ 2 := by
    rw [norm_div, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by linarith)]
    nlinarith
  have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
  have hnorm : ‖s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀‖ ≤ ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖
        + 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      simp only [norm_mul] <;> gcongr
  have hP1 : (1 + ‖s‖) ^ 2 ≤ 2 * Real.exp 2 * Real.exp y := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 + y by linarith)
    rw [Real.exp_add] at h
    have h' : (1 + ‖s‖) ^ 2 ≤ (2 + y) ^ 2 := by nlinarith
    nlinarith
  have auxStep14 : Real.exp y * e = Real.exp (C1 * D) * Real.exp ((C1 * D + 1) * y) := by
    rw [auxStep13, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsq : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith
  have hM' : 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ ≤ (1 + ‖s‖) ^ 2 * (2 * M) * e := by
    have hq := mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀)
    have hf := norm_nonneg P.f₀
    have h1 : 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ ≤ (1 + ‖s‖) * (2 * M) * 1 := by
      have hd : (1 + ‖s‖) * (2 * (1 + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖)) * 1
          - (2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖)
          = 2 * (1 + ‖s‖) + 2 * (‖P.ε‖ * ‖P.g₀‖) := by ring
      rw [auxStep9]; linarith
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hsq (by linarith)) he1 zero_le_one
      (mul_nonneg (by positivity) (by linarith)))
  have hL : ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖ ≤ (1 + ‖s‖) ^ 2 * (C1 * e) :=
    mul_le_mul (by nlinarith) hΛ (norm_nonneg _) (by positivity)
  calc _ ≤ _ := hnorm
    _ ≤ (1 + ‖s‖) ^ 2 * (C1 * e) + (1 + ‖s‖) ^ 2 * (2 * M) * e := by linarith [hL, hM']
    _ = (1 + ‖s‖) ^ 2 * ((C1 + 2 * M) * e) := by ring
    _ ≤ (2 * Real.exp 2 * Real.exp y) * ((C1 + 2 * M) * e) :=
        mul_le_mul_of_nonneg_right hP1 (mul_nonneg (by linarith) (by linarith))
    _ = K * Real.exp ((C1 * D + 1) * y) := by
        rw [auxStep10]; linear_combination (2 * Real.exp 2 * (C1 + 2 * M)) * auxStep14
    _ ≤ max K (C1 * D + 1) * Real.exp (max K (C1 * D + 1) * y) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))
          (Real.exp_pos _).le (hK.trans (le_max_left _ _))

/-- 清除两个可能的极点并保留反射方程。 -/
theorem Mellin.regularize_mellin (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ)
    (hk : P.k = n / 2 + a) (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
      (∀ s : ℂ, 1 < s.re →
        E s = s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2)) ∧
      (∀ s : ℂ, 1 < s.re →
        Ê s = s * (s - 1) * mellin (fun t ↦ P.g t - P.g₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2)) ∧
      (∀ s : ℂ, E s = P.ε * Ê (1 - s)) ∧
      E 0 = 2 / n * P.f₀ ∧ Ê 0 = 2 / n * P.g₀ ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) := by
  obtain ⟨C0, auxStep4⟩ := Goldbach.Dedekind.Completion.Mellin.entirePart_growth P hf hg
  refine ⟨fun s ↦ s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀,
    fun s ↦ s * (s - 1) * P.symm.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.g₀
      + 2 / n * s * P.ε⁻¹ * P.f₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := P.differentiable_Λ₀
    fun_prop
  · have := P.symm.differentiable_Λ₀
    fun_prop
  · exact fun s hs ↦ aux4436_addEqMellin P n hn a hk h0 s hs
  · exact fun s hs ↦ aux4436_addEqMellin P.symm n hn a hk (fun ha ↦ ⟨(h0 ha).2, (h0 ha).1⟩) s hs
  · intro s
    have h1 := P.functional_equation₀ ((n : ℂ) * (1 - s) / 2 + (a : ℂ) / 2)
    have auxStep15 : (P.k : ℂ) - ((n : ℂ) * (1 - s) / 2 + (a : ℂ) / 2) = (n : ℂ) * s / 2 + (a : ℂ) / 2 := by
      rw [hk]; push_cast; ring
    rw [auxStep15, smul_eq_mul] at h1
    beta_reduce
    linear_combination s * (s - 1) * h1 - 2 / n * (1 - s) * P.f₀ * mul_inv_cancel₀ P.hε
  · beta_reduce; ring
  · beta_reduce; ring
  · exact aux4437_normLeExp_46 P n a hn C0 auxStep4

end Completion

end Goldbach.Dedekind

/- P.M56506 · 2 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4447_normLeMixedEmbedding (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖coneSeries (S : Set K) (fun b ↦ W b * signWeight A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have auxStep1 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * signWeight A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have auxStep2 : ‖signWeight A (a : K)‖ = 1 := by
      unfold signWeight
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold realSign
      split_ifs <;> simp
    rw [norm_mul, norm_mul, auxStep2, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have auxStep3 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) auxStep1 (hsum.mul_left B)
  unfold coneSeries
  calc _ ≤ _ := norm_tsum_le_tsum_norm auxStep3
    _ ≤ _ := auxStep3.tsum_le_tsum auxStep1 (hsum.mul_left B)
    _ = _ := tsum_mul_left

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- 从加权格及其对偶格得到一对整延拓。 -/
theorem cone_completion (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * archGamma A s * coneSeries (Λ : Set K) (fun a ↦ w a * signWeight A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * archGamma A s * coneSeries (traceDualSet (M : Set K))
            (fun b ↦ residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * signWeight A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖coneSeries (traceDualSet (M : Set K))
            (fun b ↦ residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * signWeight A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (unitDomain K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM auxStep4 hper hw hunit
  obtain ⟨M', auxStep5, hM'⟩ := dual_isFractionalIdeal M hM
  set ŵ := residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with auxStep6
  have auxStep7 : ∀ b, ‖ŵ b‖ ≤ B := residueTransform_bounded Λ M w B hw
  have auxStep8 : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * signWeight A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ traceDualSet (M : Set K) := by rw [← hM']; exact hb
    exact residueTransform_units Λ M hM auxStep4 A w hper hunit ε b hb'
  obtain ⟨P, hPf, auxStep9, auxStep10, hPε, auxStep11, auxStep12⟩ :=
    theta_weakFE Λ M hΛ hM auxStep4 A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have auxStep13 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, auxStep11]; exact thetaAverage_decay Λ hΛ w B hw A
  have auxStep14 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [auxStep9, auxStep12, ← hM']; exact thetaAverage_decay M' auxStep5 ŵ B auxStep7 A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [auxStep10]; simp [reflectionWeight]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [auxStep11, auxStep12]; simp [thetaConstant, hA']
  obtain ⟨E, Ê, hE, auxStep15, auxStep16, auxStep17, hFE, auxStep18, auxStep19, C, hC⟩ :=
    Mellin.regularize_mellin P (Module.finrank ℚ K) hn A.card hk h0 auxStep13 auxStep14
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with auxStep20
  have auxStep21 : C1 ≠ 0 := by
    rw [auxStep20]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, auxStep15.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_thetaAverage Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [auxStep16 s hs, hPf, auxStep11]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = mellinParameter K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_thetaAverage M' auxStep5 ŵ B auxStep7 A auxStep8 s hs
    simp only
    rw [auxStep17 s hs, auxStep9, auxStep12, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = mellinParameter K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have auxStep22 : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, auxStep22, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [auxStep18, auxStep11]
    by_cases hA : A = ∅
    · simp only [thetaConstant, hA, ite_true, hρ, auxStep20]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      ring
    · simp [thetaConstant, hA]
  · simp only
    rw [auxStep19, auxStep12]
    by_cases hA : A = ∅
    · simp only [thetaConstant, hA, ite_true, hρ, auxStep20]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      rw [auxStep6]
      ring
    · simp [thetaConstant, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have auxStep23 : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have auxStep24 : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right auxStep23 hx)
    have auxStep25 : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left auxStep25 (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := summable_coneNorm M' auxStep5 (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact aux4447_normLeMixedEmbedding M' ŵ B auxStep7 A s hs hsum

end Completion

end Goldbach.Dedekind
end FileZeroReflection

section FileZeroIdealClasses
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 按理想类分解 ζ

以类代表把非零理想和写成锥级数。迹对偶的范数公式固定判别式因子。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M92638 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4537_mulEqOne_76 (r : ℝ) : realSign r * realSign r = 1 := by
  unfold realSign
  split_ifs <;> norm_num

/-- 非零元素的实位符号乘积平方为一。 -/
theorem signWeight_square (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    signWeight A x * signWeight A x = 1 := by
  unfold signWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => aux4537_mulEqOne_76 _

/-- 空实位集的符号乘积为一。 -/
theorem signWeight_empty (x : K) : signWeight (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [signWeight]

end Completion

end Goldbach.Dedekind

/- P.M79702 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
/-- 用无限位符号修正主理想上的特征值。 -/
noncomputable def finiteValue (c : RayCharacter K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * signWeight c.oddPlaces (a : K)

omit [NumberField K] in
private theorem aux4423_valueNeZero_464 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
/-- 主理想特征值分解成有限部分和实位符号。 -/
theorem principal_value (c : RayCharacter K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = finiteValue c a * signWeight c.oddPlaces (a : K) := by
  simp only [finiteValue, if_neg ha]
  rw [mul_assoc, signWeight_square _ (aux4423_valueNeZero_464 ha), mul_one]

end Completion

end Goldbach.Dedekind

/- P.M97887 · 2 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- 将理想特征限制到指定类代表对应的格上。 -/
noncomputable def idealWeight (c : RayCharacter K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then finiteValue c h.choose / c.toFun J else 0

/-- 限制到整数环时恢复理想类的权。 -/
theorem idealWeight_onIntegers (c : RayCharacter K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    idealWeight c J (a : K) = finiteValue c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold idealWeight
  rw [dite_eq_left h, hb]

end Completion

end Goldbach.Dedekind

/- P.M06771 · 7 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4521_sumEqCard_20 {Y T : Type*} [Finite T] [Nonempty T] (g : Y → ℂ) :
    ∑' q : Y × T, g q.1 = (Nat.card T : ℂ) * ∑' y, g y := by
  classical
  have := Fintype.ofFinite T
  by_cases hg : Summable g
  · have h : HasSum (fun q : Y × T => g q.1) (∑ _t : T, ∑' y, g y) := by
      have e : (fun q : Y × T => g q.1) = fun q => ∑ t : T, (if q.2 = t then g q.1 else 0) := by
        funext q
        simp
      rw [e]
      refine hasSum_sum fun t _ => ?_
      have hinj : Function.Injective (fun y : Y => (y, t)) := fun a b h => (Prod.mk.inj h).1
      rw [← hinj.hasSum_iff]
      · have e2 : ((fun q : Y × T => if q.2 = t then g q.1 else 0) ∘ fun y => (y, t)) = g := by
          funext y
          simp
        rw [e2]
        exact hg.hasSum
      · rintro ⟨y, t'⟩ hq
        have ht : t' ≠ t := by
          rintro rfl
          exact hq ⟨y, rfl⟩
        simp [ht]
    rw [h.tsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · obtain ⟨t⟩ := ‹Nonempty T›
    have hn : ¬ Summable (fun q : Y × T => g q.1) := by
      intro h
      exact hg (h.comp_injective (i := fun y : Y => (y, t)) (fun a b h => (Prod.mk.inj h).1))
    rw [tsum_eq_zero_of_not_summable hn, tsum_eq_zero_of_not_summable hg, mul_zero]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private noncomputable def aux4522_idealFractionalIdeal (J : (Ideal (𝓞 K))⁰)
    (z : {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))}) :
    {x : K // x ∈ (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) ∧
      mixedEmbedding K x ∈ fundamentalCone K} :=
  ⟨((preimageOfMemIntegerSet z.1 : 𝓞 K) : K),
    (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).2 ⟨_, z.2, rfl⟩, by
      rw [mixedEmbedding_preimageOfMemIntegerSet]
      exact z.1.2.1⟩

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem aux4523_bijectiveInProof_19 (J : (Ideal (𝓞 K))⁰) :
    Function.Bijective (aux4522_idealFractionalIdeal (K := K) J) := by
  constructor
  · intro z₁ z₂ h
    have h₀ := congrArg (mixedEmbedding K) (congrArg Subtype.val h)
    have h' : (z₁.1 : mixedSpace K) = z₂.1 := by
      simpa only [aux4522_idealFractionalIdeal, mixedEmbedding_preimageOfMemIntegerSet] using h₀
    exact Subtype.ext (Subtype.ext h')
  · rintro ⟨x, hxJ, hxC⟩
    obtain ⟨x', auxStep1, hx'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).1 hxJ
    subst hx'
    have ha : mixedEmbedding K ((x' : 𝓞 K) : K) ∈ integerSet K :=
      mem_integerSet.2 ⟨hxC, x', rfl⟩
    have hp : preimageOfMemIntegerSet ⟨_, ha⟩ = x' := preimageOfMemIntegerSet_mixedEmbedding ha
    refine ⟨⟨⟨_, ha⟩, by rw [hp]; exact auxStep1⟩, ?_⟩
    apply Subtype.ext
    simp only [aux4522_idealFractionalIdeal, hp]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private noncomputable def aux4524_integerSetPreimageOfMemIntegerSet (J : (Ideal (𝓞 K))⁰) :
    {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} ×
        Units.torsion K :=
  (Equiv.subtypeEquiv (integerSetEquiv K)
      (q := fun q => (J : Ideal (𝓞 K)) ∣ ((q.1.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
      fun a => by rw [integerSetEquiv_apply_fst, Ideal.dvd_span_singleton]).trans
    ((Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun P : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val} =>
        (J : Ideal (𝓞 K)) ∣ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))).trans
      (Equiv.prodCongrLeft fun _ =>
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun I : (Ideal (𝓞 K))⁰ => Submodule.IsPrincipal (I : Ideal (𝓞 K)))
          (fun I => (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)))).trans
        (Equiv.subtypeEquivRight fun _ => and_comm)))

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem aux4525_idealIdentity_99 (J : (Ideal (𝓞 K))⁰)
    (z : {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))}) :
    (((aux4524_integerSetPreimageOfMemIntegerSet J z).1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.span {(preimageOfMemIntegerSet z.1 : 𝓞 K)} := rfl

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem aux4526_normPreimageOfMemIntegerSet (a : integerSet K) :
    |((Algebra.norm ℚ ((preimageOfMemIntegerSet a : 𝓞 K) : K) : ℚ) : ℝ)| =
      ((Ideal.absNorm (Ideal.span {(preimageOfMemIntegerSet a : 𝓞 K)}) : ℕ) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, ← Rat.cast_abs, ← mixedEmbedding.norm_eq_norm,
    mixedEmbedding_preimageOfMemIntegerSet, ← intNorm_coe]
  rfl

/-- 主理想之和与基本锥上的生成元之和一致。 -/
theorem sum_principalCone (J : (Ideal (𝓞 K))⁰) (W : K → ℂ) (f : Ideal (𝓞 K) → ℂ)
    (hf : ∀ a : 𝓞 K, a ≠ 0 → W (a : K) = f (Ideal.span {a})) (s : ℂ) :
    coneSeries (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) W s =
      ((Units.torsionOrder K : ℕ) : ℂ) *
        ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
          f P * ((Ideal.absNorm (P : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  unfold coneSeries
  rw [← Equiv.tsum_eq (Equiv.ofBijective _ (aux4523_bijectiveInProof_19 J))]
  rw [← Equiv.tsum_eq (aux4524_integerSetPreimageOfMemIntegerSet J).symm]
  rw [Units.torsionOrder, ← aux4521_sumEqCard_20]
  refine tsum_congr fun q => ?_
  set z := (aux4524_integerSetPreimageOfMemIntegerSet J).symm q with hz
  have hq : q = aux4524_integerSetPreimageOfMemIntegerSet J z := by rw [hz, Equiv.apply_symm_apply]
  rw [hq, aux4525_idealIdentity_99]
  simp only [Equiv.ofBijective_apply, aux4522_idealFractionalIdeal]
  rw [hf _ (nonZeroDivisors.coe_ne_zero _), aux4526_normPreimageOfMemIntegerSet, Complex.ofReal_natCast]

end Completion

end Goldbach.Dedekind

/- P.M59473 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 由类代表把理想改写成主理想倍数。 -/
theorem reindex_principalMultiples (J : (Ideal (𝓞 K))⁰) (g : Ideal (𝓞 K) → ℂ) :
    ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        g ((I : Ideal (𝓞 K)) * J) =
      ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal}, g P := by
  classical
  let e : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} :=
    (((Equiv.dvd J).subtypeEquiv
      (p := fun I : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹)
      (q := fun P : {P : (Ideal (𝓞 K))⁰ // J ∣ P} ↦ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).IsPrincipal)
      (fun I ↦ by
        show _ ↔ (((J * I : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K)).IsPrincipal
        rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _), Subtype.coe_eta, map_mul ClassGroup.mk0 J I]
        constructor
        · intro h
          rw [h, mul_inv_cancel]
        · intro h
          exact eq_inv_of_mul_eq_one_right h)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun P : (Ideal (𝓞 K))⁰ ↦ J ∣ P)
        (fun P ↦ (P : Ideal (𝓞 K)).IsPrincipal))).trans
      (Equiv.subtypeEquivRight (fun P ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]))
  rw [← e.tsum_eq (fun P ↦ g P)]
  refine tsum_congr fun I => ?_
  show g ((I : Ideal (𝓞 K)) * J) = g (((J * I.1 : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K))
  rw [Submonoid.coe_mul, mul_comm]

end Completion

end Goldbach.Dedekind

/- P.M06591 · 7 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4528_idealIdentity_16 (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} := by
  have := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).to_subtype
  refine Finite.of_injective
    (fun x ↦ (⟨x.1.1, x.2⟩ : {J : Ideal (𝓞 K) | Ideal.absNorm J = n})) ?_
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  exact h'

private lemma aux4529_isEmptyIdentity (K : Type*) [Field K] [NumberField K] :
    IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = 0} := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : (x.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.1 x.2
  have h2 : (x.1 : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 x.1.2
  exact h2 (by rw [h1]; rfl)

private def aux4530_idealAbsNorm_10 (K : Type*) [Field K] [NumberField K] (n : ℕ) (hn : n ≠ 0) :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {J : Ideal (𝓞 K) // Ideal.absNorm J = n} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, mem_nonZeroDivisors_iff_ne_zero.2 fun h ↦ hn (by
    rw [← y.2, Ideal.absNorm_eq_zero_iff]; exact h)⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma aux4531_idealEqLSeries (K : Type*) [Field K] [NumberField K] (h : Ideal (𝓞 K) → ℂ) (s : ℂ)
    (n : ℕ) :
    ∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        h x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
      LSeries.term (fun m ↦ ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = m), h I) s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := aux4529_isEmptyIdentity K
    rw [tsum_empty, LSeries.term_zero]
  have := aux4528_idealIdentity_16 K n
  have : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofFinite _
  have : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
    Finite.of_equiv _ (aux4530_idealAbsNorm_10 K n hn)
  have : Fintype {J : Ideal (𝓞 K) // Ideal.absNorm J = n} := Fintype.ofFinite _
  rw [tsum_fintype, LSeries.term_of_ne_zero hn, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype]
  have hx : ∀ x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
      h x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        h x.1 * (n : ℂ) ^ (-s) := fun x ↦ by rw [x.2]
  rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.sum_mul, cpow_neg, ← div_eq_mul_inv]
  congr 1
  exact Fintype.sum_equiv (aux4530_idealAbsNorm_10 K n hn) _ _ fun _ ↦ rfl

private lemma aux4532_idealLeLSeries (K : Type*) [Field K] [NumberField K] (c : RayCharacter K) (s : ℂ)
    (n : ℕ) :
    ∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        ‖c.toFun x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖LSeries.term (fun m ↦ (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = m} : ℂ)) s n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := aux4529_isEmptyIdentity K
    rw [tsum_empty]
    exact norm_nonneg _
  have := aux4528_idealIdentity_16 K n
  have : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofFinite _
  rw [tsum_fintype, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  calc ∑ x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        ‖c.toFun x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)‖
      ≤ ∑ _x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
          (n : ℝ) ^ (-s.re) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul, x.2, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
        exact mul_le_of_le_one_left (by positivity) (c.norm_le_one _)
    _ = (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n} : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_congr (aux4530_idealAbsNorm_10 K n hn)]
    _ = ‖(Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n} : ℂ)‖ / (n : ℝ) ^ s.re := by
        rw [Complex.norm_natCast, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- 理想特征级数的绝对可和性。 -/
theorem idealSeries_summable (c : RayCharacter K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : (Ideal (𝓞 K))⁰ ↦
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  apply Summable.of_norm
  rw [← (Equiv.sigmaFiberEquiv
    (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦ ?_, ?_⟩
  · have := aux4528_idealIdentity_16 K n
    exact Summable.of_finite
  · exact Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ aux4532_idealLeLSeries K c s n) (IdealSeries.summable_idealCounts (K := K) hs).norm

/-- 逐范数求和等于直接对非零理想求和。 -/
theorem series_overIdeals (c : RayCharacter K) {s : ℂ} (hs : 1 < s.re) :
    c.dirichletSeries s = ∑' I : (Ideal (𝓞 K))⁰,
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  have key : (∑' I : (Ideal (𝓞 K))⁰,
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)) =
      ∑' n : ℕ, ∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        c.toFun x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
    rw [← (Equiv.sigmaFiberEquiv
      (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))).tsum_eq]
    exact Summable.tsum_sigma' (fun n ↦ by have := aux4528_idealIdentity_16 K n; exact Summable.of_finite)
      ((Equiv.sigmaFiberEquiv _).summable_iff.2 (idealSeries_summable c hs))
  rw [key, RayCharacter.dirichletSeries, LSeries]
  exact tsum_congr fun n ↦ (aux4531_idealEqLSeries K c.toFun s n).symm

end Completion

end Goldbach.Dedekind

/- P.M23490 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 按理想类拆分可和级数。 -/
theorem sum_byClass {f : (Ideal (𝓞 K))⁰ → ℂ} (hf : Summable f) :
    ∑' I, f I = ∑ C : ClassGroup (𝓞 K),
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}, f I := by
  classical
  let e : (Σ C : ClassGroup (𝓞 K), {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}) ≃
      (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv (fun I => ClassGroup.mk0 I)
  have hs : Summable fun p => f (e p) := (e.summable_iff).mpr hf
  have h1 : ∀ C : ClassGroup (𝓞 K),
      Summable fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} => f I :=
    fun C => hf.comp_injective Subtype.val_injective
  rw [← e.tsum_eq, Summable.tsum_sigma' h1 hs, tsum_fintype]
  rfl

end Completion

end Goldbach.Dedekind

/- P.M72012 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
/-- 狄利克雷级数按类代表展开为加权锥级数。 -/
theorem series_byClass (c : RayCharacter K) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (auxStep1 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) {s : ℂ} (hs : 1 < s.re) :
    c.dirichletSeries s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
      ∑ i, ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
        coneSeries (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ idealWeight c (J i) x * signWeight c.oddPlaces x) s := by
  classical
  set w : ℂ := ((Units.torsionOrder K : ℕ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  set g : Ideal (𝓞 K) → ℂ := fun P ↦ c.toFun P * ((Ideal.absNorm P : ℕ) : ℂ) ^ (-s) with hg
  have key : ∀ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) c.modulus →
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
          c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        w⁻¹ * (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
          coneSeries (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
            (fun x ↦ idealWeight c J x * signWeight c.oddPlaces x) s) := by
    intro J auxStep2
    have auxStep3 : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
    have auxStep4 : c.toFun J ≠ 0 := fun h ↦ ((c.eq_zero_iff _ auxStep3).1 h) auxStep2
    have auxStep5 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h ↦ auxStep3 (Ideal.absNorm_eq_zero_iff.1 h)
    have auxStep6 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ auxStep5 h.1
    have auxStep7 : ∀ I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
          (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s * (c.toFun J)⁻¹) *
            g (((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * J) := by
      intro I
      simp only [hg]
      rw [map_mul Ideal.absNorm, Nat.cast_mul, natCast_mul_natCast_cpow, c.map_mul,
        cpow_neg ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ)]
      field_simp
    have hW : ∀ a : 𝓞 K, a ≠ 0 →
        (fun x ↦ idealWeight c J x * signWeight c.oddPlaces x) (a : K) =
          (fun P ↦ c.toFun P / c.toFun J) (Ideal.span {a}) := by
      intro a ha
      simp only
      rw [idealWeight_onIntegers, principal_value c ha]
      ring
    rw [tsum_congr auxStep7, tsum_mul_left, reindex_principalMultiples J g,
      sum_principalCone J _ (fun P ↦ c.toFun P / c.toFun J) hW s]
    have hinner : ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
        c.toFun ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) / c.toFun J *
          ((Ideal.absNorm ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        (c.toFun J)⁻¹ * ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
            g ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun P ↦ ?_
      simp only [hg]
      ring
    rw [hinner]
    field_simp
    rw [hw]
  rw [series_overIdeals c hs, sum_byClass (idealSeries_summable c hs)]
  let e : ι ≃ ClassGroup (𝓞 K) := (Equiv.ofBijective _ auxStep1).trans (Equiv.inv _)
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact key (J i) (hcop i)

end Completion

end Goldbach.Dedekind

/- P.M87026 · 2 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 迹对偶集与分式理想对偶一致。 -/
theorem dualSet_eq_dual (J : FractionalIdeal (𝓞 K)⁰ K) (auxStep1 : J ≠ 0) :
    traceDualSet (J : Set K) = (FractionalIdeal.dual ℤ ℚ J : Set K) := by
  ext x
  rw [SetLike.mem_coe, FractionalIdeal.mem_dual auxStep1]
  change (∀ a ∈ (J : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * x) = z) ↔ _
  simp only [SetLike.mem_coe, Algebra.traceForm_apply, RingHom.mem_range,
    eq_intCast, mul_comm x]
  exact forall₂_congr fun _ _ => exists_congr fun _ => eq_comm

/-- 对偶范数引入的是绝对判别式而非其任意倍数。 -/
theorem dual_norm (J : FractionalIdeal (𝓞 K)⁰ K) (auxStep1 : J ≠ 0) :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ J) =
      (FractionalIdeal.absNorm J * |(discr K : ℚ)|)⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ, map_mul, map_inv₀,
    ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
    ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K, Nat.cast_natAbs, Int.cast_abs, mul_inv, mul_comm]

end Completion

end Goldbach.Dedekind
end FileZeroIdealClasses
