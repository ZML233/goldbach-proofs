import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Algebra.Module.ZLattice.Covolume

section FileZeroThetaDefs
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 基本核、迹配对和一维高斯变换

先固定带符号的格点权和迹对偶。分别计算实位与复位的高斯变换，保留复位的二倍迹。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M33870 · 4 项 -/
namespace Goldbach.Dedekind

open NumberField NumberField.InfinitePlace Complex

/-- 实位的符号，非正点取负一。 -/
noncomputable def realSign (x : ℝ) : ℂ := if 0 < x then 1 else -1

/-- 理想上的有限阶特征所需数据，包含有限模与带奇性的实位。 -/
structure RayCharacter (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  oddPlaces : Finset {v : InfinitePlace K // v.IsReal}
  modulus_ne_bot : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ oddPlaces, realSign (embedding_of_isReal v.2 (a : K))

namespace RayCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- 按绝对范数合并理想系数。 -/
noncomputable def coeff (c : RayCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

/-- 用范数系数定义的狄利克雷级数。 -/
noncomputable def dirichletSeries (c : RayCharacter K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

end RayCharacter

end Goldbach.Dedekind

/- P.M00242 · 6 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

/-- 奇实位上的符号乘积。 -/
noncomputable def signWeight (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) : ℂ :=
  ∏ v ∈ A, realSign (embedding_of_isReal v.2 x)

/-- 按实位奇偶性及复位数分解的无穷位因子。 -/
noncomputable def archGamma (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - A.card) * Gammaℝ (s + 1) ^ A.card * Gammaℂ s ^ nrComplexPlaces K

/-- 只在单位基本锥上求和的范数级数。 -/
noncomputable def coneSeries (S : Set K) (W : K → ℂ) (s : ℂ) : ℂ :=
  ∑' x : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
    W x * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)

/-- 由迹配对取整数刻画的对偶集。 -/
def traceDualSet (S : Set K) : Set K :=
  {b | ∀ a ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z}

/-- 权函数在有限格商上的离散傅里叶变换。 -/
noncomputable def residueTransform (Λ M : AddSubgroup K) (w : K → ℂ) (b : K) : ℂ :=
  (Nat.card (Λ ⧸ M.addSubgroupOf Λ) : ℂ)⁻¹ *
    ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, w ((Quotient.out r : Λ) : K) *
      exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * b) : ℚ) : ℂ))

/-- 混合嵌入格点上附带奇实位因子的加权 theta 级数。 -/
noncomputable def weightedTheta (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) : ℂ :=
  ∑' a : S, w a * (∏ v ∈ A, ((embedding_of_isReal v.2 (a : K) : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v (a : K) ^ 2 : ℝ) : ℂ))

end Completion

end Goldbach.Dedekind

/- P.M01772 · 8 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- 从单位对数空间恢复满足加权和为零的所有坐标。 -/
noncomputable def logScale (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

/-- 各对数坐标对应的正伸缩量。 -/
noncomputable def placeScale (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  Real.exp (logScale y v)

variable (K) in
open scoped Classical in
/-- 单位对数格的基本域。 -/
noncomputable def unitDomain : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

open scoped Classical in
/-- 在单位基本域上积分的 theta 函数。 -/
noncomputable def thetaAverage (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) : ℂ :=
  ∫ y in unitDomain K, ((∏ v ∈ A, Real.exp (logScale y v.1 / 2) : ℝ) : ℂ) *
    weightedTheta S w A (fun v ↦ t * placeScale y v)

variable (K) in
open scoped Classical in
/-- 原点格点对平均值的贡献。 -/
noncomputable def thetaConstant (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal}) : ℂ :=
  if A = ∅ then w 0 * ((volume (unitDomain K)).toReal : ℂ) else 0

variable (K) in
/-- Mellin 变量的次数及奇偶性修正。 -/
noncomputable def mellinParameter (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
/-- 反射方程中由域次数与奇实位数决定的权。 -/
noncomputable def reflectionWeight (A : Finset {v : InfinitePlace K // v.IsReal}) : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

open scoped Classical in
/-- 取对数坐标后的单个格点的 Mellin 被积函数。 -/
noncomputable def mellinKernel (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) : ℂ :=
  ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
    ((Real.exp (-(Real.pi * ∑ v, (v.mult : ℝ) * Real.exp (x v) * v a ^ 2)) : ℝ) : ℂ) *
    exp (∑ v, ((v.mult : ℂ) * s / 2 + (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) * (x v : ℂ))

end Completion

end Goldbach.Dedekind

/- P.M92631 · 2 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 单个域元素对应的 theta 项。 -/
noncomputable def thetaTerm (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) : ℂ :=
  (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2 : ℝ) : ℂ))

/-- 奇实位的尺度乘积。 -/
noncomputable def oddScale (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) : ℂ :=
  ((∏ v ∈ A, Real.exp (logScale y v.1 / 2) : ℝ) : ℂ)

end Completion

end Goldbach.Dedekind

/- P.M65216 · 3 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- 混合空间上的实双线性迹配对。 -/
noncomputable def tracePair (x y : mixedSpace K) : ℝ :=
  ∑ v, x.1 v * y.1 v + ∑ w, 2 * (x.2 w * y.2 w).re

/-- 实位乘上线性因子的多元高斯函数。 -/
noncomputable def signedGaussian (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (z : mixedSpace K) : ℂ :=
  (∏ v ∈ A, ((z.1 v : ℝ) : ℂ)) *
    exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ))

/-- 相对于迹配对的傅里叶变换。 -/
noncomputable def traceFourier (g : mixedSpace K → ℂ) (b : mixedSpace K) : ℂ :=
  ∫ z, g z * exp (-((2 * Real.pi * tracePair K z b : ℝ) : ℂ) * I)

end Goldbach.Dedekind.Completion.Poisson

/- P.M09678 · 5 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory

private lemma aux4685_quotientMemM {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    ((a - Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) ∈ M := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ)) :
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

private lemma aux4686_quotientAddGroupEqR {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (auxStep1 : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (QuotientAddGroup.mk (Quotient.out r + ⟨(m : G), auxStep1 m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  rw [QuotientAddGroup.mk_add]
  have h0 : (QuotientAddGroup.mk (⟨(m : G), auxStep1 m.2⟩ : Λ) : Λ ⧸ M.addSubgroupOf Λ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact m.2
  rw [h0, add_zero]
  exact Quotient.out_eq r

private noncomputable def aux4687_addSubgroupOfInProof_2 {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M :=
  (QuotientAddGroup.mk a, ⟨_, aux4685_quotientMemM Λ M a⟩)

private noncomputable def aux4688_addSubgroupOfInProof {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (auxStep1 : M ≤ Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M ≃ Λ where
  toFun p := Quotient.out p.1 + ⟨(p.2 : G), auxStep1 p.2.2⟩
  invFun := aux4687_addSubgroupOfInProof_2 Λ M
  left_inv := by
    rintro ⟨r, m⟩
    refine Prod.ext (aux4686_quotientAddGroupEqR Λ M auxStep1 r m) ?_
    apply Subtype.ext
    show ((Quotient.out r + ⟨(m : G), auxStep1 m.2⟩ - Quotient.out (QuotientAddGroup.mk
      (Quotient.out r + ⟨(m : G), auxStep1 m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) = (m : G)
    rw [aux4686_quotientAddGroupEqR Λ M auxStep1 r m, add_sub_cancel_left]
  right_inv a := add_sub_cancel _ _

/-- 按有限陪集拆分绝对可和的格点级数。 -/
theorem sumOverCosets {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (auxStep1 : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  have hs' : Summable ((fun a : Λ ↦ h a) ∘ aux4688_addSubgroupOfInProof Λ M auxStep1) :=
    (Equiv.summable_iff (aux4688_addSubgroupOfInProof Λ M auxStep1) (f := fun a : Λ ↦ h a)).mpr hs
  rw [← (aux4688_addSubgroupOfInProof Λ M auxStep1).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((aux4688_addSubgroupOfInProof Λ M auxStep1 c : Λ) : G)) hs', tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ rfl

end Goldbach.Dedekind.Completion.Poisson

/- P.M32110 · 3 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4670_fractionalIdealEqAddSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {ι : Type*}
    (e : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) ≃ ι) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup =
      AddSubgroup.closure (Set.range ((NumberField.basisOfFractionalIdeal K I).reindex e)) := by
  ext x
  rw [Module.Basis.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_toAddSubgroup, NumberField.mem_span_basisOfFractionalIdeal]
  rfl

private noncomputable def aux4671_freeChooseBasisIndex (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃
      Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
      NumberField.fractionalIdeal_rank])

/-- 子格指数给出分式理想范数之比。 -/
theorem normByIndex (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (auxStep1 : M ≤ Λ) :
    ((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
        (Λ : Submodule (𝓞 K) K).toAddSubgroup).FiniteIndex ∧
      FractionalIdeal.absNorm M = (Nat.card (↥(Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℚ) * FractionalIdeal.absNorm Λ := by
  classical
  set auxStep2 := Units.mk0 Λ hΛ with auxStep3
  set auxStep4 := Units.mk0 M hM with hIM
  set auxStep5 := (NumberField.basisOfFractionalIdeal K auxStep2).reindex (aux4671_freeChooseBasisIndex auxStep2).symm
  set bM := (NumberField.basisOfFractionalIdeal K auxStep4).reindex (aux4671_freeChooseBasisIndex auxStep4).symm
  have auxStep6 : |(NumberField.integralBasis K).det auxStep5| = FractionalIdeal.absNorm Λ :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K auxStep2 (aux4671_freeChooseBasisIndex auxStep2)
  have hNM : |(NumberField.integralBasis K).det bM| = FractionalIdeal.absNorm M :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K auxStep4 (aux4671_freeChooseBasisIndex auxStep4)
  have hrel : (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
      (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) = |auxStep5.det bM| :=
    AddSubgroup.relIndex_eq_abs_det _ _ (fun x hx => auxStep1 hx) bM auxStep5
      (aux4670_fractionalIdealEqAddSubgroup auxStep4 _) (aux4670_fractionalIdealEqAddSubgroup auxStep2 _)
  have hmul : FractionalIdeal.absNorm M =
      (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
        (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) * FractionalIdeal.absNorm Λ := by
    rw [hrel, ← auxStep6, ← hNM, ← Module.Basis.det_mul_det _ auxStep5 bM, abs_mul, mul_comm]
  have auxStep7 : FractionalIdeal.absNorm M ≠ 0 := by
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact hM
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply auxStep7
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  rw [h0]; simp

end Goldbach.Dedekind.Completion.Poisson

/- P.M53670 · 3 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4483_powLeFactorial_15 (k : ℕ) (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    t ^ k ≤ (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * t ^ 2) := by
  have h1 : 1 ≤ Real.exp (a * t ^ 2) := Real.one_le_exp (by positivity)
  have h2 : (a * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (a * t ^ 2) :=
    Real.pow_div_factorial_le_exp (x := a * t ^ 2) (hx := by positivity) (n := k)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hak : (0 : ℝ) < a ^ k := pow_pos ha k
  have h3 : t ^ (2 * k) ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * t ^ 2) := by
    rw [div_le_iff₀ hf, mul_pow, ← pow_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hak]
    nlinarith [h2]
  have h4 : t ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt t 1 with h | h
    · have : t ^ k ≤ 1 := pow_le_one₀ ht h
      have : 0 ≤ t ^ (2 * k) := by positivity
      linarith
    · have : t ^ k ≤ t ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
      linarith
  rw [add_mul, one_mul]
  linarith

/-- 奇高斯函数连续。 -/
theorem continuous_signedGaussian (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ) :
    Continuous (signedGaussian K A y) := by
  unfold signedGaussian
  fun_prop

/-- 用稍慢的高斯衰减吸收各实位上的多项式因子。 -/
theorem signedGaussian_bound (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z, ‖signedGaussian K A y z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := by
  set k := A.card
  set S : ℝ := ∑ v, 1 / y v with auxStep1
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => (one_div_pos.2 (hy v)).le
  set m : ℝ := 1 / (1 + S) with auxStep2
  have hm : 0 < m := by positivity
  have auxStep3 : ∀ v, m ≤ y v := by
    intro v
    have h1 : 1 / y v ≤ S :=
      Finset.single_le_sum (f := fun v => 1 / y v) (fun w _ => (one_div_pos.2 (hy w)).le)
        (Finset.mem_univ v)
    have h2 : 1 / y v ≤ 1 + S := by linarith
    calc m = 1 / (1 + S) := rfl
      _ ≤ 1 / (1 / y v) := one_div_le_one_div_of_le (one_div_pos.2 (hy v)) h2
      _ = y v := by rw [one_div_one_div]
  set a : ℝ := Real.pi * m / 2 with auxStep4
  have ha : 0 < a := by positivity
  refine ⟨1 + (k.factorial : ℝ) / a ^ k, a, ha, fun z => ?_⟩
  unfold signedGaussian
  set E : ℝ := ∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 with auxStep5
  have auxStep6 : ∀ v : {v : InfinitePlace K // v.IsReal}, 0 ≤ y v.1 * z.1 v ^ 2 := fun v => by
    have := hy v.1; positivity
  have auxStep7 : ∀ w : {w : InfinitePlace K // w.IsComplex}, 0 ≤ 2 * y w.1 * ‖z.2 w‖ ^ 2 :=
    fun w => by have := hy w.1; positivity
  have hs1 : 0 ≤ ∑ v, y v.1 * z.1 v ^ 2 := Finset.sum_nonneg fun v _ => auxStep6 v
  have auxStep8 : 0 ≤ ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 := Finset.sum_nonneg fun w _ => auxStep7 w
  have auxStep9 : 0 ≤ E := add_nonneg hs1 auxStep8
  have auxStep10 : m * ‖z‖ ^ 2 ≤ E := by
    have hr : 0 ≤ Real.sqrt (E / m) := Real.sqrt_nonneg _
    have key : ‖z‖ ≤ Real.sqrt (E / m) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hr]
        intro v
        rw [Real.norm_eq_abs]
        apply Real.abs_le_sqrt
        rw [le_div_iff₀ hm]
        have h1 : y v.1 * z.1 v ^ 2 ≤ ∑ u, y u.1 * z.1 u ^ 2 :=
          Finset.single_le_sum (f := fun u => y u.1 * z.1 u ^ 2) (fun u _ => auxStep6 u)
            (Finset.mem_univ v)
        have h3 : m * z.1 v ^ 2 ≤ y v.1 * z.1 v ^ 2 :=
          mul_le_mul_of_nonneg_right (auxStep3 v.1) (sq_nonneg _)
        nlinarith
      · rw [pi_norm_le_iff_of_nonneg hr]
        intro w
        rw [← abs_of_nonneg (norm_nonneg (z.2 w))]
        apply Real.abs_le_sqrt
        rw [le_div_iff₀ hm]
        have h1 : 2 * y w.1 * ‖z.2 w‖ ^ 2 ≤ ∑ u, 2 * y u.1 * ‖z.2 u‖ ^ 2 :=
          Finset.single_le_sum (f := fun u => 2 * y u.1 * ‖z.2 u‖ ^ 2) (fun u _ => auxStep7 u)
            (Finset.mem_univ w)
        have h3 : m * ‖z.2 w‖ ^ 2 ≤ y w.1 * ‖z.2 w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (auxStep3 w.1) (sq_nonneg _)
        have h4 : 0 ≤ y w.1 * ‖z.2 w‖ ^ 2 := by have := hy w.1; positivity
        nlinarith
    have h5 := pow_le_pow_left₀ (norm_nonneg z) key 2
    rw [Real.sq_sqrt (div_nonneg auxStep9 hm.le), le_div_iff₀ hm] at h5
    linarith
  have auxStep11 : ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ ≤ ‖z‖ ^ k := by
    rw [norm_prod]
    calc ∏ v ∈ A, ‖((z.1 v : ℝ) : ℂ)‖ ≤ ∏ _v ∈ A, ‖z‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => by
            rw [Complex.norm_real]
            exact (norm_le_pi_norm z.1 v).trans (norm_fst_le z))
      _ = ‖z‖ ^ k := Finset.prod_const _
  have auxStep12 : ‖exp (-((Real.pi * E : ℝ) : ℂ))‖ = Real.exp (-(Real.pi * E)) := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  rw [norm_mul, auxStep12]
  have hpe : Real.exp (-(Real.pi * E)) ≤ Real.exp (-(2 * a) * ‖z‖ ^ 2) := by
    apply Real.exp_le_exp.2
    have : Real.pi * (m * ‖z‖ ^ 2) ≤ Real.pi * E :=
      mul_le_mul_of_nonneg_left auxStep10 Real.pi_pos.le
    rw [auxStep4]
    nlinarith
  have auxStep13 := aux4483_powLeFactorial_15 k a ha ‖z‖ (norm_nonneg z)
  calc ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ * Real.exp (-(Real.pi * E))
      ≤ ‖z‖ ^ k * Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        mul_le_mul auxStep11 hpe (Real.exp_pos _).le (by positivity)
    _ ≤ ((1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * ‖z‖ ^ 2)) *
          Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right auxStep13 (Real.exp_pos _).le
    _ = (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (-a * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end Goldbach.Dedekind.Completion.Poisson

/- P.M21635 · 9 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory Filter Topology

private lemma aux4470_expIdentity_303 (y b x : ℝ) :
    Complex.exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * Complex.exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma aux4471_posDefInProof_16 (y : ℝ) (hy : 0 < y) : 0 < (((Real.pi * y : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]
  positivity

/-- 实一维傅里叶积分的可积性。 -/
theorem integrable_realGaussian (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have h : (fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I)) =
      fun x : ℝ ↦ Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        (-2 * Real.pi * b * I) * x + 0) := funext (aux4470_expIdentity_303 y b)
  rw [h]
  exact integrable_cexp_quadratic (aux4471_posDefInProof_16 y hy) _ _

/-- 偶实位高斯变换的标准化常数。 -/
theorem fourier_realGaussian (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  simp_rw [aux4470_expIdentity_303 y b]
  have auxStep1 : (-((Real.pi * y : ℝ) : ℂ)).re < 0 := by
    rw [Complex.neg_re]; exact neg_neg_of_pos (aux4471_posDefInProof_16 y hy)
  rw [integral_cexp_quadratic auxStep1]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  · have h1 : (Real.pi : ℂ) / - -((Real.pi * y : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow (inv_nonneg.2 hy.le)]
    congr 1
    rw [Real.inv_rpow hy.le, neg_div, Real.rpow_neg hy.le]
  · push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf

private lemma aux4474_expIdentity_94 (y b x : ℝ) :
    ‖Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)‖ =
      Real.exp (-(Real.pi * y) * x ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]

private lemma aux4475_tendstoExp (y : ℝ) (hy : 0 < y) (b : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [aux4474_expIdentity_94]
  have hneg : -(Real.pi * y) < 0 := by
    have : 0 < Real.pi * y := by positivity
    linarith
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg hneg)

private lemma aux4476_hasDerivAtExp (a c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ) ^ 2 + c * t + 0))
      ((-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) x := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + c * z + 0))
      ((-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) (x : ℂ) := by
    have := ((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-a)).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp
    refine HasDerivAt.congr_deriv (f := fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + c * z + 0)) this ?_
    simp only [id, Pi.add_apply]
    push_cast
    ring_nf
  exact h.comp_ofReal

/-- 实位多乘一次坐标后仍可积。 -/
theorem integrable_oddGaussian (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ ↦ (x : ℂ) *
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have hg := (integrable_mul_cexp_neg_mul_sq (aux4471_posDefInProof_16 y hy)).norm
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have h1 : exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) = Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    congr 1
    push_cast
    ring
  have h2 : exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = Complex.exp (((-(2 * Real.pi * (x * b)) : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
  rw [mul_assoc, norm_mul, norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]

/-- 奇实位用分部积分多产生一次对偶坐标。 -/
theorem fourier_oddGaussian (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      -I * ((y ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  have auxStep2 : ∀ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = (x : ℂ) *
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
    intro x
    rw [mul_assoc, aux4470_expIdentity_303]
  have hI := integrable_oddGaussian y hy b
  have auxStep3 := integrable_realGaussian y hy b
  have auxStep4 := fourier_realGaussian y hy b
  simp_rw [aux4470_expIdentity_303 y b] at auxStep3 auxStep4
  simp_rw [auxStep2] at hI ⊢
  set a : ℂ := ((Real.pi * y : ℝ) : ℂ) with ha
  set c : ℂ := -2 * Real.pi * b * I with hc
  have hd := integral_of_hasDerivAt_of_tendsto (aux4476_hasDerivAtExp a c)
    (by
      have : (fun x : ℝ ↦ (-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) =
          fun x : ℝ ↦ (-2 * a) * ((x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
            c * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) := by
        funext x; ring
      rw [this]
      exact (hI.const_mul _).add (auxStep3.const_mul _))
    (aux4475_tendstoExp y hy b atBot
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp))
    (aux4475_tendstoExp y hy b atTop (tendsto_pow_atTop two_ne_zero))
  have key : ∫ x : ℝ, (-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      (-2 * a) * (∫ x : ℝ, (x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
        c * (∫ x : ℝ, Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI.const_mul _) (auxStep3.const_mul _)]
    congr 1
    funext x
    ring
  rw [key, auxStep4, sub_zero] at hd
  have ha0 : a ≠ 0 := by
    rw [ha]; exact_mod_cast (by positivity : (0 : ℝ) < Real.pi * y).ne'
  have auxStep5 : ∫ x : ℝ, (x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      c / (2 * a) * (((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ))) := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero ha0)]
    linear_combination (-1 : ℂ) * hd
  rw [auxStep5]
  have h3 : y ^ (-(3 : ℝ) / 2) = y ^ (-(1 : ℝ) / 2) * y⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
    norm_num
  rw [h3, ha, hc]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end Goldbach.Dedekind.Completion.Poisson

/- P.M51098 · 3 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory

open scoped RealInnerProductSpace

private lemma aux4479_expIdentity_298 (y : ℝ) (b : ℂ) :
    (fun z : ℂ ↦ exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I)) =
    fun z : ℂ ↦ exp (-((2 * Real.pi * y : ℝ) : ℂ) * ‖z‖ ^ 2 +
      (-4 * Real.pi * I) * ((⟪(starRingEnd ℂ) b, z⟫ : ℝ) : ℂ)) := by
  funext z
  rw [← Complex.exp_add]
  congr 1
  have h : (⟪(starRingEnd ℂ) b, z⟫ : ℝ) = (z * b).re := by
    rw [Complex.inner]; simp [mul_comm]
  rw [h]
  push_cast
  ring

private lemma aux4480_mulPos_12 (y : ℝ) (hy : 0 < y) : 0 < (((2 * Real.pi * y : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]; positivity

/-- 复位按两个实方向分离积分，保留迹中的因子二。 -/
theorem fourier_complexGaussian (y : ℝ) (hy : 0 < y) (b : ℂ) :
    ∫ z : ℂ, exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) =
      (((2 * y)⁻¹ : ℝ) : ℂ) * exp (-((Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ) : ℂ)) := by
  have hf := congrArg (fun g : ℂ → ℂ ↦ ∫ z, g z) (aux4479_expIdentity_298 y b)
  rw [hf, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (aux4480_mulPos_12 y hy),
    Complex.finrank_real_complex]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : ‖(starRingEnd ℂ) b‖ = ‖b‖ := Complex.norm_conj b
  rw [hn]
  norm_num
  congr 1
  · field_simp
  · congr 1
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]

end Goldbach.Dedekind.Completion.Poisson
end FileZeroThetaDefs

section FileZeroPoisson
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 混合空间上的泊松求和

把高斯变换逐位相乘，在单位环面周期化，再用格基换回混合空间。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M35719 · 6 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def aux4642_invFunSupport (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) : ℂ :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

private noncomputable def aux4643_submoduleInProof_34 (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (u : ℂ) : ℂ :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma aux4644_coneEqSum (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    signedGaussian K A y z * exp (-((2 * Real.pi * tracePair K z b : ℝ) : ℂ) * I) =
      (∏ v, aux4642_invFunSupport A y b v (z.1 v)) * ∏ w, aux4643_submoduleInProof_34 y b w (z.2 w) := by
  simp only [aux4642_invFunSupport, aux4643_submoduleInProof_34, signedGaussian, tracePair]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, neg_add, ← Finset.sum_neg_distrib]
  ring

omit [NumberField K] in
private lemma aux4647_integralEqExp (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    ∫ x, aux4642_invFunSupport A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [aux4642_invFunSupport, h, ite_true]
    rw [fourier_oddGaussian (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [aux4642_invFunSupport, h, ite_false, one_mul]
    rw [fourier_realGaussian (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma aux4648_submoduleEqExp (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ∫ u, aux4643_submoduleInProof_34 y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  fourier_complexGaussian (y w.1) (hy _) (b.2 w)

/-- 合并所有实、复位的傅里叶变换。 -/
theorem fourier_signedGaussian (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    traceFourier K (signedGaussian K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        signedGaussian K A (fun v ↦ (y v)⁻¹) b := by
  have auxStep1 : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : traceFourier K (signedGaussian K A y) b =
      (∏ v, ∫ x, aux4642_invFunSupport A y b v x) * ∏ w, ∫ u, aux4643_submoduleInProof_34 y b w u := by
    unfold traceFourier
    simp_rw [aux4644_coneEqSum]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, aux4642_invFunSupport A y b v (x v)) (fun u ↦ ∏ w, aux4643_submoduleInProof_34 y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ aux4642_invFunSupport A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ aux4643_submoduleInProof_34 y b w)] at this
    exact this
  rw [hL]
  simp only [aux4647_integralEqExp A y hy b, aux4648_submoduleEqExp y hy b, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const]
  simp only [signedGaussian]
  rw [← auxStep1, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

end Goldbach.Dedekind.Completion.Poisson

/- P.M81140 · 5 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem aux4430_embeddingIdentity_5 (w : InfinitePlace K) (φ : K →+* ℂ) (h : InfinitePlace.mk φ = w)
    (x : K) : (φ x).re = (w.embedding x).re := by
  subst h
  rcases embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]

private theorem aux4431_traceEqInfinitePlace_2 (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
  have h1 : (((Algebra.trace ℚ K x : ℚ) : ℂ)) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    rw [← this]
    simp
  have h2 : ((Algebra.trace ℚ K x : ℚ) : ℝ) = (∑ σ : K →ₐ[ℚ] ℂ, σ x).re := by
    rw [← h1]
    simp
  rw [h2, Complex.re_sum]
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => (φ x).re)
    (fun σ => (σ x).re) (fun _ => by simp [RingHom.equivRatAlgHom_apply])]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => (φ x).re)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_congr rfl (fun φ hφ => aux4430_embeddingIdentity_5 w φ (Finset.mem_filter.mp hφ).2 x),
    Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

/-- 在域元素的混合嵌入上恢复代数迹。 -/
theorem tracePair_embedding (a b : K) :
    tracePair K (mixedEmbedding K a) (mixedEmbedding K b) = ((Algebra.trace ℚ K (a * b) : ℚ) : ℝ) := by
  rw [aux4431_traceEqInfinitePlace_2, sum_eq_sum_add_sum]
  unfold tracePair
  congr 1
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, mult_isReal, Nat.cast_one,
      one_mul, ← map_mul, ← embedding_of_isReal_apply w.2, Complex.ofReal_re]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex, mult_isComplex, ← map_mul]
    norm_num

/-- 在域元素上恢复带有限个实位坐标的高斯项。 -/
theorem signedGaussian_embedding (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (a : K) :
    signedGaussian K A y (mixedEmbedding K a) = (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
      exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 : ℝ) : ℂ)) := by
  have key : (∑ v : {v : InfinitePlace K // v.IsReal}, y v.1 * (embedding_of_isReal v.2 a) ^ 2 +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * y w.1 * ‖w.1.embedding a‖ ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 := by
    rw [sum_eq_sum_add_sum (fun v : InfinitePlace K => (v.mult : ℝ) * y v * v a ^ 2)]
    congr 1
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [mult_isReal, Nat.cast_one, one_mul, ← norm_embedding_of_isReal v.2 a, Real.norm_eq_abs,
        sq_abs]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mult_isComplex, norm_embedding_eq]
      norm_num
  unfold signedGaussian
  simp only [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
  rw [key]

/-- 将平移格的相位拆成常数和各方向的相位。 -/
theorem tracePair_affine {ι : Type*} [Fintype ι] (x₀ β : mixedSpace K) (t : ι → ℝ)
    (e : ι → mixedSpace K) :
    tracePair K (x₀ + ∑ i, t i • e i) β = tracePair K x₀ β + ∑ i, t i * tracePair K (e i) β := by
  unfold tracePair
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, add_mul,
    Finset.sum_mul, Complex.add_re, Complex.re_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_assoc, Complex.re_ofReal_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (v : {v : InfinitePlace K // v.IsReal}) (i : ι) => t i * ((e i).1 v * β.1 v))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (w : {w : InfinitePlace K // w.IsComplex}) (i : ι) =>
        2 * (t i * ((e i).2 w * β.2 w).re))]
  have : ∀ i w, 2 * (t i * ((e i).2 w * β.2 w).re) = t i * (2 * ((e i).2 w * β.2 w).re) :=
    fun _ _ => by ring
  simp only [this]
  ring

end Goldbach.Dedekind.Completion.Poisson

/- P.M48228 · 7 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory

private lemma aux4722_summableInProof_13 : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm0 : m ≠ 0 := by simpa using hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
  apply inv_anti₀ hpos
  nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]

private lemma aux4723_prodGt_37 {ι : Type*} [Fintype ι] (g : ℤ → ℝ) (hg0 : ∀ m, 0 ≤ g m)
    (hg : Summable g) : Summable fun k : ι → ℤ ↦ ∏ i, g (k i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' m, g m)
    (fun k ↦ Finset.prod_nonneg fun i _ ↦ hg0 _) ?_
  intro u
  calc ∑ k ∈ u, ∏ i, g (k i)
      ≤ ∑ k ∈ Fintype.piFinset (fun i : ι ↦ u.image (fun k ↦ k i)), ∏ i, g (k i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem _ hk
        · intro k _ _
          exact Finset.prod_nonneg fun i _ ↦ hg0 _
    _ = ∏ i : ι, ∑ m ∈ u.image (fun k ↦ k i), g m :=
        by rw [Finset.prod_univ_sum]
    _ ≤ ∏ _i : ι, ∑' m, g m := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.sum_nonneg fun m _ ↦ hg0 m
        · intro i _
          exact hg.sum_le_tsum _ (fun m _ ↦ hg0 m)

private lemma aux4724_powBoundInProof_1750 (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : |x| ≤ R) (m : ℤ) :
    ((1 + |x + m|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  have h1 : |(m : ℝ)| ≤ |x + m| + |x| := by
    have := abs_add_le (x + m) (-x)
    rw [abs_neg] at this
    simpa using this
  have h2 : 1 + |(m : ℝ)| ≤ (1 + R) * (1 + |x + m|) := by
    nlinarith [abs_nonneg (x + m)]
  have h3 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 + |(m : ℝ)|) h2
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h3]

private lemma aux4725_normLeMax_21 {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (C : ℝ)
    (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) (R : ℝ) (hR : 0 ≤ R)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ R) (k : ι → ℤ) :
    ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
  have hp : 0 ≤ ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  calc ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ C * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ := hC _
    _ ≤ max C 0 * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          simp only [Pi.add_apply]
          exact aux4724_powBoundInProof_1750 R hR (t i) (ht i) (k i)

private lemma aux4726_summableMax {ι : Type*} [Fintype ι] (C R : ℝ) :
    Summable fun k : ι → ℤ ↦ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) :=
  (aux4723_prodGt_37 (fun m : ℤ ↦ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun m ↦ by positivity) (aux4722_summableInProof_13.mul_left _)).mul_left _

private lemma aux4727_sumBound_150 {ι : Type*} [Fintype ι] (t₀ t : ι → ℝ)
    (ht : t ∈ Metric.ball t₀ 1) (i : ι) : |t i| ≤ ∑ j, |t₀ j| + 1 := by
  have h1 : |t i - t₀ i| < 1 := by
    have := norm_le_pi_norm (t - t₀) i
    rw [Metric.mem_ball, dist_eq_norm] at ht
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  have h2 : |t₀ i| ≤ ∑ j, |t₀ j| :=
    Finset.single_le_sum (f := fun j ↦ |t₀ j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h3 : |t i| ≤ |t i - t₀ i| + |t₀ i| := by
    have := abs_add_le (t i - t₀ i) (t₀ i)
    simpa using this
  linarith

/-- 将整数格平移和下降至单位环面。 -/
theorem periodize_lattice {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) :
    (∀ t : ι → ℝ, Summable fun k : ι → ℤ ↦ ‖F (t + fun i ↦ (k i : ℝ))‖) ∧
    ∃ P : C(UnitAddTorus ι, ℂ), ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) := by
  classical
  set Q : (ι → ℝ) → ℂ := fun t ↦ ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) with hQ
  have hbound : ∀ t₀ : ι → ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ k : ι → ℤ,
      ‖F (t + fun i ↦ (k i : ℝ))‖ ≤
        max C 0 * ∏ i, ((1 + (∑ j, |t₀ j| + 1)) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) :=
    fun t₀ t ht k ↦ aux4725_normLeMax_21 F C hC _ (by positivity) t (aux4727_sumBound_150 t₀ t ht) k
  have hsum : ∀ t : ι → ℝ, Summable fun k : ι → ℤ ↦ ‖F (t + fun i ↦ (k i : ℝ))‖ := fun t ↦
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (hbound t t (Metric.mem_ball_self one_pos))
      (aux4726_summableMax C _)
  have hcont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hon : ContinuousOn Q (Metric.ball t₀ 1) :=
      continuousOn_tsum (fun k ↦ (hF.comp (continuous_id.add continuous_const)).continuousOn)
        (aux4726_summableMax C _) (fun k t ht ↦ hbound t₀ t ht k)
    exact hon.continuousAt (Metric.ball_mem_nhds t₀ one_pos)
  have hper : ∀ t : ι → ℝ, ∀ m : ι → ℤ, Q (t + fun i ↦ (m i : ℝ)) = Q t := by
    intro t m
    show ∑' k : ι → ℤ, F ((t + fun i ↦ (m i : ℝ)) + fun i ↦ (k i : ℝ)) =
      ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ))
    rw [← (Equiv.addLeft m).tsum_eq (fun k : ι → ℤ ↦ F (t + fun i ↦ (k i : ℝ)))]
    refine tsum_congr fun k ↦ congrArg F ?_
    ext i
    simp [add_assoc]
  let π : C(ι → ℝ, UnitAddTorus ι) :=
    ⟨fun t i ↦ (t i : UnitAddCircle), continuous_pi fun i ↦
      continuous_quotient_mk'.comp (continuous_apply i)⟩
  have hπ : Topology.IsQuotientMap π :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hfac : Function.FactorsThrough (⟨Q, hcont⟩ : C(ι → ℝ, ℂ)) π := by
    intro a b hab
    have hm : ∀ i, ∃ n : ℤ, b i = a i + n := by
      intro i
      have h := congrFun hab i
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
      exact ⟨n, by simp at hn; linarith⟩
    choose m hm using hm
    have hb : b = a + fun i ↦ (m i : ℝ) := by
      ext i
      simp [hm i]
    show Q a = Q b
    rw [hb, hper]
  refine ⟨hsum, hπ.lift ⟨Q, hcont⟩ hfac, fun t ↦ ?_⟩
  exact DFunLike.congr_fun (hπ.lift_comp ⟨Q, hcont⟩ hfac) t

end Goldbach.Dedekind.Completion.Poisson

/- P.M89254 · 3 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory

private lemma aux4752_iocIffAdd (k : ℤ) (x : ℝ) :
    x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ↔ ⌈x⌉ = k + 1 := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

private lemma aux4753_iocMembership_7 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E)
    (hg : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let box : (ι → ℤ) → Set (ι → ℝ) := fun k ↦ {x | ∀ i, x i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}
  have hm : ∀ k, MeasurableSet (box k) := by
    intro k
    have : box k = Set.univ.pi fun i ↦ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
      ext x; simp [box]
    rw [this]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc
  have hd : Pairwise (Function.onFun Disjoint box) := by
    intro k k' hkk'
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hkk'
    funext i
    have h1 := (aux4752_iocIffAdd (k i) (x i)).1 (hx i)
    have h2 := (aux4752_iocIffAdd (k' i) (x i)).1 (hx' i)
    omega
  have hU : (⋃ k, box k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
    rw [aux4752_iocIffAdd]
    ring
  have H := hasSum_integral_iUnion hm hd hg.integrableOn
  rw [hU, Measure.restrict_univ] at H
  convert H using 2 with k
  have hpre : (fun x : ι → ℝ ↦ x + fun i ↦ (k i : ℝ)) ⁻¹' box k =
      {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp only [box, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply]
    constructor
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume (fun i ↦ (k i : ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (fun i ↦ (k i : ℝ))).measurableEmbedding g (box k)

/-- 周期化的傅里叶系数等于原函数在整数频率的变换。 -/
theorem fourier_periodization {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) (P : UnitAddTorus ι → ℂ)
    (hP : ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)))
    (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff P n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
  classical
  set G : (ι → ℝ) → ℂ := fun u ↦ F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)
    with auxStep1
  have auxStep2 : Continuous G := by
    simp only [auxStep1]
    fun_prop
  have auxStep3 : ∀ u, ‖G u‖ = ‖F u‖ := by
    intro u
    simp only [auxStep1]
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have h1 : Integrable (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num [Module.finrank_self])
    refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have auxStep4 : Integrable (fun t : ι → ℝ ↦ ∏ i, ((1 + |t i|) ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun _ t ↦ ((1 + |t|) ^ 2)⁻¹) (fun _ ↦ h1)
  have hFi : Integrable F :=
    (auxStep4.const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ hC)
  have auxStep5 : Integrable G :=
    hFi.norm.mono' auxStep2.aestronglyMeasurable (ae_of_all _ fun u ↦ (auxStep3 u).le)
  have hper : ∀ (u : ι → ℝ) (k : ι → ℤ),
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I) =
        exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    intro u k
    have : (-((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I) =
        -((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I +
          ((-(∑ i, n i * k i) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      push_cast
      ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hchar : ∀ x : ι → ℝ, UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) =
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * x i : ℝ) : ℂ) * I) := by
    intro x
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint : ∀ x : ι → ℝ, UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) •
      P (fun i ↦ (x i : UnitAddCircle)) = ∑' k : ι → ℤ, G (x + fun i ↦ (k i : ℝ)) := by
    intro x
    rw [hP, hchar, smul_eq_mul, ← tsum_mul_left]
    congr 1
    funext k
    simp only [auxStep1]
    rw [hper]
    ring
  rw [UnitAddTorus.mFourierCoeff_eq_integral P n 0]
  simp only [Pi.zero_apply, zero_add]
  refine (integral_congr_ae (ae_of_all _ hint)).trans ?_
  rw [← integral_tsum_of_summable_integral_norm]
  · exact (aux4753_iocMembership_7 G auxStep5).tsum_eq
  · intro k
    exact (auxStep5.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
  · exact (aux4753_iocMembership_7 (fun u ↦ ‖G u‖) auxStep5.norm).summable

end Goldbach.Dedekind.Completion.Poisson

/- P.M97677 · 1 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory

/-- 在环面上由绝对收敛的傅里叶级数得到求和公式。 -/
theorem poisson_unitLattice {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (hs : Summable fun n : ι → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I))
    (t : ι → ℝ) :
    ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) =
      ∑' n : ι → ℤ, (∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)) *
        exp (((2 * Real.pi * ∑ i, (n i : ℝ) * t i : ℝ) : ℂ) * I) := by
  obtain ⟨-, P, hP⟩ := periodize_lattice F hF C hC
  have hc : ∀ n, UnitAddTorus.mFourierCoeff (⇑P) n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) :=
    fourier_periodization F hF C hC P hP
  have hsum : Summable (UnitAddTorus.mFourierCoeff (⇑P)) := by
    rw [show UnitAddTorus.mFourierCoeff (⇑P) = _ from funext hc]
    exact hs
  have hx := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    (fun i ↦ (t i : UnitAddCircle))
  rw [hP] at hx
  rw [← hx.tsum_eq]
  congr 1
  funext n
  rw [hc n, smul_eq_mul]
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Goldbach.Dedekind.Completion.Poisson

/- P.M41402 · 7 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open Complex MeasureTheory

private lemma aux4691_normBoundInProof_188 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ι → ℝ, ‖t‖ ≤ K * ‖φ t‖ := by
  let e := (LinearEquiv.ofInjective φ hφ).toContinuousLinearEquiv
  let inv : LinearMap.range φ →L[ℝ] (ι → ℝ) := e.symm
  refine ⟨‖inv‖, inv.opNorm_nonneg, fun t ↦ ?_⟩
  have h1 : e.symm (e t) = t := e.symm_apply_apply t
  have h2 : ‖(e t : E)‖ = ‖φ t‖ := by
    simp [e, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofInjective_apply]
  calc ‖t‖ = ‖e.symm (e t)‖ := by rw [h1]
    _ ≤ ‖(e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ))‖ * ‖e t‖ :=
        (e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ)).le_opNorm (e t)
    _ = ‖(e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ))‖ * ‖φ t‖ := by
        rw [← h2]; rfl

private lemma aux4692_powBoundInProof_1022 (a b c : ℝ) (hc : 0 < c) : 2 * a * b - c * b ^ 2 ≤ a ^ 2 / c := by
  rw [le_div_iff₀ hc]
  nlinarith [sq_nonneg (a - c * b)]

private lemma aux4693_prodLeExp {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ∏ i, (1 + |t i|) ^ 2 ≤ Real.exp (2 * (Fintype.card ι : ℝ) * ‖t‖) := by
  calc ∏ i, (1 + |t i|) ^ 2 ≤ ∏ _i : ι, Real.exp (2 * ‖t‖) := by
        apply Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
        intro i _
        have hi : |t i| ≤ ‖t‖ := by
          have := norm_le_pi_norm t i
          rwa [Real.norm_eq_abs] at this
        calc (1 + |t i|) ^ 2 ≤ Real.exp (|t i|) ^ 2 := by
              gcongr
              linarith [Real.add_one_le_exp (|t i|)]
          _ = Real.exp (2 * |t i|) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (2 * ‖t‖) := by gcongr
    _ = Real.exp (2 * (Fintype.card ι : ℝ) * ‖t‖) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ]; ring_nf

/-- 仿射变换后用各坐标可积的有理函数控制高斯尾。 -/
theorem translatedGaussian_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) (x₀ : E) (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C' : ℝ, ∀ t : ι → ℝ, ‖g (x₀ + φ t)‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
  obtain ⟨K, hK, auxStep1⟩ := aux4691_normBoundInProof_188 φ hφ
  set n : ℝ := (Fintype.card ι : ℝ)
  set B : ℝ := (n * K) ^ 2 / c + 2 * n * K * ‖x₀‖
  refine ⟨max C 0 * Real.exp B, fun t ↦ ?_⟩
  set y := x₀ + φ t
  have hP : 0 < ∏ i, (1 + |t i|) ^ 2 := Finset.prod_pos (fun i _ ↦ by positivity)
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hP]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hφt : ‖φ t‖ ≤ ‖y‖ + ‖x₀‖ := by
    have : φ t = y - x₀ := by simp [y]
    rw [this]; exact norm_sub_le _ _
  have auxStep2 : Real.exp (-c * ‖y‖ ^ 2) * ∏ i, (1 + |t i|) ^ 2 ≤ Real.exp B := by
    calc Real.exp (-c * ‖y‖ ^ 2) * ∏ i, (1 + |t i|) ^ 2
        ≤ Real.exp (-c * ‖y‖ ^ 2) * Real.exp (2 * n * ‖t‖) := by
          gcongr; exact aux4693_prodLeExp t
      _ = Real.exp (2 * n * ‖t‖ - c * ‖y‖ ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B := by
          apply Real.exp_le_exp.mpr
          have h1 : 2 * n * ‖t‖ ≤ 2 * (n * K) * ‖y‖ + 2 * n * K * ‖x₀‖ := by
            have := auxStep1 t
            have h2 : 2 * n * ‖t‖ ≤ 2 * n * (K * ‖φ t‖) := by gcongr
            have h3 : 2 * n * (K * ‖φ t‖) ≤ 2 * n * (K * (‖y‖ + ‖x₀‖)) := by gcongr
            nlinarith
          have h4 := aux4692_powBoundInProof_1022 (n * K) ‖y‖ c hc
          simp only [B]; linarith
  calc ‖g y‖ * ∏ i, (1 + |t i|) ^ 2 ≤ (max C 0 * Real.exp (-c * ‖y‖ ^ 2)) * ∏ i, (1 + |t i|) ^ 2 := by
        gcongr
        exact (hg y).trans (by gcongr; exact le_max_left _ _)
    _ = max C 0 * (Real.exp (-c * ‖y‖ ^ 2) * ∏ i, (1 + |t i|) ^ 2) := by ring
    _ ≤ max C 0 * Real.exp B := by gcongr

private lemma aux4695_summableGtPow_7 :
    Summable fun k : ℤ ↦ ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have hN : Summable fun n : ℕ ↦ ((1 + |((n : ℤ) : ℝ)|) ^ 2)⁻¹ := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr fun n ↦ ?_
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    field_simp
    ring
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hN, hN.congr fun n ↦ ?_⟩
  push_cast
  rw [abs_neg]

private lemma aux4696_prodGt_28 {ι : Type*} [Fintype ι] (f : ℤ → ℝ) (auxStep3 : 0 ≤ f)
    (hf : Summable f) : Summable fun k : ι → ℤ ↦ ∏ i, f (k i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' m, f m) (fun k ↦ Finset.prod_nonneg
    (fun i _ ↦ auxStep3 _)) fun s ↦ ?_
  let T : ι → Finset ℤ := fun i ↦ s.image (fun k ↦ k i)
  have hsub : s ⊆ Fintype.piFinset T := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hk
  calc ∑ k ∈ s, ∏ i, f (k i) ≤ ∑ k ∈ Fintype.piFinset T, ∏ i, f (k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ ↦ Finset.prod_nonneg (fun i _ ↦ auxStep3 _))
    _ = ∏ i, ∑ m ∈ T i, f m := (Finset.prod_univ_sum T (fun _ m ↦ f m)).symm
    _ ≤ ∏ _i : ι, ∑' m, f m := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg (fun m _ ↦ auxStep3 m)
        · intro i _; exact hf.sum_le_tsum _ (fun m _ ↦ auxStep3 m)

/-- 平移格点上的高斯界给出绝对可和性。 -/
theorem summable_latticeGaussian {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) (x₀ : E) (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    Summable fun k : ι → ℤ ↦ ‖g (x₀ + φ (fun i ↦ (k i : ℝ)))‖ := by
  classical
  obtain ⟨C', hC'⟩ := translatedGaussian_bound φ hφ C c hc x₀ g hg
  have hs := (aux4696_prodGt_28 (ι := ι) (fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun m ↦ by positivity) aux4695_summableGtPow_7).mul_left C'
  exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ hC' _) hs

end Goldbach.Dedekind.Completion.Poisson

/- P.M27044 · 1 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 700000 in
/-- 从单位格回到给定基底并引入余体积的倒数。 -/
theorem poisson_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ) (hg : Integrable g)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, tracePair K (e i) β = k i) :
    ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (((2 * Real.pi * tracePair K x₀ β : ℝ) : ℂ) * I) * traceFourier K g β := by
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  have auxStep1 : ∀ t, φ t = ∑ i, t i • e i := fun t => e.equivFun_symm_apply t
  have hvol : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  have auxStep2 : (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change φ (Pi.single i 1) = e i
    rw [auxStep1]
    simp [Pi.single_apply]
  have auxStep3 : Measure.map φ volume = e.addHaar := by
    rw [hvol, Module.Basis.map_addHaar, auxStep2]
  set c := volume (ZSpan.fundamentalDomain e) with hc
  have hc0 : c ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero e
  have auxStep4 : c ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne
  have huniq : (volume : Measure (mixedSpace K)) = c • e.addHaar := by
    rw [hc, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume),
      Module.Basis.addHaar_def, ← Module.Basis.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique volume e.parallelepiped
  have h3 : Measure.map φ volume = c⁻¹ • (volume : Measure (mixedSpace K)) := by
    rw [auxStep3, huniq, smul_smul, ENNReal.inv_mul_cancel hc0 auxStep4, one_smul]
  let G : mixedSpace K → ℂ := fun w =>
    g w * exp (-((2 * Real.pi * (tracePair K w β - tracePair K x₀ β) : ℝ) : ℂ) * I)
  have auxStep5 : ∀ t : ι → ℝ,
      tracePair K (x₀ + ∑ i, t i • e i) β - tracePair K x₀ β = ∑ i, (k i : ℝ) * t i := by
    intro t
    rw [tracePair_affine, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [hβ i, mul_comm]
  have h1 : ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ∫ t : ι → ℝ, G (x₀ + φ t) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [G, auxStep1, auxStep5]
  have h2 : ∫ t : ι → ℝ, G (x₀ + φ t) = ∫ z, G (x₀ + z) ∂(Measure.map φ volume) :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv (fun z => G (x₀ + z))).symm
  have hG : ∫ w, G w = exp (((2 * Real.pi * tracePair K x₀ β : ℝ) : ℂ) * I) * traceFourier K g β := by
    rw [traceFourier, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [G]
    rw [mul_left_comm, ← Complex.exp_add]
    apply congrArg (fun z => g w * Complex.exp z)
    push_cast
    ring
  rw [h1, h2, h3, integral_smul_measure, integral_add_left_eq_self (fun z => G z) x₀, hG,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]

end Goldbach.Dedekind.Completion.Poisson
end FileZeroPoisson

section FileZeroTraceDual
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 对偶格、单位基本域与反射

通过迹对偶基确定求和格。对单位平移取平均，将泊松公式化成单变量反射。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M36336 · 1 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 用迹对偶基标记对偶格。 -/
theorem traceDual_basis (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ Goldbach.Dedekind.Completion.traceDualSet (M : Set K) ↔
      ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
        x = ∑ j, (k j : ℚ) • (basisOfFractionalIdeal K (Units.mk0 M hM)).traceDual j := by
  set I := Units.mk0 M hM with hI
  set b := basisOfFractionalIdeal K I with hb
  have hIM : ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) = (M : Set K) := by simp [hI]
  have auxStep1 : ∀ i, b i ∈ (M : Set K) := fun i => by
    rw [← hIM, ← mem_span_basisOfFractionalIdeal]
    exact Submodule.subset_span ⟨i, rfl⟩
  constructor
  · intro hx
    have hint : ∀ j, ∃ z : ℤ, b.traceDual.repr x j = z := by
      intro j
      obtain ⟨z, hz⟩ := hx (b j) (auxStep1 j)
      refine ⟨z, ?_⟩
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm, hz]
    choose k hk using hint
    refine ⟨k, ?_⟩
    conv_lhs => rw [← b.traceDual.sum_repr x]
    simp [hk]
  · rintro ⟨k, rfl⟩ a ha
    rw [← hIM, ← mem_span_basisOfFractionalIdeal] at ha
    obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ha
    refine ⟨∑ i, m i * k i, ?_⟩
    simp only [← Int.cast_smul_eq_zsmul ℚ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    simp only [← hb, Module.Basis.trace_mul_traceDual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    rfl

end Goldbach.Dedekind.Completion.Poisson

/- P.M67648 · 11 项 -/
namespace Goldbach.Dedekind.Completion.Poisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4707_integrableInProof_12 (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem aux4709_conjIdentityEqZero_2 (y : mixedSpace K) : tracePair K 0 y = 0 := by
  simp [tracePair]

private theorem aux4710_injectiveInProof_160 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def aux4711_equivOfBijective_9 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ aux4710_injectiveInProof_160 v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem aux4712_sumIdentity_772 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((aux4711_equivOfBijective_9 v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem aux4713_basisOfFractionalIdealIdentity_2 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem aux4714_mixedEmbeddingIdentity_5 {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem aux4715_traceIdentity_64 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def aux4716_mixedSpaceInProof_7 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

omit [NumberField K] in
private theorem aux4717_mixedSpaceEqSum {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    aux4716_mixedSpaceInProof_7 w t = ∑ j, t j • w j := rfl

set_option maxHeartbeats 1000000 in
/-- 对分式理想及其平移应用求和公式。 -/
theorem poisson_fractionalIdeal (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (auxStep1 : ∀ z, ‖traceFourier K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : Goldbach.Dedekind.Completion.traceDualSet (M : Set K) ↦ traceFourier K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : Goldbach.Dedekind.Completion.traceDualSet (M : Set K), traceFourier K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with auxStep2
  set auxStep3 := basisOfFractionalIdeal K J with auxStep4
  set e := fractionalIdealLatticeBasis K J with he
  set cd := auxStep3.traceDual with hcd
  have auxStep5 : ∀ i, e i = mixedEmbedding K (auxStep3 i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set auxStep6 := aux4711_equivOfBijective_9 auxStep3 (M : Set K) (aux4713_basisOfFractionalIdealIdentity_2 M hM) with auxStep7
  set auxStep8 := aux4711_equivOfBijective_9 cd (Goldbach.Dedekind.Completion.traceDualSet (M : Set K)) (traceDual_basis M hM)
    with auxStep9
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with auxStep10
  set ψ := aux4716_mixedSpaceInProof_7 (fun j ↦ mixedEmbedding K (cd j)) with auxStep11
  have auxStep12 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [auxStep11, aux4717_mixedSpaceEqSum, auxStep10, aux4714_mixedEmbeddingIdentity_5]
  have auxStep13 : ∀ t i, tracePair K (ψ t) (e i) = t i := by
    intro t i
    have h := tracePair_affine (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, aux4709_conjIdentityEqZero_2, zero_add] at h
    rw [auxStep11, aux4717_mixedSpaceEqSum, h]
    simp only [auxStep5, tracePair_embedding, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have auxStep14 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← auxStep13 t i, ← auxStep13 t' i, h]
  have auxStep15 : ∀ k i, tracePair K (e i) (β k) = k i := by
    intro k i
    rw [auxStep5, auxStep10, tracePair_embedding, hcd, aux4715_traceIdentity_64]
    simp
  have hgi : Integrable g := aux4707_integrableInProof_12 g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with auxStep16
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := translatedGaussian_bound e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have auxStep17 : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [auxStep16, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := summable_latticeGaussian e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [auxStep16, Module.Basis.equivFun_symm_apply] using this
  have auxStep18 : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖traceFourier K g (β k)‖ := by
    have := summable_latticeGaussian ψ auxStep14 C c hc 0 (traceFourier K g) auxStep1
    simp only [zero_add, auxStep12] at this
    exact this
  set auxStep19 : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with auxStep20
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (auxStep19 : ℂ)⁻¹ * exp (((2 * Real.pi * tracePair K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          traceFourier K g (β n) := by
    intro n
    exact poisson_basis e g hgi (mixedEmbedding K r) (β n) n (auxStep15 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (auxStep18.mul_left ‖(auxStep19 : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := poisson_unitLattice F hFc C' auxStep17 hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have auxStep21 : ∀ k, g (mixedEmbedding K (r + (auxStep6 k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [auxStep7, aux4712_sumIdentity_772, map_add, aux4714_mixedEmbeddingIdentity_5, auxStep16]
    simp only [auxStep5]
  have hvol : auxStep19 = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← auxStep6.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, auxStep21] using hsF
  · rw [← auxStep8.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, auxStep9, aux4712_sumIdentity_772, auxStep10] using auxStep18
  · rw [← auxStep6.tsum_eq, ← auxStep8.tsum_eq]
    simp only [auxStep21]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [auxStep10, tracePair_embedding]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end Goldbach.Dedekind.Completion.Poisson

/- P.M21366 · 4 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4412_normLeExp_44 {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have auxStep1 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) auxStep1
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma aux4413_summableInProof_11 {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma aux4414_zLatticeEqFractionalIdeal (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have auxStep2 : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have auxStep3 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have auxStep4 : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at auxStep4 ⊢
  field_simp

set_option maxHeartbeats 1000000 in
/-- 按剩余类加权求和，把 theta 变换到迹对偶格。 -/
theorem theta_inversion (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (auxStep5 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    weightedTheta (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        weightedTheta (traceDualSet (M : Set K))
          (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have auxStep6 : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      weightedTheta S u A y' = ∑' a : S, u a * Poisson.signedGaussian K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold weightedTheta
    refine tsum_congr fun a ↦ ?_
    rw [Poisson.signedGaussian_embedding, mul_assoc]
  rw [auxStep6, auxStep6]
  set auxStep7 : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with auxStep8
  set auxStep9 : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with auxStep10
  obtain ⟨hfin, hnorm⟩ := Poisson.normByIndex Λ M hΛ hM auxStep5
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with auxStep11
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := Poisson.signedGaussian K A y with hg
  set g' := Poisson.signedGaussian K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, Poisson.traceFourier K g b = κ * g' b := fun b ↦ Poisson.fourier_signedGaussian A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := Poisson.signedGaussian_bound A y hy
  obtain ⟨auxStep12, c2, auxStep13, h2⟩ := Poisson.signedGaussian_bound A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖Poisson.traceFourier K g z‖ ≤ (‖κ‖ * auxStep12) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 auxStep13
  have hgd := aux4412_normLeExp_44 g C1 c1 (max C1 (‖κ‖ * auxStep12)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have auxStep14 := aux4412_normLeExp_44 (Poisson.traceFourier K g) (‖κ‖ * auxStep12) c2 (max C1 (‖κ‖ * auxStep12)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    Poisson.poisson_fractionalIdeal N hN g (Poisson.continuous_signedGaussian A y) _ _ hc hgd auxStep14 r
  let auxStep15 : auxStep7 ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let auxStep16 : auxStep9 ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have auxStep17 : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    aux4413_summableInProof_11 _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : auxStep7 ↦ w a * g (mixedEmbedding K a) := by
    have := (auxStep15.summable_iff).2 auxStep17
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : auxStep7, w a * g (mixedEmbedding K a) :=
    (auxStep15.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have auxStep18 : auxStep9 ≤ auxStep7 := fun x hx ↦ auxStep5 hx
  have hC := Poisson.sumOverCosets auxStep7 auxStep9 auxStep18 hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set auxStep19 : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with auxStep20
  have hinner : ∀ r : auxStep7 ⧸ auxStep9.addSubgroupOf auxStep7,
      ∑' m : auxStep9, w (((Quotient.out r : auxStep7) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : auxStep7) : K) + m)) =
        ∑' b : traceDualSet (M : Set K), w ((Quotient.out r : auxStep7) : K) * auxStep19⁻¹ *
          (Poisson.traceFourier K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : auxStep7) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : auxStep7) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : auxStep9, w ((Quotient.out r : auxStep7) : K) *
            g (mixedEmbedding K (((Quotient.out r : auxStep7) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : auxStep7) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : auxStep7) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (auxStep7 ⧸ auxStep9.addSubgroupOf auxStep7) := Fintype.ofFinite _
  have auxStep21 : ∀ r ∈ (Finset.univ : Finset (auxStep7 ⧸ auxStep9.addSubgroupOf auxStep7)),
      Summable fun b : traceDualSet (M : Set K) ↦ w ((Quotient.out r : auxStep7) : K) * auxStep19⁻¹ *
          (Poisson.traceFourier K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : auxStep7) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (aux4413_summableInProof_11 (fun b : traceDualSet (M : Set K) ↦ Poisson.traceFourier K g (mixedEmbedding K b))
      (fun b : traceDualSet (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : auxStep7) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum auxStep21]
  have key : auxStep19⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (auxStep7 ⧸ auxStep9.addSubgroupOf auxStep7) : ℕ) : ℂ)⁻¹ := by
    rw [auxStep20, hκ]
    exact aux4414_zLatticeEqFractionalIdeal Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold residueTransform
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : auxStep7) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : auxStep7) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end Completion

end Goldbach.Dedekind

/- P.M47694 · 7 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4589_multIdentity (y : logSpace K) {v : InfinitePlace K} (h : v ≠ w₀) :
    logScale y v = 2 * y ⟨v, h⟩ / v.mult := by
  unfold logScale
  rw [dite_eq_right h]

open scoped Classical in
private theorem aux4590_infinitePlaceIdentity_29 (y : logSpace K) :
    logScale y w₀ = -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w := by
  unfold logScale
  exact dite_eq_left rfl

/-- 去掉一个坐标后恢复的加权和为零。 -/
theorem logScale_sum (y : logSpace K) : ∑ v : InfinitePlace K, (v.mult : ℝ) * logScale y v = 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, aux4590_infinitePlaceIdentity_29]
  have hw : ∀ w : {w : InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * logScale y w.1 = 2 * y w := by
    intro w
    rw [aux4589_multIdentity y w.2]
    have hm : (w.1.mult : ℝ) ≠ 0 := mult_coe_ne_zero
    field_simp
  rw [Finset.sum_congr rfl (fun w _ => hw w), ← Finset.mul_sum]
  have h0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp
  ring

/-- 对数坐标取负对应伸缩取逆。 -/
theorem logScale_neg (y : logSpace K) (v : InfinitePlace K) : logScale (-y) v = -logScale y v := by
  by_cases h : v = w₀
  · subst h
    simp only [aux4590_infinitePlaceIdentity_29, Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  · simp only [aux4589_multIdentity _ h, Pi.neg_apply]
    ring

/-- 单位平移对每个伸缩因子的影响。 -/
theorem logScale_translate (y : logSpace K) (ε : (𝓞 K)ˣ) (v : InfinitePlace K) :
    logScale (y + logEmbedding K (Additive.ofMul ε)) v = logScale y v + 2 * Real.log (v (ε : K)) := by
  by_cases h : v = w₀
  · subst h
    have hs := sum_logEmbedding_component ε
    have h0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
    simp only [aux4590_infinitePlaceIdentity_29, Pi.add_apply, Finset.sum_add_distrib]
    rw [hs]
    field_simp
    ring
  · have hm : (v.mult : ℝ) ≠ 0 := mult_coe_ne_zero
    simp only [aux4589_multIdentity _ h, Pi.add_apply, logEmbedding_component]
    field_simp

open scoped Classical in
/-- 单个对数坐标连续。 -/
theorem continuous_logScale (v : InfinitePlace K) : Continuous fun y : logSpace K ↦ logScale y v := by
  by_cases h : v = w₀
  · subst h
    have he : (fun y : logSpace K ↦ logScale y w₀) =
        fun y ↦ -(2 / ((w₀ : InfinitePlace K).mult : ℝ)) * ∑ w, y w := funext fun y ↦ aux4590_infinitePlaceIdentity_29 y
    rw [he]
    exact continuous_const.mul (continuous_finsetSum _ fun w _ ↦ continuous_apply w)
  · have he : (fun y : logSpace K ↦ logScale y v) = fun y ↦ 2 * y ⟨v, h⟩ / (v.mult : ℝ) :=
      funext fun y ↦ aux4589_multIdentity y h
    rw [he]
    exact (continuous_const.mul (continuous_apply _)).div_const _

/-- 基本域上全部对数坐标一致有界。 -/
theorem logScale_bounded : ∃ R : ℝ, ∀ y ∈ unitDomain K, ∀ v, |logScale y v| ≤ R := by
  classical
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1
    (ZSpan.fundamentalDomain_isBounded ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))
  refine ⟨2 * (Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * |r|, fun y hy v ↦ ?_⟩
  have hy' : ‖y‖ ≤ r := hr y hy
  have hc : ∀ w, |y w| ≤ |r| := fun w ↦
    (Real.norm_eq_abs (y w) ▸ norm_le_pi_norm y w).trans (hy'.trans (le_abs_self r))
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hcard : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} := Nat.cast_nonneg _
  by_cases h : v = w₀
  · subst h
    have hm : (1 : ℝ) ≤ (w₀ : InfinitePlace K).mult := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr mult_ne_zero
    have hpos : (0 : ℝ) < 2 / (w₀ : InfinitePlace K).mult := by positivity
    have h2 : 2 / ((w₀ : InfinitePlace K).mult : ℝ) ≤ 2 := div_le_self (by norm_num) hm
    have hS : |∑ w, y w| ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} * |r| := by
      calc |∑ w, y w| ≤ ∑ w, |y w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w : {w : InfinitePlace K // w ≠ w₀}, |r| := Finset.sum_le_sum fun w _ ↦ hc w
        _ = Fintype.card {w : InfinitePlace K // w ≠ w₀} * |r| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [aux4590_infinitePlaceIdentity_29, abs_mul, abs_neg, abs_of_pos hpos]
    have hS0 : 0 ≤ |∑ w, y w| := abs_nonneg _
    nlinarith
  · have hm : (1 : ℝ) ≤ v.mult := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr mult_ne_zero
    rw [aux4589_multIdentity y h, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith : (0 : ℝ) < v.mult)]
    have h1 : 2 * |y ⟨v, h⟩| / v.mult ≤ 2 * |y ⟨v, h⟩| :=
      div_le_self (by positivity) hm
    have h3 := hc ⟨v, h⟩
    nlinarith

end Completion

end Goldbach.Dedekind

/- P.M64632 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 将加权级数写为各格点贡献的和。 -/
theorem weightedTheta_terms (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : weightedTheta S w A Y = ∑' a : S, w a * thetaTerm A (a : K) Y := by
  unfold weightedTheta thetaTerm
  exact tsum_congr fun a => by ring

set_option maxHeartbeats 600000 in
/-- 单位平移等价于格点乘以单位并校正符号。 -/
theorem thetaTerm_translate (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    oddScale A y * thetaTerm A ((ε : K) * a) (fun v ↦ t * placeScale y v) =
      signWeight A ((ε : 𝓞 K) : K) * (oddScale A (y + logEmbedding K (Additive.ofMul ε)) *
        thetaTerm A a (fun v ↦ t * placeScale (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, placeScale (y + logEmbedding K (Additive.ofMul ε)) v =
      placeScale y v * v (ε : K) ^ 2 := by
    intro v
    unfold placeScale
    rw [logScale_translate, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : oddScale A (y + logEmbedding K (Additive.ofMul ε)) =
      oddScale A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold oddScale
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [logScale_translate, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have auxStep1 : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      signWeight A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold signWeight
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold realSign
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have auxStep2 : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have auxStep3 : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * placeScale y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * placeScale (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold thetaTerm
  rw [auxStep3, auxStep2, auxStep1, hU]
  ring

/-- 变换求和指标得到单位格周期性。 -/
theorem weightedTheta_periodic (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    oddScale A (y + logEmbedding K (Additive.ofMul ε)) *
        weightedTheta (S : Set K) w A (fun v ↦ t * placeScale (y + logEmbedding K (Additive.ofMul ε)) v) =
      oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [weightedTheta_terms, weightedTheta_terms,
    ← e.tsum_eq (fun a => w a * thetaTerm A (a : K) (fun v ↦ t * placeScale y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = oddScale A y * (w ((ε : K) * a) * thetaTerm A ((ε : K) * a) _)
  rw [mul_left_comm (oddScale A y), thetaTerm_translate, ← mul_assoc (w _) (signWeight _ _),
    hunit ε a a.2]
  ring

end Completion

end Goldbach.Dedekind

/- P.M67164 · 9 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 迹对偶仍由非零分式理想给出。 -/
theorem dual_isFractionalIdeal (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) :
    ∃ M' : FractionalIdeal (𝓞 K)⁰ K, M' ≠ 0 ∧ (M' : Set K) = traceDualSet (M : Set K) := by
  classical
  refine ⟨FractionalIdeal.dual ℤ ℚ M, FractionalIdeal.dual_ne_zero ℤ ℚ hM, ?_⟩
  ext x
  simp only [SetLike.mem_coe, FractionalIdeal.mem_dual hM, traceDualSet, Set.mem_ofPred_eq,
    Algebra.traceForm_apply, RingHom.mem_range, eq_comm (a := (algebraMap ℤ ℚ _))]
  refine forall₂_congr fun a _ ↦ ?_
  simp [mul_comm x a, eq_comm]

private lemma aux4675_expEqOne_40 (t : ℚ) : ‖exp (2 * Real.pi * I * ((t : ℚ) : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * I * ((t : ℚ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

omit [NumberField K] in
private lemma aux4676_mulEqOne_38 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    signWeight A x * signWeight A x = 1 := by
  unfold signWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  unfold realSign
  split_ifs <;> norm_num

private def aux4677_toAddSubgroupInProof (Λ : Submodule (𝓞 K) K) (u : 𝓞 K) : Λ.toAddSubgroup →+ Λ.toAddSubgroup where
  toFun x := ⟨(u : K) * x, by simpa [Algebra.smul_def] using Λ.smul_mem u x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private def aux4678_toAddSubgroupAddSubgroupOf (Λ M : Submodule (𝓞 K) K) (u : 𝓞 K) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) →+
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
  QuotientAddGroup.map _ _ (aux4677_toAddSubgroupInProof Λ u) (by
    intro x hx
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at hx ⊢
    simpa [aux4677_toAddSubgroupInProof, Algebra.smul_def] using M.smul_mem u hx)

private def aux4681_toAddSubgroupAddSubgroupOf_2 (Λ M : Submodule (𝓞 K) K) (ε : (𝓞 K)ˣ) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) ≃
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) where
  toFun := aux4678_toAddSubgroupAddSubgroupOf Λ M ε
  invFun := aux4678_toAddSubgroupAddSubgroupOf Λ M ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp only [aux4678_toAddSubgroupAddSubgroupOf, QuotientAddGroup.map_mk]
      congr 1
      ext
      simp [aux4677_toAddSubgroupInProof]
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp only [aux4678_toAddSubgroupAddSubgroupOf, QuotientAddGroup.map_mk]
      congr 1
      ext
      simp [aux4677_toAddSubgroupInProof]

private lemma aux4682_expIdentity_173 (Λ M : Submodule (𝓞 K) K) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (b : K) (hb : b ∈ traceDualSet (M : Set K))
    (x y : Λ.toAddSubgroup)
    (h : (x : Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) = y) :
    w (y : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((y : K) * b) : ℚ) : ℂ)) =
      w (x : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((x : K) * b) : ℚ) : ℂ)) := by
  have hm : ((y : K) - x) ∈ M := by
    have h' := (QuotientAddGroup.eq).1 h
    rw [AddSubgroup.mem_addSubgroupOf] at h'
    simpa [neg_add_eq_sub] using h'
  obtain ⟨z, hz⟩ := hb _ hm
  have hy : (y : K) = x + ((y : K) - x) := by ring
  have hx : (x : K) ∈ Λ := x.2
  have auxStep3 : exp (2 * Real.pi * I * ((z : ℤ) : ℂ)) = 1 := by
    rw [show 2 * Real.pi * I * ((z : ℤ) : ℂ) = (z : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [hy, hper _ hx _ hm, add_mul, map_add, hz]
  push_cast
  rw [mul_add, Complex.exp_add, auxStep3, mul_one]

/-- 有限和给出对偶权的一致界。 -/
theorem residueTransform_bounded (Λ M : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (b : K) :
    ‖residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  unfold residueTransform
  rcases finite_or_infinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := Fintype.ofFinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, norm_mul, norm_inv, Complex.norm_natCast]
    have hc : (0 : ℝ) < Fintype.card ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup) := by
      exact_mod_cast Fintype.card_pos
    calc _ ≤ (Fintype.card ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
            (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
              (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℝ)⁻¹ * ∑ _r, B := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [norm_mul, aux4675_expEqOne_40, mul_one]
          exact hw _
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  · simp [Nat.card_eq_zero_of_infinite, hB]

/-- 对偶权的单位变换律。 -/
theorem residueTransform_units (Λ M : FractionalIdeal (𝓞 K)⁰ K) (_hM : M ≠ 0) (_hsub : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = w a)
    (ε : (𝓞 K)ˣ) (b : K) (hb : b ∈ traceDualSet (M : Set K)) :
    residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
        ((ε : K) * b) * signWeight A ((ε : 𝓞 K) : K) =
      residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b := by
  classical
  unfold residueTransform
  rcases finite_or_infinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := Fintype.ofFinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    simp only [finsum_eq_sum_of_fintype]
    conv_rhs => rw [← (aux4681_toAddSubgroupAddSubgroupOf_2 (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) ε).sum_comp]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h : ((aux4677_toAddSubgroupInProof (Λ : Submodule (𝓞 K) K) (ε : 𝓞 K) (Quotient.out r) :
        (Λ : Submodule (𝓞 K) K).toAddSubgroup) :
          (Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
            (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
              (Λ : Submodule (𝓞 K) K).toAddSubgroup) =
        (Quotient.out (aux4681_toAddSubgroupAddSubgroupOf_2 (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) ε r) :
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) := by
      rw [QuotientAddGroup.out_eq']
      conv_rhs => rw [← QuotientAddGroup.out_eq' r]
      rfl
    rw [aux4682_expIdentity_173 (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) w hper b hb _ _ h]
    have hs := aux4676_mulEqOne_38 A ((ε : 𝓞 K) : K)
    have hw' : w (((ε : 𝓞 K) : K) * ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K)) =
        w ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K) * signWeight A ((ε : 𝓞 K) : K) := by
      rw [← hunit ε ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K), mul_assoc, hs,
        mul_one]
    simp only [aux4677_toAddSubgroupInProof, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hw', show ∀ c x : K, c * x * b = x * (c * b) from fun c x ↦ by ring]
    ring
  · simp [Nat.card_eq_zero_of_infinite]

end Completion

end Goldbach.Dedekind

/- P.M87284 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4417_expEqFinrankCard (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (logScale y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * placeScale y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * placeScale y v.1)⁻¹) =
      t ^ reflectionWeight K A * ∏ v ∈ A, Real.exp (logScale (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * placeScale y v = Real.exp (logScale y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, placeScale]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, logScale_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (logScale y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (logScale y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * logScale y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * logScale y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [logScale_sum, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(logScale y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, logScale y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -logScale y v.1 / 2 = -(∑ v ∈ A, logScale y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, reflectionWeight]
  ring

private lemma aux4418_polyEqCard (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (auxStep1 : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    oddScale A y * weightedTheta (Λ : Set K) w A (fun v ↦ 1 / t * placeScale y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ reflectionWeight K A : ℝ) : ℂ)) *
        (oddScale A (-y) * weightedTheta (traceDualSet (M : Set K))
          (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * placeScale (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * placeScale y v := fun v ↦ by unfold placeScale; positivity
  have hinv : (fun v ↦ (1 / t * placeScale y v)⁻¹) = fun v ↦ t * placeScale (-y) v := by
    funext v
    simp only [placeScale, logScale_neg, Real.exp_neg]
    field_simp
  rw [theta_inversion Λ M hΛ hM auxStep1 A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (aux4417_expEqFinrankCard A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold oddScale
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * weightedTheta (traceDualSet (M : Set K))
          (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * placeScale (-y) v)) * hs

set_option maxHeartbeats 600000 in
/-- 在基本域上积分并交换原格和对偶格。 -/
theorem average_inversion (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (auxStep1 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    thetaAverage (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ reflectionWeight K A : ℝ) : ℂ)) *
        thetaAverage (traceDualSet (M : Set K)) (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, auxStep2⟩ := dual_isFractionalIdeal M hM
  set ŵ := residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with auxStep3
  have auxStep4 : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ residueTransform_units Λ M hM auxStep1 A w hper hunit ε a (by rw [← auxStep2]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    oddScale A y * weightedTheta (traceDualSet (M : Set K)) ŵ A (fun v ↦ t * placeScale y v) with hh
  have auxStep5 : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← auxStep2]
    exact weightedTheta_periodic M' ŵ A auxStep4 t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (unitDomain K)
      (volume : Measure (logSpace K)) := by
    unfold unitDomain
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' unitDomain K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : thetaAverage (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ reflectionWeight K A : ℝ) : ℂ)) *
        ∫ y in unitDomain K, h (-y) := by
    unfold thetaAverage
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact aux4418_polyEqCard Λ M hΛ hM auxStep1 A w B hper hw t ht y
  have hneg : ∫ y in unitDomain K, h (-y) = ∫ y in Neg.neg ⁻¹' unitDomain K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (unitDomain K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' unitDomain K, h y = ∫ y in unitDomain K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact auxStep5 x ε
  rw [key, hneg, hfd]
  rfl

end Completion

end Goldbach.Dedekind
end FileZeroTraceDual
