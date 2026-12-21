import Conjectures.Goldbach.AlreadZetaCompositumC4.Block005
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Ideal.Int
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PrimesSelect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PeriodRelationsFrobenius
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block004

section FileQWPositive
/-!
# 仅需两条非负三角轮廓的素数平移估计

原作 Alpöge、匿名合作者与 Claude，Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
对照 P.M04716 的 target 和 P.M45704 的 w417772。把单一嵌套投影
分别乘以余弦、正弦，加一后逐项非负。两个相位的相关相加消去高频项。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory
open Goldbach.Compositum.Continuation
open scoped Classical

section Group
variable {G : Type} [Group G] [Fintype G]

theorem uniform_range (H : Subgroup G) (x : G) :
    0 ≤ uniform H x ∧ uniform H x ≤ 1 := by
  have hp : (1 : ℝ) ≤ Nat.card H := by
    exact_mod_cast (show 1 ≤ Nat.card H from Nat.card_pos)
  unfold uniform
  split
  · exact ⟨by positivity, inv_le_one_of_one_le₀ hp⟩
  · norm_num

theorem test_range (H J : Subgroup G) (x : G) : |test H J x| ≤ 1 := by
  have h := uniform_range H x
  have k := uniform_range J x
  rw [abs_le]
  change -1 ≤ uniform H x - uniform J x ∧ uniform H x - uniform J x ≤ 1
  constructor <;> linarith

theorem test_zero (H J : Subgroup G) : ∑ y, test H J y = 0 := by
  simp only [test, Pi.sub_apply, Finset.sum_sub_distrib, uniform_sum, sub_self]

/-- 两条非负测量函数使用同一个实向量。 -/
def plusCos (f : G → ℝ) (a : ℝ) (y : G) := 1 + f y * Real.cos a
def plusSin (f : G → ℝ) (a : ℝ) (y : G) := 1 + f y * Real.sin a

theorem shift_pos {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 ≤ 1 + x*y := by
  have h : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans (by norm_num)
  linarith [(abs_le.mp h).1]

/-- 单个群元对应的两个相关。 -/
def twoPhase (f : G → ℝ) (g : G) (a b : ℝ) : ℝ :=
  ∑ y, (plusCos f a y * plusCos f b (g*y) + plusSin f a y * plusSin f b (g*y))

theorem twoPhase_pos (H J : Subgroup G) (g : G) (a b : ℝ) :
    0 ≤ twoPhase (test H J) g a b := by
  refine Finset.sum_nonneg fun y _ => add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_)
  · exact shift_pos (test_range H J y) (Real.abs_cos_le_one a)
  · exact shift_pos (test_range H J (g*y)) (Real.abs_cos_le_one b)
  · exact shift_pos (test_range H J y) (Real.abs_sin_le_one a)
  · exact shift_pos (test_range H J (g*y)) (Real.abs_sin_le_one b)

theorem twoPhase_eq (f : G → ℝ) (hf : ∑ y, f y = 0) (g : G) (a b : ℝ) :
    twoPhase f g a b = 2 * (Nat.card G : ℝ) + Real.cos (b-a) * corr f f g := by
  have hsum : ∑ y, f (g*y) = 0 :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ f (fun _ => rfl)).trans hf
  have he (y : G) : plusCos f a y * plusCos f b (g*y) + plusSin f a y * plusSin f b (g*y) =
      2 + (Real.cos a + Real.sin a) * f y + (Real.cos b + Real.sin b) * f (g*y) +
        Real.cos (b-a) * (f (g*y)*f y) := by
    unfold plusCos plusSin
    rw [Real.cos_sub]
    ring
  simp only [twoPhase, he, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, corr]
  ring

/-- 计入所有共轭后的常数背景的倍率。 -/
def scale (G : Type) [Fintype G] : ℝ := 2 * (Nat.card G : ℝ)^2

def translated (H J : Subgroup G) (g : G) (a b : ℝ) : ℝ :=
  ∑ x, twoPhase (test H J) (x⁻¹*g*x) a b

theorem translated_pos (H J : Subgroup G) (g : G) (a b : ℝ) :
    0 ≤ translated H J g a b :=
  Finset.sum_nonneg fun _ _ => twoPhase_pos H J _ a b

theorem translated_eq (H J : Subgroup G) (g : G) (a b : ℝ) :
    translated H J g a b = scale G + Real.cos (b-a) *
      (∑ x, corr (test H J) (test H J) (x⁻¹*g*x)) := by
  simp only [translated, twoPhase_eq _ (test_zero H J), Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, scale,
    Nat.card_eq_fintype_card]
  ring

/-- 延迟相关与显式矩阵的逐元素相等，允许上下端点随极限移出。 -/
theorem translated_limit (H J : Subgroup G) (g : G) (γ d : ℝ) (N : ℕ) (w : ℕ → ℝ) :
    Tendsto (fun T => ∫ x in (0 : ℝ)..T,
      profile N w x * profile N w (x+d) * translated H J g (γ*x) (γ*(x+d)))
      atTop (𝓝 (lag N w d * translated H J g 0 (γ*d))) := by
  have he (x : ℝ) : translated H J g (γ*x) (γ*(x+d)) = translated H J g 0 (γ*d) := by
    rw [translated_eq, translated_eq, show γ*(x+d)-γ*x = γ*d by ring, sub_zero]
  simp_rw [he, intervalIntegral.integral_mul_const]
  exact (profile_limit N w d).mul_const _

end Group

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 沿 C3 选定的全体局部 Frobenius 对求实平均。 -/
def localMean (i : PrimeIndex) (f : Gal(M/ℚ) → ℝ) : ℝ :=
  let S := (InfinitePlaceIsDedekindDomainTheory.asIdealIsMaximal (L := M) i.1 (i.2+1)).toFinset
  (∑ x ∈ S, f x.2) / (S.card : ℝ)

theorem localMean_cast (i : PrimeIndex) (f : Gal(M/ℚ) → ℝ) :
    idealGalNcard (fun g => (f g : ℂ)) i.1 (i.2+1) = (localMean i f : ℂ) := by
  have hf := InfinitePlaceIsDedekindDomainTheory.asIdealIsMaximal (L := M) i.1 (i.2+1)
  unfold idealGalNcard localMean
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Set.ncard_eq_toFinset_card _ hf]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem localMean_affine (i : PrimeIndex) (f : Gal(M/ℚ) → ℝ) (a b : ℝ) :
    localMean i (fun g => a + b * f g) = a + b * localMean i f := by
  have ho : localMean i (fun _ : Gal(M/ℚ) => 1) = 1 := by
    apply Complex.ofReal_injective
    rw [← localMean_cast]
    simp only [Complex.ofReal_one]
    exact galEqOne_2 _ _
  have he : localMean i (fun g => a + b * f g) =
      a * localMean i (fun _ : Gal(M/ℚ) => 1) + b * localMean i f := by
    simp only [localMean, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he, ho, mul_one]

/-- 纯实、非负的单个素数幂权，已经含有 log Nv 与半幂衰减。 -/
def positiveWeight (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (i : PrimeIndex) : ℝ :=
  Real.log (Ideal.absNorm i.1.asIdeal) * Real.exp (-(length i)/2) *
    localMean i (fun g => translated H J g 0 (γ * length i))

theorem positiveWeight_nonneg (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (i : PrimeIndex) :
    0 ≤ positiveWeight H J γ i := by
  have hp : (1 : ℝ) ≤ Ideal.absNorm i.1.asIdeal := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (EulerProduct.idealBound_36 i.1))
  apply mul_nonneg (mul_nonneg (Real.log_nonneg hp) (Real.exp_pos _).le)
  unfold localMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => translated_pos H J _ _ _) (by positivity)

theorem positiveWeight_eq {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J)
    {ρ : ℂ} (hρ : ρ.re = 1/2) (i : PrimeIndex) :
    positiveWeight H J ρ.im i = scale Gal(M/ℚ) *
      localWeight (fun _ : Gal(M/ℚ) => 1) (1/2) i + localWeight (pair H J) ρ i := by
  let f := fun g => ∑ x, corr (test H J) (test H J) (x⁻¹*g*x)
  have he : pair H J = fun g => (f g : ℂ) := funext (pair_eq_corr h)
  have ht : (fun g => translated H J g 0 (ρ.im * length i)) =
      fun g => scale Gal(M/ℚ) + Real.cos (ρ.im * length i) * f g := by
    funext g
    rw [translated_eq, sub_zero]
  unfold positiveWeight
  rw [ht, localMean_affine, localWeight_eq, localWeight_eq, galEqOne_2, one_mul,
    he, localMean_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_re, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, hρ, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, zero_mul, mul_zero, sub_zero, add_zero,
    zero_add, zero_div, neg_zero, Real.cos_zero, neg_mul, Real.cos_neg]
  rw [show -((1/2 : ℝ) * length i) = -(length i)/2 by ring]
  ring

end Goldbach.Quotient.Window
end

/-!
# 窗口只保留素数一次幂

背景和诱导差分别扣除自己的二次层。常数群分量在中心必扣除 1/2。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries Finset
open Goldbach.Compositum.Continuation
open scoped Classical

/-- 只假定残差趋零也能从二次估计恢复整数比较。
允许先丢掉任意多个有界阶数的坏项。 -/
theorem compare_of_convergent {u : ℕ → ℝ} {a b : ℕ}
    (ht : Tendsto u atTop (𝓝 ((a : ℝ)-b))) (hd : DiagonalBound u) : a ≤ b := by
  by_contra hn
  have hab : b+1 ≤ a := by omega
  have hab' : (b : ℝ)+1 ≤ a := by exact_mod_cast hab
  obtain ⟨c,C,hc,hq⟩ := hd
  let r := 1/2+c
  have hrc : c < r/2 := by dsimp [r]; linarith
  have hr : r < (a : ℝ) - b := by dsimp [r]; linarith
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hr))
  let e := fun i => max 0 (r - u i)
  have hs : Summable e := by
    apply summable_of_ne_finset_zero (s := range K)
    intro i hi
    have hu : r < u i := hK i (not_lt.mp (mt mem_range.mpr hi))
    exact max_eq_left (sub_nonpos.mpr hu.le)
  let E := ∑' i, e i
  obtain ⟨N,w,hw,hw',hM,hupper⟩ := hq (max 0 ((E+C)/(r/2-c)))
  have hp : 0 < mass N w := (le_max_left _ _).trans_lt hM
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hrc)).mp ((le_max_right _ _).trans_lt hM)
  have hlo : energy N w (fun _ => r) ≤ energy N w (u+e) := by
    apply energy_mono hw
    intro i
    dsimp [e]
    linarith [le_max_right (0 : ℝ) (r-u i)]
  rw [energy_const, energy_add] at hlo
  have he : energy N w e ≤ mass N w * E := energy_le hw hw' (fun _ => le_max_left _ _) hs
  linarith [mul_lt_mul_of_pos_right hlarge hp]

/-- 第 n 列只用到 0 到 n 的输入。 -/
theorem response_mono_prefix {u v : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, u i ≤ v i)
    (m n : ℕ) (hn : n < N) : response u m n ≤ response v m n := by
  have he {a b : ℕ → ℝ} (h' : ∀ i < N, a i ≤ b i) (j : ℕ) (hj : j < N) :
      smooth a j ≤ smooth b j := by
    induction j with
    | zero => exact div_le_div_of_nonneg_right (h' 0 hj) (by norm_num : (0 : ℝ) ≤ 2)
    | succ j ih =>
      exact div_le_div_of_nonneg_right (add_le_add (h' _ hj) (ih (by omega))) (by norm_num : (0 : ℝ) ≤ 2)
  induction m generalizing n with
  | zero => exact he h n hn
  | succ m ih => exact he ih n hn

theorem energy_mono_prefix {u v w : ℕ → ℝ} {N : ℕ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i < N, u i ≤ v i) : energy N w u ≤ energy N w v :=
  sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (response_mono_prefix h m n (mem_range.mp hn)) (hw n)) (hw m)

theorem energy_finset {ι : Type} (s : Finset ι) (v : ι → ℕ → ℝ) (N : ℕ) (w : ℕ → ℝ) :
    energy N w (fun k => ∑ i ∈ s, v i k) = ∑ i ∈ s, energy N w (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [energy, response_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    change energy N w (v i + (fun k => ∑ j ∈ s, v j k)) = _
    rw [energy_add, ih]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 有理数域常数群分量的一次层相对显式主项的偏差趋于 −1/2。 -/
theorem rational_first (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (hl : Location) :
    Tendsto (fun n => (layer 0 (fun _ : Gal(M/ℚ) => 1) (1/2) n).re - peak n)
      atTop (𝓝 (-(1/2 : ℝ))) := by
  let χ := fun _ : Gal(M/ℚ) => (1 : ℂ)
  have hρ : (1/2 : ℂ).re = 1/2 := by norm_num
  let D := primeData χ hρ
  obtain ⟨Z,hd,he,hz⟩ := hl ℚ
  have hZ : Regularizes ℚ Z := ⟨hd,he⟩
  have hdbl := twice_permuted_limit M hZ hρ
    (right_of_location hz (2 * (1/2)) (by norm_num))
  rw [trivial_induced, show poleMass (1/2) = 1 by norm_num [poleMass]] at hdbl
  have hsq : Tendsto (layer 1 χ (1/2)) atTop (𝓝 (1/2 : ℂ)) := by
    have he' := (hdbl.const_mul (1/2 : ℂ)).congr' (layer_one_eventually χ (1/2)).symm
    simpa using he'
  have htail := D.band_error.tendsto_atTop_zero
  have hhigh := (high_error χ hρ).tendsto_atTop_zero
  have hsum := (((Complex.continuous_re.tendsto _).comp ((htail.add hhigh).add hsq)).add
    (peak_error M hl).tendsto_atTop_zero).neg
  have hu : Tendsto (fun n =>
      -((D.moment n - D.band n + (primeWindow χ (1/2) n - twoWindow χ (1/2) n) +
        layer 1 χ (1/2) n).re + (peak n - (D.moment n).re))) atTop (𝓝 (-(1/2 : ℝ))) := by
    simpa only [zero_add, add_zero, Complex.div_ofNat_re, Complex.one_re,
      Function.comp_def] using hsum
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  simp only [D, band_eq_primeWindow, split_two, Complex.add_re, Complex.sub_re, χ]
  ring

/-- 确定阶数的一次素数集合。 -/
def firstSet (k : ℕ) := (indices k).filter (fun i => i.2 = 0)

/-- 一次算术上界只需这个有限并。所有对数长度都不超过 64 N。 -/
def primeSet (N : ℕ) := (range N).biUnion firstSet

theorem primeSet_support {N : ℕ} {i : PrimeIndex} (hi : i ∈ primeSet N) :
    i.2 = 0 ∧ length i ≤ 64 * (N : ℝ) := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  obtain ⟨h,h0⟩ := mem_filter.mp hi
  exact ⟨h0, ((mem_indices _ _).mp h).2.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hk)) (by norm_num))⟩

def positiveColumn (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ firstSet k, positiveWeight H J γ i * pulse k (length i)

/-- 最终需要估计的非负有限和。 -/
def positiveSum (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ primeSet N, positiveWeight H J γ i * lag N w (length i)

theorem positiveColumn_bound (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (N : ℕ) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    energy N w (positiveColumn H J γ) ≤ positiveSum H J γ N w := by
  let f := fun i k => positiveWeight H J γ i * pulse k (length i)
  have h (k : ℕ) (hk : k < N) : positiveColumn H J γ k ≤ ∑ i ∈ primeSet N, f i k := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact fun i hi => mem_biUnion.mpr ⟨k,mem_range.mpr hk,hi⟩
    · intro i _ _
      have hn := length_nonneg i
      exact mul_nonneg (positiveWeight_nonneg H J γ i) (by unfold pulse; positivity)
  have hm := energy_mono_prefix hw h
  rw [energy_finset] at hm
  simpa only [f, energy_scale, lag, positiveSum] using hm

end Goldbach.Quotient.Window
end

/-!
# 正轮廓上界的最终接口

单个有限和的右边只含显式指数矩、有限群常数和轮廓质量。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries Finset
open Goldbach.Compositum.Continuation
open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem firstColumn_eq (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) (k : ℕ) :
    (layer 0 χ ρ k).re = ∑ i ∈ firstSet k, localWeight χ ρ i * pulse k (length i) := by
  unfold layer firstSet
  rw [Complex.re_sum]
  exact sum_congr rfl fun i _ => term_eq_local χ hρ k i

theorem positiveColumn_eq {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J)
    {ρ : ℂ} (hρ : ρ.re = 1/2) (k : ℕ) :
    positiveColumn H J ρ.im k =
      scale Gal(M/ℚ) * (layer 0 (fun _ : Gal(M/ℚ) => 1) (1/2) k).re +
      (layer 0 (pair H J) ρ k).re := by
  rw [firstColumn_eq _ (show (1/2 : ℂ).re = 1/2 by norm_num), firstColumn_eq _ hρ]
  unfold positiveColumn
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [positiveWeight_eq h hρ]
  ring

/-- 双重平方修正，第一项来自常数分量，第二项只在 γ=0 才可能非零。 -/
def correction (H J : Subgroup Gal(M/ℚ)) (ρ : ℂ) :=
  scale Gal(M/ℚ) / 2 + squareBias H J ρ

def adjusted (H J : Subgroup Gal(M/ℚ)) (ρ : ℂ) (k : ℕ) :=
  positiveColumn H J ρ.im k - scale Gal(M/ℚ) * peak k + correction H J ρ

theorem adjusted_limit (hl : Location) {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J)
    {ρ : ℂ} (hρ : ρ.re = 1/2) {a : ℝ} (ht : Tendsto (primeGap H J ρ) atTop (𝓝 a)) :
    Tendsto (adjusted H J ρ) atTop (𝓝 a) := by
  have hz := ((rational_first M hl).const_mul (scale Gal(M/ℚ))).add
    (tendsto_const_nhds (x := scale Gal(M/ℚ) / 2))
  rw [show scale Gal(M/ℚ) * (-(1/2 : ℝ)) + scale Gal(M/ℚ) / 2 = 0 by ring] at hz
  have hu := hz.add ht
  rw [zero_add] at hu
  refine hu.congr' (Eventually.of_forall fun k => ?_)
  dsimp only [adjusted, correction]
  rw [positiveColumn_eq h hρ, gap_eq h]
  ring

/-- 待证的上游算术输入。只测试相邻的嵌套子群、两条非负轮廓、一次幂。
没有复解析延拓、零阶、任意群函数、统一的高度界或最小可用窗长。
S 是系数总质量，允许任意固定的线性误差和严格小于半单位的二次误差。 -/
def PositiveEdges : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (H J : Subgroup Gal(L/ℚ)),
    H ⋖ J → ∀ ρ : ℂ, ρ.re = 1/2 → ∃ b C : ℝ, b < 1/2 ∧ ∀ R : ℝ,
    ∃ (N : ℕ) (w : ℕ → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ R < mass N w ∧
      positiveSum H J ρ.im N w ≤ scale Gal(L/ℚ) * energy N w peak +
        (b - correction H J ρ / 2) * mass N w ^ 2 + C * mass N w

theorem adjusted_bound (hb : PositiveEdges) {H J : Subgroup Gal(M/ℚ)} (h : H ⋖ J)
    {ρ : ℂ} (hρ : ρ.re = 1/2) : DiagonalBound (adjusted H J ρ) := by
  obtain ⟨b,C,hb,hq⟩ := hb M H J h ρ hρ
  refine ⟨b,C,hb,fun R => ?_⟩
  obtain ⟨N,w,h0,h1,hM,hup⟩ := hq R
  refine ⟨N,w,h0,h1,hM,?_⟩
  have he : adjusted H J ρ =
      (positiveColumn H J ρ.im + (fun i => -scale Gal(M/ℚ) * peak i)) +
        (fun _ => correction H J ρ) := by
    funext i
    simp [adjusted, sub_eq_add_neg]
  rw [he, energy_add, energy_add, energy_scale, energy_const]
  linarith [positiveColumn_bound H J ρ.im N h0]

theorem edges_of_positive (hl : Location) (hb : PositiveEdges) : PrimeEdges := by
  intro L _ _ _ H J h ρ hρ
  obtain ⟨d, hd⟩ := fixed_orders L hl hρ
  have ht := hd H J h.le
  have hc := compare_of_convergent (adjusted_limit hl h.le hρ ht) (adjusted_bound hb h hρ)
  have hc' : (d J : ℝ) ≤ (d H : ℝ) := by exact_mod_cast hc
  refine ⟨1/2,by norm_num,?_⟩
  exact (ht.eventually (gt_mem_nhds (show (d J : ℝ) - (d H : ℝ) < 1/2 by linarith))).frequently.mono
    fun _ hu => le_of_lt hu

/-- 此路线只将有限、非负的平移上界留给算术部分。 -/
theorem quotient_of_positive {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (hl : Location) (hb : PositiveEdges) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  quotient_of_prime_edges hx hy hl (edges_of_positive hl hb)

end Goldbach.Quotient.Window
end
end FileQWPositive

section FileQWProduct
/-!
# 原卷质量乘积与单边主项的精确差

对照 P.M45704 的 w917169 和 v296260。原作 Alpöge、匿名合作者与 Claude。
Copyright 2026 Levent Alpöge。可读版 Copyright 2026 Andrew V. Sutherland。
Apache-2.0。下面的泊松轮廓、递推和误差估计独立推导。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open MeasureTheory Finset Filter Topology NumberField ArtinLSeries
open Goldbach.Compositum.Continuation
open scoped Classical

/-- 反向延迟的几何矩。 -/
def back (k : ℕ) : ℝ := (2/3 : ℝ)^(k+1)

theorem response_product (m n : ℕ) :
    response peak m n + response back n m = back m * peak n := by
  have hz (u : ℕ → ℝ) (j : ℕ) : response u 0 (j+1) =
      (u (j+1) + response u 0 j)/2 := by rfl
  have hs (u : ℕ → ℝ) (j : ℕ) : response u (j+1) 0 = response u j 0 /2 := by rfl
  have hh (u : ℕ → ℝ) (i j : ℕ) : response u (i+1) (j+1) =
      (response u i (j+1) + response u (i+1) j)/2 := by rfl
  have hp (j : ℕ) : peak (j+1) = peak j * 2 := by unfold peak; rw [pow_succ _ (j+1)]
  have hq (j : ℕ) : back (j+1) = back j * (2/3) := by unfold back; rw [pow_succ _ (j+1)]
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => norm_num [response, smooth, peak, back]
    | succ n ih =>
      rw [hz, hs, hp]
      norm_num [back] at ih ⊢
      linarith
  | succ m hm =>
    induction n with
    | zero =>
      rw [hs, hz, hq]
      have he := hm 0
      norm_num [peak] at he ⊢
      linarith
    | succ n ih =>
      rw [hh peak m n, hh back n m, hq, hp]
      have he := hm (n+1)
      rw [hp] at he
      rw [hq] at ih
      linarith

def columnMass (N : ℕ) (w u : ℕ → ℝ) := ∑ m ∈ range N, w m * u m

theorem energy_product (N : ℕ) (w : ℕ → ℝ) :
    energy N w peak + energy N w back = columnMass N w back * columnMass N w peak := by
  have he : energy N w back =
      ∑ m ∈ range N, ∑ n ∈ range N, w n * (w m * response back n m) := by
    unfold energy
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  unfold energy columnMass
  rw [sum_mul]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  linear_combination w m * w n * response_product m n

theorem back_sum : HasSum back 2 := by
  have h := (hasSum_geometric_of_lt_one (r := (2/3 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (2/3 : ℝ)
  norm_num at h
  unfold back
  simpa only [pow_succ] using h

/-- 将单边主项替换为因子乘积的损失不超过 2S。 -/
theorem product_error (N : ℕ) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    columnMass N w back * columnMass N w peak ≤ energy N w peak + mass N w * 2 := by
  rw [← energy_product]
  have he := energy_le (N := N) hw hw' (show ∀ i, 0 ≤ back i by intro i; unfold back; positivity)
    back_sum.summable
  rw [back_sum.tsum_eq] at he
  exact add_le_add le_rfl he

/-- 轮廓的两个指数加权积分。 -/
def tilt (N : ℕ) (w : ℕ → ℝ) (b : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, profile N w t * Real.exp (b*t)

theorem pulse_tilt (m : ℕ) {b : ℝ} (hb : b < 1) :
    (∫ t : ℝ in Set.Ioi 0, pulse m t * Real.exp (b*t)) = (1/(1-b))^(m+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (m : ℝ)+1) (by positivity) (sub_pos.mpr hb)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial,
    show (m : ℝ)+1 = ((m+1 : ℕ) : ℝ) by simp] at h
  simp only [Real.rpow_natCast] at h
  have he (t : ℝ) : pulse m t * Real.exp (b*t) =
      (t ^ m * Real.exp (-((1-b)*t))) / m.factorial := by
    rw [show -((1-b)*t) = -t + b*t by ring, Real.exp_add]
    unfold pulse
    ring
  simp_rw [he]
  rw [integral_div, h]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem tilt_eq (N : ℕ) (w : ℕ → ℝ) {b : ℝ} (hb : b < 1) :
    tilt N w b = columnMass N w (fun m => (1/(1-b))^(m+1)) := by
  have hi (m : ℕ) : IntegrableOn (fun t => pulse m t * Real.exp (b*t))
      (Set.Ioi (0 : ℝ)) := by
    by_contra hn
    have h := pulse_tilt m hb
    rw [integral_undef hn] at h
    have := sub_pos.mpr hb
    exact (ne_of_gt (by positivity : 0 < (1/(1-b))^(m+1))) h.symm
  have hw (m : ℕ) : IntegrableOn (fun t => w m * (pulse m t * Real.exp (b*t)))
      (Set.Ioi (0 : ℝ)) := (hi m).const_mul _
  unfold tilt columnMass profile
  simp only [sum_mul, mul_assoc]
  rw [integral_finsetSum (range N) (fun m _ => hw m)]
  exact sum_congr rfl fun m _ => by rw [integral_const_mul, pulse_tilt m hb]

theorem tilt_pair (N : ℕ) (w : ℕ → ℝ) :
    tilt N w (-(1/2)) * tilt N w (1/2) = energy N w peak + energy N w back := by
  rw [tilt_eq _ _ (by norm_num), tilt_eq _ _ (by norm_num), energy_product,
    show (1 : ℝ)/(1 - -(1/2)) = 2/3 by norm_num,
    show (1 : ℝ)/(1-1/2) = 2 by norm_num]
  rfl

end Goldbach.Quotient.Window
end

/-!
# 一族具体的可选轮廓

w_m=1/(m+1)。总质量发散，但对角代价只有一次质量。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open MeasureTheory Finset Filter Topology NumberField ArtinLSeries
open Goldbach.Compositum.Continuation

theorem pulse_sum_le_one (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ range N, pulse i x) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hx N) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, sum_mul] at h
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => by unfold pulse; ring)) h

theorem taper_size (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ profile N taper x ∧ profile N taper x ≤ 1 ∧ x * profile N taper x ≤ 1 := by
  refine ⟨profile_nonneg (fun i => (taper_bounds i).1) _ hx, ?_, ?_⟩
  · exact (sum_le_sum fun i _ => mul_le_of_le_one_left (by unfold pulse; positivity)
      (taper_bounds i).2).trans (pulse_sum_le_one N hx)
  · have h := pulse_sum_le_one (N+1) hx
    rw [sum_range_succ'] at h
    have h0 : 0 ≤ pulse 0 x := by unfold pulse; positivity
    have he (i : ℕ) : x * (taper i * pulse i x) = pulse (i+1) x := by
      unfold taper pulse
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp <;> ring
    unfold profile
    rw [Finset.mul_sum]
    simp_rw [he]
    linarith

/-- 对角代价逐点由两倍质量密度控制。 -/
theorem taper_diagonal (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+x) * profile N taper x ^ 2 ≤ 2 * profile N taper x := by
  obtain ⟨h,h1,h2⟩ := taper_size N hx
  have he : (1+x) * profile N taper x ≤ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right he h]

theorem tilt_zero (N : ℕ) (w : ℕ → ℝ) :
    (∫ t : ℝ in Set.Ioi 0, profile N w t) = mass N w := by
  simpa [tilt, columnMass, mass] using tilt_eq N w (b := 0) (by norm_num)

theorem diagonal_integral (N : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, (1+t) * profile N taper t ^ 2) ≤ 2 * mass N taper := by
  have hi (m : ℕ) : IntegrableOn (fun t => taper m * pulse m t) (Set.Ioi (0 : ℝ)) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    have h := pulse_tilt m (b := 0) (by norm_num)
    simp at h
    rw [h]
    norm_num
  have hF : IntegrableOn (profile N taper) (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum (range N) fun m _ => hi m
  have h2 : IntegrableOn (fun t => 2 * profile N taper t) (Set.Ioi (0 : ℝ)) := hF.const_mul _
  have hu : (fun t : ℝ => (1+t) * profile N taper t ^ 2) ≤ᵐ[volume.restrict (Set.Ioi 0)]
      (fun t => 2 * profile N taper t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => taper_diagonal N (le_of_lt ht)
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] (fun t : ℝ => (1+t) * profile N taper t ^ 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (add_nonneg zero_le_one (le_of_lt ht)) (sq_nonneg _)
  have he := integral_mono_of_nonneg hp h2 hu
  rw [integral_const_mul, tilt_zero] at he
  exact he

end Goldbach.Quotient.Window
end

noncomputable section
namespace Goldbach.Quotient.Window
open MeasureTheory Filter Topology NumberField ArtinLSeries
open Goldbach.Compositum.Continuation

/-- 充分的上游算术估计。轮廓和权固定在一个显式族上。
右端只有乘积主项、已知平方修正、少于半单位的误差和对角代价。 -/
def ProductEdges : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (H J : Subgroup Gal(L/ℚ)),
    H ⋖ J → ∀ ρ : ℂ, ρ.re = 1/2 → ∃ b C : ℝ, b < 1/2 ∧ 0 ≤ C ∧
    ∃ᶠ N in atTop, positiveSum H J ρ.im N taper ≤
      scale Gal(L/ℚ) * (tilt N taper (-(1/2)) * tilt N taper (1/2)) +
      (b - correction H J ρ / 2) * mass N taper ^ 2 +
      C * (∫ t : ℝ in Set.Ioi 0, (1+t) * profile N taper t ^ 2)

theorem positive_of_products (hb : ProductEdges) : PositiveEdges := by
  intro L _ _ _ H J h ρ hρ
  obtain ⟨b,C,hb,hC,hfreq⟩ := hb L H J h ρ hρ
  refine ⟨b,2 * scale Gal(L/ℚ) + 2*C,hb,fun R => ?_⟩
  obtain ⟨N,hu,hM⟩ := (hfreq.and_eventually (taper_mass.eventually (eventually_gt_atTop R))).exists
  have h0 : ∀ i, 0 ≤ taper i := fun i => (taper_bounds i).1
  have h1 : ∀ i, taper i ≤ 1 := fun i => (taper_bounds i).2
  refine ⟨N,taper,h0,h1,hM,?_⟩
  rw [tilt_pair, energy_product] at hu
  have hp : 0 ≤ scale Gal(L/ℚ) := by unfold scale; positivity
  linarith [mul_le_mul_of_nonneg_left (product_error N h0 h1) hp,
    mul_le_mul_of_nonneg_left (diagonal_integral N) hC]

theorem quotient_of_products {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (hl : Location) (hb : ProductEdges) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  quotient_of_positive hx hy hl (positive_of_products hb)

end Goldbach.Quotient.Window
end

/-!
# 有限例外素位

与原卷 M45704 的固定下界 K₀ 相容，并可同时排除不能区分剩余域作用的素位。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Finset Filter NumberField ArtinLSeries IsDedekindDomain
open Goldbach.Compositum.Continuation
open scoped Classical

/-- 非负滞后相关至多为轮廓总质量，逐延迟成立。 -/
theorem lag_range (N : ℕ) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lag N w x ∧ lag N w x ≤ mass N w := by
  have hp (i : ℕ) : 0 ≤ pulse i x := by unfold pulse; positivity
  unfold lag energy mass
  constructor
  · exact sum_nonneg fun m _ => mul_nonneg (hw m)
      (sum_nonneg fun n _ => mul_nonneg (hw n) (response_pos hp m n))
  · refine sum_le_sum fun m _ => mul_le_of_le_one_right (hw m) ?_
    refine le_trans ?_ ((response_le hp m N).trans (pulse_sum_le_one N hx))
    exact sum_le_sum fun n _ => mul_le_of_le_one_left (response_pos hp m n) (hw' n)

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 可以指定任意有限的例外集 F。 -/
def cleaned (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (F : Finset PrimeIndex)
    (N : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ (primeSet N).filter (fun i => i ∉ F), positiveWeight H J γ i * lag N w (length i)

theorem finite_cost (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (F : Finset PrimeIndex)
    (N : ℕ) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    positiveSum H J γ N w ≤ cleaned H J γ F N w +
      (∑ i ∈ F, positiveWeight H J γ i) * mass N w := by
  let p := positiveWeight H J γ
  have hM : 0 ≤ mass N w := sum_nonneg fun i _ => hw i
  have hp (i : PrimeIndex) : 0 ≤ p i := positiveWeight_nonneg H J γ i
  have hs : (∑ i ∈ (primeSet N).filter (fun i => i ∈ F), p i * mass N w) ≤
      ∑ i ∈ F, p i * mass N w :=
    sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
      (fun i _ _ => mul_nonneg (hp i) hM)
  unfold cleaned
  rw [sum_mul]
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ F
  · simp only [hi, not_true_eq_false, ite_false, ite_true, zero_add]
    exact mul_le_mul_of_nonneg_left (lag_range N hw hw' (length_nonneg i)).2 (hp i)
  · simp [hi]

/-- 可以同时越过原卷 K₀ 和所有分离坏点。 -/
def excluded (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (K₀ : ℕ) :
    Finset PrimeIndex :=
  let small : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ≤ K₀}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 ℚ) K₀).preimage
      HeightOneSpectrum.asIdeal_injective.injOn
  (small.union (finite_not_separates M)).toFinset.image (fun v => (v,0))

theorem beyond_excluded {K₀ N : ℕ} {i : PrimeIndex}
    (hi : i ∈ (primeSet N).filter (fun i => i ∉ excluded M K₀)) :
    i.2 = 0 ∧ K₀ < Ideal.absNorm i.1.asIdeal ∧ separates M i.1 := by
  obtain ⟨hs,he⟩ := mem_filter.mp hi
  have hz := (primeSet_support hs).1
  have hb : ¬ (Ideal.absNorm i.1.asIdeal ≤ K₀ ∨ ¬ separates M i.1) := by
    intro h
    apply he
    unfold excluded
    exact mem_image.mpr ⟨i.1, (Set.Finite.mem_toFinset _).mpr h, Prod.ext rfl hz.symm⟩
  exact ⟨hz, lt_of_not_ge (fun h => hb (Or.inl h)), not_not.mp (fun h => hb (Or.inr h))⟩

/-- 去掉有限例外后的最终一次素数估计。每个群、子群对及高度可各选 K₀。 -/
def CleanEdges : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (H J : Subgroup Gal(L/ℚ)),
    H ⋖ J → ∀ ρ : ℂ, ρ.re = 1/2 → ∃ (K₀ : ℕ) (b C : ℝ), b < 1/2 ∧ ∀ R : ℝ,
    ∃ (N : ℕ) (w : ℕ → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ R < mass N w ∧
      cleaned H J ρ.im (excluded L K₀) N w ≤ scale Gal(L/ℚ) * energy N w peak +
        (b - correction H J ρ / 2) * mass N w ^ 2 + C * mass N w

theorem positive_of_clean (h : CleanEdges) : PositiveEdges := by
  intro L _ _ _ H J hj ρ hρ
  obtain ⟨K₀,b,C,hb,hq⟩ := h L H J hj ρ hρ
  refine ⟨b,C + ∑ i ∈ excluded L K₀, positiveWeight H J ρ.im i,hb,fun R => ?_⟩
  obtain ⟨N,w,h0,h1,hM,hu⟩ := hq R
  exact ⟨N,w,h0,h1,hM,by linarith [finite_cost H J ρ.im (excluded L K₀) N h0 h1]⟩

theorem quotient_of_clean {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (hl : Location) (h : CleanEdges) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  quotient_of_positive hx hy hl (positive_of_clean h)

end Goldbach.Quotient.Window
end
end FileQWProduct

section FileQWFrobenius
/-!
# 对齐原卷的群元素数权

来源 P.M29208 第 50–55 行的 w761053，保留分子、分母和判别式筛除。
原作 Alpöge、匿名合作者与 Claude。Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
下面对合入的 C3 有限局部平均和原卷按群元的权建立逐素数等式。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open NumberField ArtinLSeries IsDedekindDomain Finset
open ArtinLSeries.GalIsDedekindDomainTheory
open Goldbach.Compositum.Continuation
open scoped Classical

abbrev RatPlace := HeightOneSpectrum (𝓞 ℚ)
abbrev size (v : RatPlace) := Ideal.absNorm v.asIdeal

theorem rat_place_span (v : RatPlace) :
    v.asIdeal = Ideal.span {(size v : 𝓞 ℚ)} := by
  have h := EulerProduct.idealBound_36 v
  have hn : size v ≠ 0 := by unfold size; omega
  have hu := (Nat.card_eq_one_iff_unique.mp (Rational.ideals_of_norm_rat hn)).1
  have he : Ideal.absNorm (Ideal.span {(size v : 𝓞 ℚ)}) = size v := by
    rw [Rational.absNorm_span_rat, map_natCast, Int.natAbs_natCast]
  exact congrArg Subtype.val (hu.elim ⟨v.asIdeal,rfl⟩ ⟨_,he⟩)

theorem rat_comap (v : RatPlace) :
    v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) = Ideal.span {(size v : ℤ)} := by
  ext x
  rw [Ideal.mem_comap, rat_place_span v, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro h
    have h' := map_dvd Rat.ringOfIntegersEquiv h
    simpa using h'
  · intro h
    simpa using map_dvd (algebraMap ℤ (𝓞 ℚ)) h

theorem size_prime (v : RatPlace) : (size v).Prime := by
  have hp := EulerProduct.idealBound_36 v
  have hn : (size v : ℤ) ≠ 0 := by
    exact_mod_cast (show size v ≠ 0 by unfold size; omega)
  have h : Prime (size v : ℤ) := by
    rw [← Ideal.span_singleton_prime hn, ← rat_comap v]
    infer_instance
  simpa using Int.prime_iff_natAbs_prime.mp h

theorem size_injective : Function.Injective size := by
  intro v u he
  exact HeightOneSpectrum.asIdeal_injective
    ((rat_place_span v).trans (by rw [he, ← rat_place_span u]))

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 与原卷 P.M29208.w761053 同一函数。 -/
def primeShare (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (g : Gal(M/ℚ)) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ (p : ℤ) ∣ discr M then
    (Nat.card {Q : Ideal (𝓞 M) // Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) ∧
      IsArithFrobAt ℤ g Q} : ℝ) /
      Nat.card {Q : Ideal (𝓞 M) // Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)}
  else 0

theorem comap_above (v : RatPlace) (Q : Ideal (𝓞 M)) :
    Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = v.asIdeal ↔
      Q.under ℤ = Ideal.span {(size v : ℤ)} := by
  have he (a : ℤ) : algebraMap (𝓞 ℚ) (𝓞 M) (algebraMap ℤ (𝓞 ℚ) a) =
      algebraMap ℤ (𝓞 M) a := by simp
  rw [← rat_comap v]
  constructor
  · intro h
    ext a
    rw [← h, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, he]
  · intro h
    ext y
    have hy : algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv y) = y := by
      apply Rat.ringOfIntegersEquiv.injective
      simp
    obtain ⟨a, rfl⟩ := (show ∃ a : ℤ, algebraMap ℤ (𝓞 ℚ) a = y from ⟨_,hy⟩)
    rw [Ideal.mem_comap, he]
    change a ∈ Q.under ℤ ↔ a ∈ v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ))
    rw [h]

theorem frob_integer (v : RatPlace) (Q : Ideal (𝓞 M)) (g : Gal(M/ℚ)) :
    (Q,g) ∈ idealGal (L := M) v 1 ↔
      Q ∈ (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ g Q := by
  have hq : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = size v := (Ideal.absNorm_apply v.asIdeal).symm
  have he (h : Q.under ℤ = Ideal.span {(size v : ℤ)}) :
      Nat.card (ℤ ⧸ Q.under ℤ) = size v := by rw [h, Int.card_ideal_quot]
  constructor
  · rintro ⟨hp,hc,hs⟩
    have hu := (comap_above v Q).mp hc
    refine ⟨⟨hp,⟨hu.symm⟩⟩,?_⟩
    intro x
    change g • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
    rw [he hu, ← hq]
    simpa only [pow_one] using hs x
  · rintro ⟨⟨hp,⟨hu⟩⟩,hs⟩
    refine ⟨hp,(comap_above v Q).mpr hu.symm,fun x => ?_⟩
    rw [pow_one, hq, ← he hu.symm]
    exact hs x

/-- 分母。分离条件恰使每个上方素理想对应一对。 -/
theorem count_all {v : RatPlace} (hv : separates M v) :
    (idealGal (L := M) v 1).ncard =
      Nat.card {Q : Ideal (𝓞 M) // Q ∈ (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M)} := by
  let S := idealGal (L := M) v 1
  let T := (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M)
  have hf : Set.BijOn Prod.fst S T := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨Q,g⟩ h
      exact ((frob_integer v Q g).mp h).1
    · rintro ⟨Q,g⟩ h ⟨R,k⟩ h' he
      change Q = R at he
      subst R
      exact Prod.ext rfl (lift_unique hv h h')
    · rintro Q ⟨hp,⟨hu⟩⟩
      obtain ⟨σ,hσ⟩ := lifts hp ((comap_above v Q).mpr hu.symm)
      exact ⟨(Q,σ^1),hσ 1,rfl⟩
  exact hf.ncard_eq

/-- 分子。对固定群元 g，忘掉第二坐标即为双射。 -/
theorem count_one (v : RatPlace) (g : Gal(M/ℚ)) :
    let S := (InfinitePlaceIsDedekindDomainTheory.asIdealIsMaximal (L := M) v 1).toFinset
    (S.filter (fun x => x.2 = g)).card =
      Nat.card {Q : Ideal (𝓞 M) // Q ∈ (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M) ∧
        IsArithFrobAt ℤ g Q} := by
  let S := (InfinitePlaceIsDedekindDomainTheory.asIdealIsMaximal (L := M) v 1).toFinset
  let T := {Q : Ideal (𝓞 M) | Q ∈ (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M) ∧
    IsArithFrobAt ℤ g Q}
  let U := S.filter (fun x => x.2 = g)
  have hf : Set.BijOn Prod.fst (↑U : Set (Ideal (𝓞 M) × Gal(M/ℚ))) T := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨Q,k⟩ h
      have hm : (Q,k) ∈ idealGal (L := M) v 1 ∧ k = g := by
        simpa only [U,S,mem_coe,mem_filter,Set.Finite.mem_toFinset] using h
      have ht := (frob_integer v Q k).mp hm.1
      rw [hm.2] at ht
      exact ht
    · intro a ha b hb he
      exact Prod.ext he (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm)
    · intro Q h
      refine ⟨(Q,g),?_,rfl⟩
      exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ((frob_integer v Q g).mpr h),rfl⟩
  change U.card = Nat.card T
  rw [← Set.ncard_coe_finset]
  exact hf.ncard_eq

/-- 与原件逐素数、逐群元对齐。 -/
theorem localMean_share {v : RatPlace} (hv : separates M v)
    (hd : ¬ (size v : ℤ) ∣ discr M) (f : Gal(M/ℚ) → ℝ) :
    localMean (v,0) f = ∑ g, primeShare M g (size v) * f g := by
  have hf := InfinitePlaceIsDedekindDomainTheory.asIdealIsMaximal (L := M) v 1
  let S := hf.toFinset
  have hc : S.card =
      Nat.card {Q : Ideal (𝓞 M) // Q ∈ (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M)} :=
    (Set.ncard_eq_toFinset_card _ hf).symm.trans (count_all hv)
  have hm : ∀ x ∈ S, x.2 ∈ (univ : Finset Gal(M/ℚ)) := fun _ _ => mem_univ _
  change (∑ x ∈ S, f x.2) / (S.card : ℝ) = _
  rw [← sum_fiberwise_of_maps_to hm, sum_div]
  refine sum_congr rfl fun g _ => ?_
  have he : (∑ x ∈ S with x.2 = g, f x.2) =
      ((S.filter (fun x => x.2 = g)).card : ℝ) * f g := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
  rw [he, hc, primeShare, if_pos ⟨size_prime v,hd⟩]
  have hcount : (S.filter (fun x => x.2 = g)).card =
      Nat.card {Q : Ideal (𝓞 M) // Q ∈ (Ideal.span {(size v : ℤ)}).primesOver (𝓞 M) ∧
        IsArithFrobAt ℤ g Q} := count_one v g
  rw [hcount]
  ring

def naturalWeight (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (p : ℕ) :=
  Real.log p * Real.exp (-(Real.log p)/2) * ∑ g, primeShare M g p *
    translated H J g 0 (γ * Real.log p)

/-- 原卷的整数素数范围，去掉低素数。 -/
def naturals (K₀ N : ℕ) : Finset ℕ :=
  (Finset.Iic ⌊Real.exp (64*N)⌋₊).filter (fun p => p.Prime ∧ K₀ < p)

def naturalSum (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (K₀ N : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ naturals K₀ N, naturalWeight H J γ p * lag N w (Real.log p)

theorem clean_le_natural (H J : Subgroup Gal(M/ℚ)) (γ : ℝ) (K₀ N : ℕ)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    cleaned H J γ (excluded M (max K₀ (discr M).natAbs)) N w ≤ naturalSum H J γ K₀ N w := by
  let F := excluded M (max K₀ (discr M).natAbs)
  let T := (primeSet N).filter (fun i => i ∉ F)
  let t := fun i : PrimeIndex => size i.1
  let f := fun p : ℕ => naturalWeight H J γ p * lag N w (Real.log p)
  have ht (i : PrimeIndex) (hi : i ∈ T) : length i = Real.log (t i) := by
    have hz := (beyond_excluded (M := M) hi).1
    simp [length, hz, t, size]
  have he (i : PrimeIndex) (hi : i ∈ T) :
      positiveWeight H J γ i * lag N w (length i) = f (t i) := by
    obtain ⟨hz,hu,hs⟩ := beyond_excluded (M := M) hi
    have hd : ¬ (size i.1 : ℤ) ∣ discr M := by
      intro hd
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero M)) (Int.natCast_dvd.mp hd)
      exact (not_lt.mpr hh) ((le_max_right _ _).trans_lt hu)
    have hloc := localMean_share hs hd
    unfold positiveWeight
    rw [ht i hi]
    have hi' : i = (i.1,0) := Prod.ext rfl hz
    conv_lhs =>
      lhs
      rhs
      arg 1
      rw [hi']
    rw [hloc]
    rfl
  have hinj : Set.InjOn t ↑T := by
    intro i hi j hj he
    exact Prod.ext (size_injective he)
      ((beyond_excluded (M := M) hi).1.trans (beyond_excluded (M := M) hj).1.symm)
  have hsub : T.image t ⊆ naturals K₀ N := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hu := (beyond_excluded (M := M) hi).2.1
    refine mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor ?_),size_prime i.1,
      (le_max_left _ _).trans_lt hu⟩
    have hpos : (0 : ℝ) < t i := by exact_mod_cast (size_prime i.1).pos
    rw [← Real.log_le_iff_le_exp hpos, ← ht i hi]
    exact (primeSet_support (mem_filter.mp hi).1).2
  change (∑ i ∈ T, positiveWeight H J γ i * lag N w (length i)) ≤ ∑ p ∈ naturals K₀ N, f p
  rw [sum_congr rfl he, ← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
  have hp' := (mem_filter.mp hp).2.1
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.one_le)
  refine mul_nonneg (mul_nonneg (mul_nonneg hlog (Real.exp_pos _).le) ?_)
    (lag_range N hw hw' hlog).1
  refine sum_nonneg fun g _ => mul_nonneg ?_ (translated_pos H J _ _ _)
  unfold primeShare
  split <;> positivity

/-- 完全用 M29208 原版素数权表述的有限算术输入。 -/
def NaturalEdges : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (H J : Subgroup Gal(L/ℚ)),
    H ⋖ J → ∀ ρ : ℂ, ρ.re = 1/2 → ∃ (K₀ : ℕ) (b C : ℝ), b < 1/2 ∧ ∀ R : ℝ,
    ∃ (N : ℕ) (w : ℕ → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ R < mass N w ∧
      naturalSum H J ρ.im K₀ N w ≤ scale Gal(L/ℚ) * energy N w peak +
        (b - correction H J ρ / 2) * mass N w ^ 2 + C * mass N w

theorem clean_of_natural (h : NaturalEdges) : CleanEdges := by
  intro L _ _ _ H J hj ρ hρ
  obtain ⟨K₀,b,C,hb,hq⟩ := h L H J hj ρ hρ
  refine ⟨max K₀ (discr L).natAbs,b,C,hb,fun R => ?_⟩
  obtain ⟨N,w,h0,h1,hM,hu⟩ := hq R
  exact ⟨N,w,h0,h1,hM,(clean_le_natural H J ρ.im K₀ N h0 h1).trans hu⟩

theorem quotient_of_natural {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (hl : Location) (h : NaturalEdges) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  quotient_of_clean hx hy hl (clean_of_natural h)

end Goldbach.Quotient.Window
end
end FileQWFrobenius

section FileRieszMass
/-!
SPDX-License-Identifier: Apache-2.0

# 将局部次数加权的 Frobenius 质量换成原卷的等权素理想比例

对固定有理素数，Galois 作用传递，故所有上方位置的局部权相同。
用整数环的余域范数逐项校准 Frobenius 的方向。分歧素数处只给上下界。
-/

noncomputable section
namespace Goldbach.Cubic.Shares
open NumberField Filter IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def placesOverPrime (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Set (Ideal (𝓞 K)) :=
  (Ideal.span {(p.val:ℤ)}).primesOver (𝓞 K)

theorem over_iff (v : FinPlace K) (p : Nat.Primes) :
    v.asIdeal ∈ placesOverPrime K p ↔ v ∈ pPlaces K p.val := by
  rw [mem_pPlaces]
  constructor
  · rintro ⟨_,⟨he⟩⟩
    change Ideal.absNorm (v.asIdeal.under ℤ) = p.val
    rw [← he,Ideal.absNorm_apply,Submodule.cardQuot_apply,Int.card_ideal_quot]
  · intro h
    exact ⟨v.isPrime,⟨by rw [v.under_int,h]⟩⟩

theorem card_asIdeal (p : Nat.Primes) (S : Finset (FinPlace K)) (T : Set (Ideal (𝓞 K)))
    (h : T ⊆ placesOverPrime K p) (he : ∀ v : FinPlace K, v ∈ S ↔ v.asIdeal ∈ T) :
    S.card = Nat.card T := by
  have hp : Ideal.span {(p.val:ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr p.property.ne_zero)
  have hb : Set.BijOn HeightOneSpectrum.asIdeal (↑S : Set (FinPlace K)) T := by
    refine ⟨fun v hv => (he v).mp hv,HeightOneSpectrum.asIdeal_injective.injOn,?_⟩
    intro Q hQ
    have ho := h hQ
    let v : FinPlace K := ⟨Q,ho.1,Ideal.ne_bot_of_mem_primesOver hp ho⟩
    exact ⟨v,(he v).mpr hQ,rfl⟩
  rw [← Set.ncard_coe_finset]
  exact hb.ncard_eq

def marked (p : Nat.Primes) (g : Gal(K/ℚ)) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => IsArithFrobAt ℤ g v.asIdeal)

theorem count_marked (p : Nat.Primes) (g : Gal(K/ℚ)) :
    (marked p g).card =
      Nat.card {Q : Ideal (𝓞 K) // Q ∈ placesOverPrime K p ∧ IsArithFrobAt ℤ g Q} := by
  refine card_asIdeal p _ {Q | Q ∈ placesOverPrime K p ∧ IsArithFrobAt ℤ g Q} (fun _ hv => hv.1) ?_
  intro v
  simp only [marked,Finset.mem_filter,Set.mem_ofPred_eq,over_iff]

theorem count_all (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    (pPlaces K p.val).card = Nat.card (placesOverPrime K p) :=
  card_asIdeal p _ _ Set.Subset.rfl (fun v => (over_iff v p).symm)

theorem local_formula [IsGalois ℚ K] (g : Gal(K/ℚ)) (p : Nat.Primes)
    (hp : ¬(p.val:ℤ) ∣ discr K) :
    primeShare K g p.val = ((marked p g).card:ℝ)/(pPlaces K p.val).card := by
  rw [primeShare,ite_eq_left (show p.val.Prime ∧ ¬(p.val:ℤ) ∣ discr K from
    ⟨p.property,hp⟩),count_marked,count_all]
  rfl

theorem bounds [IsGalois ℚ K] (g : Gal(K/ℚ)) (n : ℕ) :
    0 ≤ primeShare K g n ∧ primeShare K g n ≤ 1 := by
  by_cases h : n.Prime ∧ ¬(n:ℤ) ∣ discr K
  · let p : Nat.Primes := ⟨n,h.1⟩
    have : Fact p.val.Prime := ⟨p.property⟩
    rw [show primeShare K g n = _ from local_formula g p h.2]
    refine ⟨by positivity,?_⟩
    have hpos : 0 < ((pPlaces K p.val).card:ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (pPlaces_nonempty K _))
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.filter_subset _ _)))
  · simp [primeShare,h]

theorem above_equal [IsGalois ℚ K] {p : Nat.Primes} {v w : FinPlace K}
    (hv : v ∈ pPlaces K p.val) (hw : w ∈ pPlaces K p.val) :
    v.place.weight = w.place.weight := by
  have h : v.comap (algebraMap ℚ K) = w.comap (algebraMap ℚ K) := by
    apply FinPlace.rat_resPrime_injective
    rw [FinPlace.resPrime_comap,FinPlace.resPrime_comap,mem_pPlaces_iff.mp hv,mem_pPlaces_iff.mp hw]
  obtain ⟨g,he⟩ := FinPlace.exists_smul h
  rw [← he]
  exact (Place.weight_smul g v.place).symm

theorem mass_eq [IsGalois ℚ K] (g : Gal(K/ℚ)) (p : Nat.Primes) :
    mass g p = ((frobPlaces g p).card:ℝ)/(pPlaces K p.val).card := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v,hv⟩ := pPlaces_nonempty K p.val
  have eq (S : Finset (FinPlace K)) (hs : S ⊆ pPlaces K p.val) :
      ∑ w ∈ S, w.place.weight = S.card * v.place.weight := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw => above_equal (p := p) (hs hw) hv
  have h1 := (eq _ (Finset.Subset.refl (pPlaces K p.val))).symm.trans
    (sum_weight_pPlaces K p)
  have hpos : 0 < ((pPlaces K p.val).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v,hv⟩)
  rw [mass,eq (frobPlaces g p) (Finset.filter_subset ..),eq_div_iff hpos.ne',mul_assoc,
    mul_comm v.place.weight ((pPlaces K p.val).card:ℝ)]
  rw [h1,mul_one]

theorem marked_eq (g : Gal(K/ℚ)) (p : Nat.Primes)
    (hu : ∀ v ∈ pPlaces K p.val, v.e = 1) : marked p g = frobPlaces g p := by
  refine Finset.filter_congr fun v hv => ?_
  constructor
  · intro h
    refine ⟨hu v hv,fun x => ?_⟩
    change g • x - x ^ Ideal.absNorm (v.asIdeal.under ℤ) ∈ v.asIdeal
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
    exact h x
  · intro h x
    rw [← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
    exact h.2 x

theorem eventually_share [IsGalois ℚ K] (g : Gal(K/ℚ)) :
    (fun p : Nat.Primes => primeShare K g p.val) =ᶠ[cofinite] mass g := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs),
    eventually_unramified K] with p hp hu
  have hd : ¬ (p.val:ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) he)
  rw [local_formula g p hd,marked_eq g p hu,mass_eq]

end Goldbach.Cubic.Shares
end
end FileRieszMass

section FileRieszCubic
/-!
# 三阶 Riesz 均值的单调去平滑

非负权序列的索引既可取自然数，也可直接取素数幂的二元组。
三次差分的边缘区只用保序性，不为每个整数另收对数费用。
-/

noncomputable section
namespace Goldbach.Cubic

def kernel (z : ℝ) := max z 0 ^ 3 / 6

def delta (f : ℝ → ℝ) (x h : ℝ) :=
  f (x+3*h) - 3*f (x+2*h) + 3*f (x+h) - f x

theorem flip (x : ℝ) : kernel x - kernel (-x) = x^3/6 := by
  unfold kernel
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

theorem full {x h : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) :
    delta kernel x h = h^3 := by
  have he (z : ℝ) (hz : 0 ≤ z) : kernel z = z^3/6 := by rw [kernel,max_eq_left hz]
  rw [delta,he _ (by positivity),he _ (by positivity),he _ (by positivity),he _ hx]
  ring

theorem empty {x h : ℝ} (hh : 0 ≤ h) (hx : x+3*h ≤ 0) :
    delta kernel x h = 0 := by
  have he (z : ℝ) (hz : z ≤ 0) : kernel z = 0 := by rw [kernel,max_eq_right hz]; norm_num
  rw [delta,he _ hx,he _ (by linarith),he _ (by linarith),he _ (by linarith)]
  ring

theorem reflection (x h : ℝ) :
    delta kernel x h + delta kernel (-(x+3*h)) h = h^3 := by
  have h0 := flip x
  have h1 := flip (x+h)
  have h2 := flip (x+2*h)
  have h3 := flip (x+3*h)
  rw [delta,delta,show -(x+3*h)+3*h = -x by ring,
    show -(x+3*h)+2*h = -(x+h) by ring,show -(x+3*h)+h = -(x+2*h) by ring]
  linarith only [h0,h1,h2,h3]

theorem delta_pos (x : ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ delta kernel x h := by
  rcases le_total 0 x with hx|hx
  · rw [full hh hx]; positivity
  rcases le_total (x+3*h) 0 with h3|h3
  · rw [empty hh h3]
  rcases le_total (x+2*h) 0 with h2|h2
  · unfold delta kernel
    rw [max_eq_left h3,max_eq_right h2,max_eq_right (by linarith : x+h ≤ 0),max_eq_right hx]
    have ht := pow_nonneg h3 3
    linarith only [ht]
  rcases le_total (x+h) 0 with h1|h1
  · unfold delta kernel
    rw [max_eq_left h3,max_eq_left h2,max_eq_right h1,max_eq_right hx]
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(x+2*h))
      (by linarith : 2*(x+2*h) ≤ x+3*h) 3
    linarith only [he,pow_nonneg h2 3]
  · unfold delta kernel
    rw [max_eq_left h3,max_eq_left h2,max_eq_left h1,max_eq_right hx]
    have he := pow_le_pow_left₀ (neg_nonneg.mpr hx) (by linarith : -x ≤ h) 3
    linarith only [he,pow_nonneg hh 3]

theorem delta_le (x : ℝ) {h : ℝ} (hh : 0 ≤ h) : delta kernel x h ≤ h^3 := by
  linarith only [reflection x h,delta_pos (-(x+3*h)) hh]

variable {ι : Type*} {u a : ι → ℝ} {S : ℝ → ℝ} {x h y A C r : ℝ}

def Smooth (a u : ι → ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 1 ≤ y → HasSum (fun i => a i * kernel (y-u i)) (S y)

theorem delta_sum (hs : Smooth a u S) (hh : 0 ≤ h) (hy : 1 ≤ y) :
    HasSum (fun i => a i * delta kernel (y-u i) h) (delta S y h) := by
  have h0 := hs y hy
  have h1 := hs (y+h) (by linarith)
  have h2 := hs (y+2*h) (by linarith)
  have h3 := hs (y+3*h) (by linarith)
  have he : (fun i => a i * delta kernel (y-u i) h) =
      (fun i => a i * kernel (y+3*h-u i) - 3*(a i * kernel (y+2*h-u i)) +
        3*(a i * kernel (y+h-u i)) - a i * kernel (y-u i)) := by
    funext i
    rw [delta,sub_add_eq_add_sub y (u i) (3*h),sub_add_eq_add_sub y (u i) (2*h),
      sub_add_eq_add_sub y (u i) h]
    ring
  rw [he]
  exact ((h3.sub (h2.mul_left 3)).add (h1.mul_left 3)).sub h0

theorem squeeze (ha : ∀ i, 0 ≤ a i) (hs : Smooth a u S)
    (ht : HasSum (fun i => if u i ≤ x then a i else 0) A)
    (hh : 0 ≤ h) (hx : 1 ≤ x-3*h) :
    delta S (x-3*h) h ≤ A*h^3 ∧ A*h^3 ≤ delta S x h := by
  have hm := ht.mul_right (h^3)
  constructor
  · refine hasSum_le (fun i => ?_) (delta_sum hs hh hx) hm
    split
    · exact mul_le_mul_of_nonneg_left (delta_le _ hh) (ha i)
    · rename_i hi
      rw [empty hh (by linarith : x-3*h-u i+3*h ≤ 0),mul_zero,zero_mul]
  · refine hasSum_le (fun i => ?_) hm (delta_sum hs hh (show 1 ≤ x by linarith))
    split
    · rename_i hi
      rw [full hh (sub_nonneg.mpr hi)]
    · rw [zero_mul]
      exact mul_nonneg (ha i) (delta_pos _ hh)

def Estimate (S : ℝ → ℝ) (r C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → |S x - r*x^4/24| ≤ C*x^(18/5:ℝ)

theorem change_bound {B : ℝ} (hb : ∀ z : ℝ, y ≤ z → z ≤ y+3*h →
    |S z - r*z^4/24| ≤ B) (hh : 0 ≤ h) :
    |delta S y h - r*(y+3*h/2)*h^3| ≤ 8*B := by
  obtain ⟨a,b⟩ := abs_le.mp (hb y le_rfl (by linarith))
  obtain ⟨c,d⟩ := abs_le.mp (hb (y+h) (by linarith) (by linarith))
  obtain ⟨e,f⟩ := abs_le.mp (hb (y+2*h) (by linarith) (by linarith))
  obtain ⟨g,k⟩ := abs_le.mp (hb (y+3*h) (by linarith) le_rfl)
  unfold delta
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,e,f,g,k]

def scale (x : ℝ) := x^(9/10:ℝ)
def toll (C : ℝ) := 4096 * (C * (2:ℝ)^(18/5:ℝ))

theorem desmooth (ha : ∀ i, 0 ≤ a i) (hs : Smooth a u S)
    (ht : HasSum (fun i => if u i ≤ x then a i else 0) A)
    (hc : 0 ≤ C) (he : Estimate S r C) (hx : 2 ≤ x) :
    |A - r*x| ≤ (3*r/16 + toll C) * scale x := by
  have hx' : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have ht' : 0 < scale x := Real.rpow_pos_of_pos hp _
  have hle : scale x ≤ x := by
    simpa only [scale,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (9/10:ℝ) ≤ 1)
  let h := scale x / 8
  have hh : 0 < h := by unfold h; positivity
  have hb : 1 ≤ x-3*h := by unfold h; linarith
  have hq : x+3*h ≤ 2*x := by unfold h; linarith
  let B := C*2^(18/5:ℝ)*x^(18/5:ℝ)
  have hd (y : ℝ) (hy : 1 ≤ y) (hy' : y ≤ x) :
      |delta S y h - r*(y+3*h/2)*h^3| ≤ 8*B := by
    refine change_bound (fun z hz hz' => ?_) hh.le
    have hz₁ := hy.trans hz
    refine (he z hz₁).trans ?_
    have hzz : z ≤ 2*x := by linarith
    calc
      _ ≤ C*(2*x)^(18/5:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans hz₁) hzz (by norm_num)) hc
      _ = B := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le];unfold B;ring
  have pow : x^(18/5:ℝ) = scale x ^ 4 := by
    rw [scale,← Real.rpow_mul_natCast hp.le]
    norm_num
  have eq : 8*B = toll C * scale x * h^3 := by
    unfold B toll h
    rw [pow]
    ring
  obtain ⟨lo,hi⟩ := squeeze ha hs ht hh.le hb
  have l := (abs_le.mp (hd (x-3*h) hb (by linarith))).1
  have u' := (abs_le.mp (hd x hx' le_rfl)).2
  rw [eq] at l u'
  apply (mul_le_mul_iff_left₀ (pow_pos hh 3)).mp
  rw [show |A-r*x| * h^3 = |(A-r*x)*h^3| by rw [abs_mul,abs_of_pos (pow_pos hh 3)],abs_le]
  unfold h at lo hi l u' ⊢
  constructor <;> linarith only [lo,hi,l,u']

end Goldbach.Cubic
end

/-!
# 从平滑素数幂总和还原逐标签的有效计数

计数函数同公开 project-zeros 的 P.M88766 第十五至二十二行。
下标直接用素数与幂次，删去的小素数不参与平滑和。有限支撑的
截断依据是底数和指数都不超过幂本身。
-/

noncomputable section
namespace Goldbach.Cubic
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def count (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊x⌋₊ with p.Prime ∧ K < p,
    ∑ j ∈ Finset.Icc 1 ⌊x⌋₊ with ((p : ℝ)^j ≤ x),
      Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c^j = σ), sh c p

def Effective (sh : G → ℕ → ℝ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ σ : G, ∀ x : ℝ, 1 ≤ x →
    |count sh K σ x - x / Fintype.card G| ≤ C * x^(9/10:ℝ)

def normPower (q : ℕ × ℕ) := (q.1:ℝ)^q.2

def weight (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (q : ℕ × ℕ) : ℝ :=
  if q.1.Prime ∧ K < q.1 ∧ 1 ≤ q.2 then
    Real.log q.1 * ∑ c ∈ Finset.univ.filter (fun c : G => c^q.2 = σ), sh c q.1
  else 0

def Smoothed (sh : G → ℕ → ℝ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : G, ∃ S : ℝ → ℝ,
    Smooth (weight sh K σ) normPower S ∧ Estimate S (Fintype.card G : ℝ)⁻¹ C

variable {sh : G → ℕ → ℝ} {K : ℕ} {σ : G} {q : ℕ × ℕ} {x : ℝ}

theorem weight_pos (hs : ∀ c p, 0 ≤ sh c p) (K : ℕ) (σ : G) (q : ℕ × ℕ) :
    0 ≤ weight sh K σ q := by
  unfold weight
  split
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun c _ => hs c _)
  · exact le_rfl

theorem support (hw : weight sh K σ q ≠ 0) :
    q.1.Prime ∧ K < q.1 ∧ 1 ≤ q.2 := by
  by_contra hn
  exact hw (if_neg hn)

omit [Group G] [Fintype G] [DecidableEq G] in
theorem limits (hp : q.1.Prime) (hj : 1 ≤ q.2) :
    2 ≤ normPower q ∧ q.1 ≤ q.1^q.2 ∧ q.2 ≤ q.1^q.2 := by
  have h : q.1 ≤ q.1^q.2 := Nat.le_self_pow (by omega) _
  exact ⟨by unfold normPower;exact_mod_cast hp.two_le.trans h,h,(Nat.lt_pow_self hp.one_lt).le⟩

theorem counted (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (x : ℝ) :
    HasSum (fun q => if normPower q ≤ x then weight sh K σ q else 0) (count sh K σ x) := by
  let s := Finset.Iic ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊
  have he : count sh K σ x =
      ∑ q ∈ s, if normPower q ≤ x then weight sh K σ q else 0 := by
    rw [count,Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime ∧ K < p
    · rw [if_pos hp,Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hw : p.Prime ∧ K < p ∧ 1 ≤ j := ⟨hp.1,hp.2,(Finset.mem_Icc.mp hj).1⟩
      simp only [weight,normPower,if_pos hw]
    · rw [if_neg hp]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hw : ¬ (p.Prime ∧ K < p ∧ 1 ≤ j) := fun h => hp ⟨h.1,h.2.1⟩
      simp only [weight,if_neg hw,ite_self]
  rw [he]
  refine hasSum_sum_of_ne_finset_zero fun q hn => ?_
  by_cases hx : normPower q ≤ x
  · rw [if_pos hx]
    by_contra hw
    obtain ⟨hp,_,hj⟩ := support hw
    obtain ⟨_,ha,hb⟩ := limits hp hj
    have ht : q.1^q.2 ≤ ⌊x⌋₊ := Nat.le_floor (by unfold normPower at hx;exact_mod_cast hx)
    exact hn (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (ha.trans ht),
      Finset.mem_Icc.mpr ⟨hj,hb.trans ht⟩⟩)
  · exact if_neg hx

theorem early (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (hx : x < 2) :
    count sh K σ x = 0 := by
  have he : (fun q => if normPower q ≤ x then weight sh K σ q else 0) =
      (fun _ : ℕ × ℕ => (0:ℝ)) := by
    funext q
    split
    · rename_i hq
      by_contra hw
      obtain ⟨hp,_,hj⟩ := support hw
      exact hx.not_ge ((limits hp hj).1.trans hq)
    · rfl
  have ha := counted sh K σ x
  rw [he] at ha
  exact ha.unique hasSum_zero

theorem effective (hn : ∀ c p, 0 ≤ sh c p) (hs : Smoothed sh) : Effective sh := by
  intro K
  obtain ⟨C,hC,h⟩ := hs K
  let r : ℝ := (Fintype.card G:ℝ)⁻¹
  let B := 3*r/16 + toll C
  refine ⟨max B (2*r),fun σ x hx => ?_⟩
  change |count sh K σ x - x / (Fintype.card G:ℝ)| ≤ max B (2*r) * scale x
  rw [div_eq_mul_inv,mul_comm x]
  rcases lt_or_ge x 2 with ha|ha
  · rw [early sh K σ ha,zero_sub,abs_neg]
    have hr : 0 ≤ r := by unfold r; positivity
    have hx' : 0 ≤ x := zero_le_one.trans hx
    change |r*x| ≤ _
    rw [abs_of_nonneg (mul_nonneg hr hx')]
    calc
      _ ≤ 2*r := by rw [mul_comm];exact mul_le_mul_of_nonneg_right ha.le hr
      _ ≤ max B (2*r) * scale x := (le_max_right _ _).trans
        (le_mul_of_one_le_right (le_trans (by positivity : 0 ≤ 2*r) (le_max_right _ _))
          (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 9/10)))
  · obtain ⟨S,hS,hM⟩ := h σ
    exact (desmooth (weight_pos hn K σ) hS (counted sh K σ x) hC hM ha).trans
      (mul_le_mul_of_nonneg_right (le_max_left B _) (Real.rpow_nonneg (zero_le_one.trans hx) _))

end Goldbach.Cubic
end
end FileRieszCubic

section FileRieszMellin
/-!
# Riesz 核的 Mellin 公式

一次 Beta 积分给出任意正整阶的正部幂核。在二号直线上，
三阶核除以极点因子恰好是平移后的四阶核。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin
open Complex MeasureTheory

def cut (n : ℕ) (y : ℝ) : ℝ := max y 0 ^ n / (n.factorial:ℝ)

def den (n : ℕ) (s : ℂ) := ∏ j ∈ Finset.range (n+1), (s + j)

def transform (n : ℕ) (x : ℝ) (s : ℂ) := (x:ℂ) ^ (s + n) / den n s

def line (c t : ℝ) := (c:ℂ) + t * I

variable {n : ℕ} {s : ℂ} {x y c : ℝ}

theorem den_ne (n : ℕ) (hs : 0 < s.re) : den n s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ h => ?_
  have he := congrArg Complex.re h
  simp only [add_re,natCast_re,zero_re] at he
  exact (add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg j)).ne he.symm

theorem transform_ne (n : ℕ) (hx : 0 < x) (hs : 0 < s.re) : transform n x s ≠ 0 :=
  div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne'))) (den_ne n hs)

theorem has_transform (hn : 0 < n) (hx : 0 < x) (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (cut n (x-t) : ℂ)) s (transform n x s) := by
  let H (t : ℝ) : ℂ := (t:ℂ)^(s-1) * ((x:ℂ)-t)^n / (n.factorial:ℂ)
  have eq : Set.EqOn (fun t : ℝ => (t:ℂ)^(s-1) • (cut n (x-t) : ℂ))
      ((Set.Ioc 0 x).indicator H) (Set.Ioi 0) := by
    intro t ht
    by_cases h : t ≤ x
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 x from ⟨ht,h⟩)]
      simp only [cut,H,max_eq_left (sub_nonneg.mpr h),ofReal_div,ofReal_pow,
        ofReal_natCast,ofReal_sub,smul_eq_mul,mul_div_assoc]
    · rw [Set.indicator_of_notMem (fun h' : t ∈ Set.Ioc 0 x => h h'.2)]
      simp [cut,max_eq_right (sub_nonpos.mpr (not_le.mp h).le),zero_pow hn.ne']
  have hβ := betaIntegral_scaled s ((n:ℂ)+1) hx
  rw [betaIntegral_eval_nat_add_one_right hs n] at hβ
  simp only [add_sub_cancel_right,show s+((n:ℂ)+1)-1 = s+n by ring,cpow_natCast] at hβ
  have he : mellin (fun t : ℝ => (cut n (x-t) : ℂ)) s = transform n x s := by
    unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,← intervalIntegral.integral_of_le hx.le]
    unfold H
    rw [intervalIntegral.integral_div,hβ,transform,den]
    have hne : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ hne]
  refine ⟨?_,he⟩
  by_contra h
  exact transform_ne n hx hs (he.symm.trans (integral_undef h))

theorem cubic (x : ℝ) (s : ℂ) :
    transform 3 x s = (x:ℂ)^(s+3) / (s*(s+1)*(s+2)*(s+3)) := by
  norm_num [transform,den,Finset.prod_range_succ]

theorem quartic (x : ℝ) (s : ℂ) :
    transform 4 x (s-1) = transform 3 x s / (s-1) := by
  rw [cubic,transform,den]
  norm_num [Finset.prod_range_succ]
  rw [div_div]
  congr 1 <;> ring_nf

theorem diff (n : ℕ) (hx : 0 < x) (hs : 0 < s.re) :
    DifferentiableAt ℂ (transform n x) s := by
  have ha : DifferentiableAt ℂ (fun z : ℂ => z+n) s := by fun_prop
  have hd : DifferentiableAt ℂ (den n) s := by unfold den; fun_prop
  exact (ha.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).div hd (den_ne n hs)

theorem quarter (hs : 1/2 ≤ s.re) (a b : ℕ) :
    1+s.im^2 ≤ 4 * (‖s+a‖ * ‖s+b‖) := by
  have aux (j : ℕ) : 1+s.im^2 ≤ 4*‖s+j‖^2 := by
    have ht := sq_norm_sub_sq_re (s+j)
    simp only [add_re,natCast_re,add_im,natCast_im,add_zero] at ht
    have h : 1/2 ≤ s.re + j := hs.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
    nlinarith [sq_nonneg (s.re + j - 1/2)]
  rcases le_total ‖s+a‖ ‖s+b‖ with h|h
  · refine (aux a).trans ?_
    rw [sq]
    gcongr
  · refine (aux b).trans ?_
    rw [sq]
    gcongr

theorem decay (hx : 0 < x) (hs : 1/2 ≤ s.re) :
    ‖transform 3 x s‖ ≤ 16*x^(s.re+3)/(1+s.im^2)^2 := by
  have hd : (1+s.im^2)^2 ≤ 16 * ‖den 3 s‖ := by
    have h := mul_le_mul (quarter hs 0 1) (quarter hs 2 3) (by positivity) (by positivity)
    norm_num [den,Finset.prod_range_succ,norm_mul] at h ⊢
    convert h using 1 <;> ring
  have hp : 0 < ‖den 3 s‖ := norm_pos_iff.mpr (den_ne 3 (by linarith))
  rw [transform,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,add_re,natCast_re]
  simp only [Nat.cast_ofNat]
  rw [div_le_div_iff₀ hp (by positivity)]
  convert mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hx.le (s.re+3)) using 1; ring

theorem integrable (hx : 0 < x) (hc : 1/2 ≤ c) :
    Integrable fun t : ℝ => transform 3 x (line c t) := by
  have hp (t : ℝ) : 1/2 ≤ (line c t).re := by simpa [line] using hc
  have ht : Continuous fun t : ℝ => transform 3 x (line c t) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (g := transform 3 x) (f := line c) (x := t)
        (diff 3 hx (lt_of_lt_of_le (by norm_num) (hp t))).continuousAt (by unfold line;fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (16*x^(c+3))).mono'
    ht.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h := decay hx (hp t)
  simp only [line,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,
    sub_zero,add_zero,add_im,mul_im,mul_one,zero_add] at h
  refine h.trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [sq_nonneg t,sq_nonneg (t^2)])

theorem inversion (hn : 0 < n) (hx : 0 < x) (hc : 0 < c) (hy : 0 < y)
    (hi : Integrable fun t : ℝ => transform n x (line c t)) :
    1/(2*(Real.pi:ℂ)) * (∫ t : ℝ, transform n x (line c t) * (y:ℂ)^(-line c t)) =
      (cut n (x-y) : ℂ) := by
  let f (u : ℝ) := (cut n (x-u) : ℂ)
  have hm (t : ℝ) : mellin f (c+t*I) = transform n x (line c t) :=
    (has_transform hn hx (s := (c:ℂ)+t*I) (by simp [hc])).2
  have hc' : MellinConvergent f (c:ℂ) :=
    (has_transform hn hx (s := c) (by simp [hc])).1
  have hI : VerticalIntegrable (mellin f) c := by
    unfold VerticalIntegrable
    simp only [hm]
    exact hi
  have hcont : Continuous f := by unfold f cut;fun_prop
  have key := mellinInv_mellin_eq c f hy hc' hI hcont.continuousAt
  unfold mellinInv at key
  simp only [hm] at key
  change _ = f y
  rw [← key,Complex.real_smul]
  push_cast
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    simp only [line,smul_eq_mul,mul_comm])

end Goldbach.Cubic.Mellin
end
end FileRieszMellin

section FileRieszSeries
/-!
SPDX-License-Identifier: Apache-2.0

# 在实部二的直线上逐项反演

参考 project-zeros 的 P.M08186。只假设右线上逐点有和。
绝对可和性由实点处的复数级数给出。无效的指标允许位置为零。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin
open Complex MeasureTheory Filter

variable {ι : Type*} {a u : ι → ℝ} {x : ℝ} {D : ℂ → ℂ}

def coeff (a u : ι → ℝ) (s : ℂ) (i : ι) : ℂ := (a i:ℂ) * (u i:ℂ)^(-s)

def Right (a u : ι → ℝ) (D : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, HasSum (coeff a u (line 2 t)) (D (line 2 t))

def average (x : ℝ) (D : ℂ → ℂ) : ℂ :=
  1 / (2 * (Real.pi:ℂ)) * ∫ t : ℝ, D (line 2 t) * transform 3 x (line 2 t)

theorem coeff_norm (ha : ∀ i, a i ≠ 0 → 0 < u i) (i : ι) (t : ℝ) :
    ‖coeff a u (line 2 t) i‖ = ‖coeff a u (line 2 0) i‖ := by
  by_cases h : a i = 0
  · simp [coeff,h]
  have hp := ha i h
  simp only [coeff,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp [line]

theorem coeff_measurable (a u : ι → ℝ) (i : ι) :
    Measurable fun t : ℝ => coeff a u (line 2 t) i := by
  unfold coeff
  exact measurable_const.mul (measurable_const.pow
    (by unfold line;fun_prop : Continuous fun t : ℝ => -line 2 t).measurable)

theorem one_coeff (ha : ∀ i, a i ≠ 0 → 0 < u i) (hx : 0 < x) (i : ι) :
    1 / (2 * (Real.pi:ℂ)) * (∫ t : ℝ, coeff a u (line 2 t) i * transform 3 x (line 2 t)) =
      ((a i * kernel (x-u i) : ℝ):ℂ) := by
  by_cases h : a i = 0
  · simp [coeff,h]
  have hinv := inversion (by decide : 0 < 3) hx (by norm_num : (0:ℝ) < 2) (ha i h)
    (integrable hx (by norm_num))
  have he (t : ℝ) : coeff a u (line 2 t) i * transform 3 x (line 2 t) =
      a i * (transform 3 x (line 2 t) * (u i:ℂ)^(-line 2 t)) := by
    rw [coeff,mul_assoc,mul_comm ((u i:ℂ)^(-line 2 t))]
  simp_rw [he]
  rw [integral_const_mul,mul_left_comm,hinv,ofReal_mul]
  norm_num [kernel,cut,Nat.factorial]

theorem invert [Countable ι] (ha : ∀ i, a i ≠ 0 → 0 < u i) (hd : Right a u D) :
    Smooth a u (fun x => (average x D).re) := by
  intro x hx
  have hp := zero_lt_one.trans_le hx
  have ht := integrable hp (by norm_num : (1/2:ℝ) ≤ 2)
  let W (i : ι) (t : ℝ) := coeff a u (line 2 t) i * transform 3 x (line 2 t)
  have he (i : ι) (t : ℝ) :
      ‖W i t‖ = ‖coeff a u (line 2 0) i‖ * ‖transform 3 x (line 2 t)‖ := by
    unfold W
    rw [norm_mul,coeff_norm ha i t]
  have hi (i : ι) : Integrable (W i) := by
    refine (ht.norm.const_mul ‖coeff a u (line 2 0) i‖).mono' ?_
      (Eventually.of_forall fun t => (he i t).le)
    exact (coeff_measurable a u i).aestronglyMeasurable.mul ht.aestronglyMeasurable
  have hn : Summable fun i => ∫ t : ℝ, ‖W i t‖ := by
    have hnorm : Summable (fun i => ‖coeff a u (line 2 0) i‖) :=
      summable_norm_iff.mpr (hd 0).summable
    refine (hnorm.mul_right (∫ t : ℝ, ‖transform 3 x (line 2 t)‖)).congr fun i => ?_
    simp_rw [he,integral_const_mul]
  have sum := hasSum_integral_of_summable_integral_norm hi hn
  have hw (t : ℝ) : ∑' i, W i t = D (line 2 t) * transform 3 x (line 2 t) :=
    ((hd t).mul_right _).tsum_eq
  simp_rw [hw] at sum
  have full : HasSum (fun i => ((a i * kernel (x-u i) : ℝ):ℂ)) (average x D) := by
    unfold average
    convert sum.mul_left (1 / (2 * (Real.pi:ℂ))) using 1
    funext i
    exact (one_coeff ha hp i).symm
  simpa only [ofReal_re] using Complex.hasSum_re full

end Goldbach.Cubic.Mellin
end
end FileRieszSeries

section FileRieszContour
/-!
SPDX-License-Identifier: Apache-2.0

# 三阶核乘正则项的绝对收敛和固定闭带移线

矩形论证参考公开 project-zeros 的 P.M42665，定理 w604855。
在边界用可积函数控制，故只需要二次增长，不需要有界的对数导数。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin
open Complex MeasureTheory Filter Topology

variable {a b B C c x : ℝ} {H : ℂ → ℂ}

theorem slide (hab : a ≤ b) {f : ℂ → ℂ}
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (ha : Integrable fun t => f (line a t)) (hb : Integrable fun t => f (line b t))
    (hn : ∀ c : ℝ, a ≤ c → c ≤ b → ∀ t, ‖f (line c t)‖ ≤ B / (1+t^2)) :
    (∫ t : ℝ, f (line a t)) = ∫ t : ℝ, f (line b t) := by
  let U (t : ℝ) := ∫ c in a..b, f (line c t)
  let V (c R : ℝ) := ∫ t in (-R)..R, f (line c t)
  have boundary (R : ℝ) : U (-R) - U R + I • V b R - I • V a R = 0 := by
    refine integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-R⟩ ⟨b,R⟩ ?_
    intro s hs
    have h : s.re ∈ Set.uIcc a b := (mem_reProdIm.mp hs).1
    rw [Set.uIcc_of_le hab] at h
    exact (hd s h.1 h.2).differentiableWithinAt
  have hor (t : ℝ) : ‖U t‖ ≤ B / (1+t^2) * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [Set.uIoc_of_le hab] at hr
    exact hn r hr.1.le hr.2 t
  have hB : Tendsto (fun R : ℝ => B / (1+R^2) * |b-a|) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => 1+R^2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop two_ne_zero)
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := B)).div_atTop ht).mul_const |b-a|
  have up : Tendsto U atTop (𝓝 0) := squeeze_zero_norm hor hB
  have dn : Tendsto (fun R => U (-R)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun R => by simpa only [neg_sq] using hor (-R)) hB
  have vl : Tendsto (V a) atTop (𝓝 (∫ t : ℝ, f (line a t))) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have vr : Tendsto (V b) atTop (𝓝 (∫ t : ℝ, f (line b t))) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((dn.sub up).add (vr.const_smul I)).sub (vl.const_smul I)
  have he := tendsto_nhds_unique (hlim.congr boundary) tendsto_const_nhds
  simp only [sub_zero,zero_add,← smul_sub,smul_eq_zero,I_ne_zero,false_or,sub_eq_zero] at he
  exact he.symm

def Strip (H : ℂ → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ s : ℂ, 3/5 ≤ s.re → s.re ≤ 2 →
    DifferentiableAt ℂ H s ∧ ‖H s‖ ≤ C*(1+s.im^2)

def damp (x : ℝ) (H : ℂ → ℂ) (s : ℂ) := transform 3 x s * H s

theorem band_diff (hx : 0 < x) (hh : Strip H C)
    (s : ℂ) (hl : 3/5 ≤ s.re) (hr : s.re ≤ 2) :
    DifferentiableAt ℂ (damp x H) s :=
  (diff 3 hx (by linarith : 0 < s.re)).mul (hh.2 s hl hr).1

theorem line_re (c t : ℝ) : (line c t).re = c := by simp [line]
theorem line_im (c t : ℝ) : (line c t).im = t := by simp [line]

theorem band_norm (hx : 0 < x) (hh : Strip H C) (hl : 3/5 ≤ c) (hr : c ≤ 2) (t : ℝ) :
    ‖damp x H (line c t)‖ ≤ 16*C*x^(c+3)/(1+t^2) := by
  have h1 : 3/5 ≤ (line c t).re := by rwa [line_re]
  have h2 : (line c t).re ≤ 2 := by rwa [line_re]
  have hk := decay hx (by linarith : 1/2 ≤ (line c t).re)
  have hh' := (hh.2 _ h1 h2).2
  rw [line_re,line_im] at hk
  rw [line_im] at hh'
  rw [damp,norm_mul]
  refine (mul_le_mul hk hh' (norm_nonneg _) (by positivity)).trans_eq ?_
  have hpos : 0 < 1+t^2 := by positivity
  field_simp
  <;> ring

theorem band_int (hx : 0 < x) (hh : Strip H C) (hl : 3/5 ≤ c) (hr : c ≤ 2) :
    Integrable fun t => damp x H (line c t) := by
  have ht : Continuous fun t => damp x H (line c t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have he := band_diff hx hh (line c t) (by rwa [line_re]) (by rwa [line_re])
    exact he.continuousAt.comp (show ContinuousAt (line c) t by unfold line;fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (16*C*x^(c+3))).mono'
    ht.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [← div_eq_mul_inv]
  exact band_norm hx hh hl hr t

theorem moved (hx : 1 ≤ x) (hh : Strip H C) :
    ‖∫ t : ℝ, damp x H (line 2 t)‖ ≤ 16*C*x^(18/5:ℝ)*Real.pi := by
  have hp := zero_lt_one.trans_le hx
  have he := slide (f := damp x H) (B := 16*C*x^(2+3:ℝ)) (by norm_num : (3/5:ℝ) ≤ 2)
    (band_diff hp hh) (band_int hp hh le_rfl (by norm_num))
    (band_int hp hh (by norm_num) le_rfl) (by
      intro c hl hr t
      refine (band_norm hp hh hl hr t).trans ?_
      have hC := hh.1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith : c+3 ≤ 2+3)) (by positivity))
        (by positivity))
  rw [← he]
  have hn (t : ℝ) : ‖damp x H (line (3/5) t)‖ ≤
      16*C*x^(18/5:ℝ)*(1+t^2)⁻¹ := by
    rw [← div_eq_mul_inv,show (18/5:ℝ) = 3/5+3 by norm_num]
    exact band_norm hp hh le_rfl (by norm_num) t
  have hb := norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul (16*C*x^(18/5:ℝ))) (Eventually.of_forall hn)
  rwa [integral_const_mul,integral_univ_inv_one_add_sq] at hb

end Goldbach.Cubic.Mellin
end
end FileRieszContour

section FileRieszResidue
/-!
# 单极点的三阶 Riesz 估计

正则余项在闭带上移线，极点在原直线上变成平移一单位的四阶核。
推导显式常数，允许余项界依赖被计数的群元素。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin
open Complex MeasureTheory Filter

variable {ι : Type*} {a u : ι → ℝ} {x C : ℝ} {H : ℂ → ℂ}

theorem shift_one (t : ℝ) : line 1 t = line 2 t - 1 := by
  simp only [line,ofReal_one,ofReal_ofNat]
  ring

theorem quartic_int (hx : 0 < x) :
    Integrable fun t => transform 4 x (line 1 t) := by
  have ht : Continuous fun t => transform 4 x (line 1 t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have he := diff 4 hx (show 0 < (line 1 t).re by rw [line_re];norm_num)
    exact he.continuousAt.comp (show ContinuousAt (line 1) t by unfold line;fun_prop)
  refine (integrable hx (by norm_num : (1/2:ℝ) ≤ 2)).norm.mono'
    ht.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hp : 1 ≤ ‖line 2 t - 1‖ := by
    rw [← shift_one]
    exact (line_re 1 t).ge.trans (re_le_norm _)
  rw [shift_one,quartic,norm_div]
  exact div_le_self (norm_nonneg _) hp

theorem fourth (hx : 1 ≤ x) :
    1/(2*(Real.pi:ℂ)) * (∫ t : ℝ, transform 4 x (line 1 t)) =
      (((x-1)^4 / 24 : ℝ):ℂ) := by
  have hp := zero_lt_one.trans_le hx
  have h := inversion (by decide : 0 < 4) hp zero_lt_one zero_lt_one (quartic_int hp)
  simpa [cut,max_eq_left (sub_nonneg.mpr hx),Nat.factorial] using h

def withPole (r : ℝ) (H : ℂ → ℂ) (s : ℂ) : ℂ := r/(s-1) + H s

theorem split_average (r : ℝ) (hx : 1 ≤ x) (hh : Strip H C) :
    average x (withPole r H) = ((r*((x-1)^4/24) : ℝ):ℂ) +
      1/(2*(Real.pi:ℂ)) * (∫ t : ℝ, damp x H (line 2 t)) := by
  have hp := zero_lt_one.trans_le hx
  have he (t : ℝ) : withPole r H (line 2 t) * transform 3 x (line 2 t) =
      (r:ℂ) * transform 4 x (line 1 t) + damp x H (line 2 t) := by
    rw [shift_one,quartic,withPole,damp]
    ring
  have hP := (quartic_int hp).const_mul (r:ℂ)
  have hR := band_int hp hh (by norm_num : (3/5:ℝ) ≤ 2) le_rfl
  unfold average
  simp_rw [he]
  rw [integral_add hP hR,integral_const_mul,mul_add,mul_left_comm _ (r:ℂ),fourth hx,
    ofReal_mul]

theorem remainder (hx : 1 ≤ x) (hh : Strip H C) :
    ‖1/(2*(Real.pi:ℂ)) * (∫ t : ℝ, damp x H (line 2 t))‖ ≤ 8*C*x^(18/5:ℝ) := by
  rw [norm_mul,norm_div,norm_one,norm_mul,norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left (moved hx hh) (by positivity)).trans_eq ?_
  have hp := Real.pi_pos
  field_simp
  ring

theorem fourth_error (hx : 1 ≤ x) :
    |(x-1)^4/24 - x^4/24| ≤ x^(18/5:ℝ) := by
  have ha : (x-1)^4 ≤ x^4 := pow_le_pow_left₀ (sub_nonneg.mpr hx) (by linarith) 4
  rw [abs_of_nonpos (by linarith : (x-1)^4/24 - x^4/24 ≤ 0)]
  have he : x^3 ≤ x^(18/5:ℝ) := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num : ((3:ℕ):ℝ) ≤ 18/5)
  refine le_trans ?_ he
  nlinarith [sq_nonneg (x-1),show 0 ≤ x^3 by positivity]

theorem estimated (r : ℝ) (hh : Strip H C) :
    Estimate (fun y => (average y (withPole r H)).re) r (8*C + |r|) := by
  intro x hx
  let E := 1/(2*(Real.pi:ℂ)) * (∫ t : ℝ, damp x H (line 2 t))
  have hE : |E.re| ≤ 8*C*x^(18/5:ℝ) := (abs_re_le_norm E).trans (remainder hx hh)
  change |(average x (withPole r H)).re - r*x^4/24| ≤ _
  rw [split_average r hx hh,add_re,ofReal_re]
  change |r*((x-1)^4/24) + E.re - r*x^4/24| ≤ _
  rw [show r*((x-1)^4/24) + E.re - r*x^4/24 =
    E.re + r*((x-1)^4/24 - x^4/24) by ring,add_mul]
  refine (abs_add_le _ _).trans (add_le_add hE ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (fourth_error hx) (abs_nonneg r)

def Expansion (a u : ι → ℝ) (r : ℝ) : Prop :=
  ∃ (H : ℂ → ℂ) (C : ℝ), Strip H C ∧ Right a u (withPole r H)

theorem smooth_of_expansion [Countable ι] {r : ℝ} (ha : ∀ i, a i ≠ 0 → 0 < u i)
    (he : Expansion a u r) : ∃ (C : ℝ), 0 ≤ C ∧ ∃ S, Smooth a u S ∧ Estimate S r C := by
  obtain ⟨H,C,hh,hd⟩ := he
  have hc := hh.1
  exact ⟨8*C+|r|,by positivity,_,invert ha hd,estimated r hh⟩

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem smoothed (he : ∀ K σ, Expansion (weight sh K σ) normPower (Fintype.card G : ℝ)⁻¹) :
    Smoothed sh := by
  intro K
  have h (σ : G) := smooth_of_expansion (a := weight sh K σ) (u := normPower)
    (fun i hi => by
      obtain ⟨hp,_,hj⟩ := support hi
      exact (by norm_num : (0:ℝ) < 2).trans_le (limits hp hj).1) (he K σ)
  choose C hc hs using h
  refine ⟨∑ σ, C σ,Finset.sum_nonneg (fun σ _ => hc σ),?_⟩
  intro σ
  obtain ⟨S,hS,ht⟩ := hs σ
  refine ⟨S,hS,?_⟩
  intro x hx
  have hle : C σ ≤ ∑ g, C g := Finset.single_le_sum
    (f := C) (fun g _ => hc g) (Finset.mem_univ σ)
  exact (ht x hx).trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem counted_of_expansion (hn : ∀ c p, 0 ≤ sh c p)
    (he : ∀ K σ, Expansion (weight sh K σ) normPower (Fintype.card G : ℝ)⁻¹) :
    Effective sh :=
  effective hn (smoothed he)

end Goldbach.Cubic.Mellin
end
end FileRieszResidue

section FileRieszTail
/-!
# 去掉和补回高次素数幂

不作各惯性度的逐项配对。二次及以上的幂在更宽的半平面绝对收敛，
其和在所需闭带上一致有界。素数一次项另作转接。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin
open Complex Filter

variable {ι : Type*} {A B : ℝ} {f g : ℂ → ℂ}

theorem Strip.add (hf : Strip f A) (hg : Strip g B) : Strip (fun z => f z + g z) (A+B) := by
  refine ⟨add_nonneg hf.1 hg.1,?_⟩
  intro z hl hr
  obtain ⟨df,bf⟩ := hf.2 z hl hr
  obtain ⟨dg,bg⟩ := hg.2 z hl hr
  exact ⟨df.add dg,(norm_add_le _ _).trans ((add_le_add bf bg).trans_eq (add_mul _ _ _).symm)⟩

theorem Strip.scale (hf : Strip f A) (c : ℂ) : Strip (fun z => c * f z) (‖c‖*A) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.1,?_⟩
  intro z hl hr
  obtain ⟨df,bf⟩ := hf.2 z hl hr
  exact ⟨df.const_mul c,by rw [norm_mul,mul_assoc];exact mul_le_mul_of_nonneg_left bf (norm_nonneg _)⟩

theorem Strip.neg (hf : Strip f A) : Strip (fun z => -f z) A := by
  refine ⟨hf.1,?_⟩
  intro z hl hr
  exact ⟨(hf.2 z hl hr).1.neg,by rw [norm_neg];exact (hf.2 z hl hr).2⟩

theorem Strip.sum {P : ι → ℂ → ℂ} {C : ι → ℝ}
    (s : Finset ι) (hp : ∀ i, Strip (P i) (C i)) :
    Strip (fun z => ∑ i ∈ s, P i z) (∑ i ∈ s, C i) := by
  refine ⟨Finset.sum_nonneg fun i _ => (hp i).1,?_⟩
  intro z hl hr
  constructor
  · exact DifferentiableAt.fun_sum fun i _ => ((hp i).2 z hl hr).1
  · rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun i _ => ((hp i).2 z hl hr).2

theorem Strip.tsum {P : ι → ℂ → ℂ} {C : ι → ℝ}
    (hc : Summable C) (h0 : ∀ i, 0 ≤ C i) (hd : ∀ i, Differentiable ℂ (P i))
    (hp : ∀ i (s : ℂ), 7/12 < s.re → ‖P i s‖ ≤ C i) :
    Strip (fun z => ∑' i, P i z) (∑' i, C i) := by
  have hn : 0 ≤ ∑' i, C i := tsum_nonneg h0
  have hu : IsOpen {s : ℂ | 7/12 < s.re} := isOpen_lt continuous_const continuous_re
  have diff := Complex.differentiableOn_tsum_of_summable_norm (F := P) hc
    (fun i => (hd i).differentiableOn) hu hp
  refine ⟨hn,?_⟩
  intro z hl _
  have h : 7/12 < z.re := by linarith
  refine ⟨diff.differentiableAt (hu.mem_nhds h),?_⟩
  exact (tsum_of_norm_bounded hc.hasSum fun i => hp i z h).trans
    (le_mul_of_one_le_right hn (le_add_of_nonneg_right (sq_nonneg z.im)))

section Higher
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {sh : G → ℕ → ℝ} {K : ℕ} {σ : G} {q : ℕ × ℕ}

def remainderWeight (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (q : ℕ × ℕ) :=
  if q.2 = 1 then 0 else weight sh K σ q

def higher (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (q : ℕ × ℕ) (s : ℂ) :=
  coeff (remainderWeight sh K σ) normPower s q

def bound (n : ℕ) (q : ℕ × ℕ) : ℝ :=
  (20*(n:ℝ)*(q.1:ℝ)^(-21/20:ℝ)) * ((2:ℝ)^(-1/30:ℝ))^q.2

theorem bound_nn (n : ℕ) (q : ℕ × ℕ) : 0 ≤ bound n q := by
  unfold bound
  positivity

theorem bound_sum (n : ℕ) : Summable (bound n) := by
  have hp : Summable (fun p : ℕ => 20*(n:ℝ)*(p:ℝ)^(-21/20:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-21/20:ℝ) < -1)).mul_left _
  have hj := summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^(-1/30:ℝ))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  exact hp.mul_of_nonneg hj (fun p => by dsimp;positivity) (fun j => by dsimp;positivity)

theorem remainder_support (he : remainderWeight sh K σ q ≠ 0) :
    q.1.Prime ∧ 2 ≤ q.2 ∧ remainderWeight sh K σ q = weight sh K σ q := by
  have hj : q.2 ≠ 1 := fun h => he (ite_eq_left h)
  have eq : remainderWeight sh K σ q = weight sh K σ q := ite_eq_right hj
  obtain ⟨hp,_,hl⟩ := support (eq ▸ he : weight sh K σ q ≠ 0)
  exact ⟨hp,by omega,eq⟩

theorem higher_diff (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (q : ℕ × ℕ) :
    Differentiable ℂ (higher sh K σ q) := by
  by_cases he : remainderWeight sh K σ q = 0
  · have hz : higher sh K σ q = fun _ => 0 := by
      funext s
      simp [higher,coeff,he]
    rw [hz]
    exact differentiable_const _
  obtain ⟨hp,hj,_⟩ := remainder_support he
  have h : 0 < normPower q := (by norm_num : (0:ℝ) < 2).trans_le
    (limits hp (by omega)).1
  exact (differentiable_id.neg.const_cpow
    (Or.inl (ofReal_ne_zero.mpr h.ne'))).const_mul (remainderWeight sh K σ q : ℂ)

theorem upper_weight (hn : ∀ c p, 0 ≤ sh c p) (hu : ∀ c p, sh c p ≤ 1)
    (K : ℕ) (σ : G) (q : ℕ × ℕ) :
    |weight sh K σ q| ≤ Real.log q.1 * (Fintype.card G:ℝ) := by
  rw [abs_of_nonneg (weight_pos hn K σ q)]
  unfold weight
  split
  · refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
    calc
      _ ≤ ∑ _g : G, (1:ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => hn i _)).trans ?_
        exact Finset.sum_le_sum fun c _ => hu c _
      _ = _ := by simp
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem tail_factor {p t : ℝ} {j : ℕ} (hp : 2 ≤ p) (ht : 7/12 < t) (hj : 2 ≤ j) :
    (p^j)^(-t) ≤ p^(-11/10:ℝ) * ((2:ℝ)^(-1/30:ℝ))^j := by
  have h : 1 ≤ p := by linarith
  have h' := zero_lt_one.trans_le h
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  rw [← Real.rpow_natCast_mul h'.le,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ p^((-11/10:ℝ)+(-1/30:ℝ)*j) :=
      Real.rpow_le_rpow_of_exponent_le h (by nlinarith)
    _ ≤ _ := by
      rw [Real.rpow_add h']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hp
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))) (by positivity)

theorem higher_norm (hn : ∀ c p, 0 ≤ sh c p) (hu : ∀ c p, sh c p ≤ 1)
    (K : ℕ) (σ : G) (q : ℕ × ℕ) (s : ℂ) (hs : 7/12 < s.re) :
    ‖higher sh K σ q s‖ ≤ bound (Fintype.card G) q := by
  by_cases he : remainderWeight sh K σ q = 0
  · simpa [higher,coeff,he] using bound_nn (Fintype.card G) q
  obtain ⟨hp,hj,eq⟩ := remainder_support he
  have hp' : (2:ℝ) ≤ q.1 := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < q.1 := by linarith
  have h : 0 < normPower q := pow_pos hp0 _
  rw [higher,coeff,eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos h,neg_re]
  have hl := Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ) < 1/20)
  refine (mul_le_mul ((upper_weight hn hu K σ q).trans
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))) (tail_factor hp' hs hj)
    (by positivity) (by positivity)).trans_eq ?_
  have heq : (q.1:ℝ)^(-21/20:ℝ) = (q.1:ℝ)^(1/20:ℝ) * (q.1:ℝ)^(-11/10:ℝ) := by
    rw [← Real.rpow_add hp0]
    norm_num
  rw [bound,heq]
  ring

theorem higher_strip (hn : ∀ c p, 0 ≤ sh c p) (hu : ∀ c p, sh c p ≤ 1) (K : ℕ) (σ : G) :
    Strip (fun s => ∑' q, higher sh K σ q s) (∑' q, bound (Fintype.card G) q) :=
  Strip.tsum (bound_sum _) (bound_nn _) (higher_diff sh K σ) (higher_norm hn hu K σ)

end Higher
end Goldbach.Cubic.Mellin
end
end FileRieszTail

section FileRieszFirst
/-!
SPDX-License-Identifier: Apache-2.0

# 只需一次素数的余项展开

有限修改与复线性组合改写自 OpenAI/math 的 PeriodRelationsFrobenius
中 CharacterSums.BoundaryAt 的相应证明。此处的余项还需在闭带上满足增长界。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin
open Complex Filter
open scoped Classical

def atom (w : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  w p * Real.log p.val * Complex.exp (-s * Real.log p.val)

def First (w : Nat.Primes → ℂ) (r : ℂ) : Prop :=
  ∃ (H : ℂ → ℂ) (C : ℝ), Strip H C ∧ ∀ s : ℂ, s.re = 2 →
    HasSum (fun p => atom w p s) (r/(s-1) + H s)

variable {w v : Nat.Primes → ℂ} {r : ℂ}

theorem atom_bounded (w : Nat.Primes → ℂ) (p : Nat.Primes) :
    Strip (atom w p) ‖w p * (Real.log p.val:ℂ)‖ := by
  refine ⟨norm_nonneg _,?_⟩
  intro s hl _
  constructor
  · unfold atom
    fun_prop
  · rw [atom,norm_mul,Complex.norm_exp]
    have hp : (-s*(Real.log p.val:ℂ)).re ≤ 0 := by
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_re]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_natCast_nonneg _)
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.mpr hp).trans
      (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _)

theorem First.congr (h : First w r) (e : w =ᶠ[cofinite] v) : First v r := by
  obtain ⟨H,C,hH,hs⟩ := h
  have ht : {p | ¬w p = v p}.Finite := e
  let d (p : Nat.Primes) := v p - w p
  have hd := Strip.sum (P := atom d) (C := fun p => ‖d p * (Real.log p.val:ℂ)‖)
    ht.toFinset (atom_bounded d)
  refine ⟨_,_,hH.add hd,?_⟩
  intro s h2
  rw [← add_assoc]
  refine ((hs s h2).add (hasSum_sum_of_ne_finset_zero
    (f := fun p => atom d p s) (fun p hp => ?_))).congr_fun fun p => ?_
  · have he : w p = v p := by
      by_contra hn
      exact hp (ht.mem_toFinset.mpr hn)
    simp [atom,d,he]
  · unfold atom d
    ring

theorem First.linear {I : Type*} [Fintype I] {W : I → Nat.Primes → ℂ} {a : I → ℂ}
    (h : ∀ i, First (W i) (a i)) (c : I → ℂ) :
    First (fun p => ∑ i, c i * W i p) (∑ i, c i * a i) := by
  choose H C hH hs using h
  have hstrip := Strip.sum (P := fun i z => c i * H i z) (C := fun i => ‖c i‖ * C i)
    Finset.univ (fun i => (hH i).scale (c i))
  refine ⟨_,_,hstrip,?_⟩
  intro s h2
  simpa only [mul_add,mul_assoc,mul_div_assoc,atom,Finset.sum_add_distrib,
    Finset.sum_div,Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun i _ => (hs i s h2).mul_left (c i))

theorem First.scale (h : First w r) (c : ℂ) : First (fun p => c * w p) (c*r) := by
  obtain ⟨H,C,hH,hs⟩ := h
  refine ⟨_,_,hH.scale c,?_⟩
  intro s h2
  simpa only [atom,mul_add,mul_assoc,mul_div_assoc] using (hs s h2).mul_left c

section Power
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

def above (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (p : Nat.Primes) : ℂ :=
  if K < p.val then sh σ p.val else 0

omit [Group G] [Fintype G] [DecidableEq G] in
theorem restrict_first {σ : G} (h : First (fun p => (sh σ p.val : ℂ)) r) (K : ℕ) :
    First (above sh K σ) r := by
  apply h.congr
  have ht : {p : Nat.Primes | p.val ≤ K}.Finite :=
    (Set.finite_Iic K).preimage Subtype.val_injective.injOn
  filter_upwards [ht.compl_mem_cofinite] with p hp
  have hk : K < p.val := lt_of_not_ge hp
  exact (ite_eq_left hk).symm

def firstWeight (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (q : ℕ × ℕ) :=
  if q.2 = 1 then weight sh K σ q else 0

theorem at_prime (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (p : Nat.Primes) (s : ℂ) :
    atom (above sh K σ) p s = coeff (firstWeight sh K σ) normPower s (p.val,1) := by
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  rw [coeff,show normPower (p.val,1) = (p.val:ℝ) by simp [normPower],
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),← Complex.ofReal_log hp.le,
    mul_comm _ (-s)]
  by_cases hk : K < p.val
  · simp [firstWeight,weight,p.property,hk,atom,above,Finset.sum_filter,mul_comm]
  · simp [firstWeight,weight,hk,atom,above]

theorem on_primes (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (s z : ℂ)
    (h : HasSum (fun p => atom (above sh K σ) p s) z) :
    HasSum (coeff (firstWeight sh K σ) normPower s) z := by
  let j (p : Nat.Primes) := (p.val,(1:ℕ))
  have hi : Function.Injective j := fun _ _ he => Subtype.ext (congrArg Prod.fst he)
  have ho (q : ℕ × ℕ) (hq : q ∉ Set.range j) :
      coeff (firstWeight sh K σ) normPower s q = 0 := by
    suffices firstWeight sh K σ q = 0 by rw [coeff,this,ofReal_zero,zero_mul]
    by_cases e : q.2 = 1
    · by_contra hne
      have hw : weight sh K σ q ≠ 0 := by simpa [firstWeight,e] using hne
      exact hq ⟨⟨q.1,(support hw).1⟩,Prod.ext rfl e.symm⟩
    · exact ite_eq_right e
  exact (hi.hasSum_iff ho).mp (h.congr_fun fun p => (at_prime sh K σ p s).symm)

theorem expand {σ : G} {ρ : ℝ} (hn : ∀ c p, 0 ≤ sh c p) (hu : ∀ c p, sh c p ≤ 1)
    (h : First (fun p => (sh σ p.val : ℂ)) ρ) (K : ℕ) :
    Expansion (weight sh K σ) normPower ρ := by
  obtain ⟨H,C,hH,hs⟩ := restrict_first h K
  refine ⟨_,_,hH.add (higher_strip hn hu K σ),?_⟩
  intro t
  let s := line 2 t
  have hp : 7/12 < s.re := by unfold s;rw [line_re];norm_num
  have h1 := on_primes sh K σ s _ (hs s (line_re _ _))
  have h2 : Summable (fun q => higher sh K σ q s) :=
    (bound_sum _).of_norm_bounded (fun q => higher_norm hn hu K σ q s hp)
  rw [withPole,← add_assoc]
  refine (h1.add h2.hasSum).congr_fun fun q => ?_
  by_cases he : q.2 = 1 <;> simp [higher,coeff,firstWeight,remainderWeight,he,s]

theorem effective_of_first (hn : ∀ c p, 0 ≤ sh c p) (hu : ∀ c p, sh c p ≤ 1)
    (h : ∀ σ, First (fun p => (sh σ p.val : ℂ)) ((Fintype.card G:ℂ)⁻¹)) :
    Effective sh := by
  apply counted_of_expansion hn
  intro K σ
  apply expand hn hu _ K
  simpa using h σ

end Power
end Goldbach.Cubic.Mellin
end
end FileRieszFirst

section FileRieszHecke
/-!
SPDX-License-Identifier: Apache-2.0

# 一次素数的 Hecke 展开

分母下界与单位置误差改自 OpenAI/math 在 0a7d702ba75db81ba09de7600adeefcd637588c1
的 B05 公开移植 PrimesSelect。给出覆盖整个目标闭带的统一常数，
并以一般的正则化函数为输入把负对数导数接到实部二的直线上。
-/

noncomputable section
namespace Goldbach.Cubic.Mellin.Hecke
open Filter OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius.CharacterSums
open Arith.Prime.PIT.Analytic (normReal norm_two norm_eq norm_pos card_bound)
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] (χ : CFT.Hecke K)

private def floorDen : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))

private lemma floorDen_pos : 0 < floorDen :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

private lemma floorDen_le_d (v : FinPlace K) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    floorDen ≤ ‖d χ v s‖ := by
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  exact sub_le_iff_le_add.mpr (h.trans (by
    gcongr
    exact (x_bound χ v hs).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (norm_two v) (by norm_num))))

private lemma place_bound {ε : ℝ} (hε : 0 < ε) (v : FinPlace K) {s : ℂ}
    (hs : 1 / 2 + 2 * ε ≤ s.re) :
    ‖error χ v s‖ ≤ 1 / ε / floorDen * (v.resPrime.val : ℝ) ^ (-1 - 2 * ε) := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have hl := floorDen_pos
  have hv := norm_pos v
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ ε / ε * (normReal v ^ (-(1 / 2 + 2 * ε))) ^ j / floorDen := by
      gcongr
      · exact Real.log_le_rpow_div hv.le hε
      · exact x_bound χ v hs
      · exact floorDen_le_d χ v (by linarith)
    _ = 1 / ε / floorDen * normReal v ^ (ε + -(1 / 2 + 2 * ε) * (j : ℝ)) := by
      rw [Real.rpow_add hv, Real.rpow_mul_natCast hv.le]; ring
    _ ≤ _ := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
        (by positivity)
      unfold j
      split
      · next h => rw [h]; push_cast; linarith
      · have : 2 ≤ (v.f : ℝ) := by
          exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        nlinarith

private def cap (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  Module.finrank ℚ K * (1/(1/24:ℝ)/floorDen * (p.val:ℝ)^(-1-2*(1/24:ℝ)))

private lemma cap_positive (p : Nat.Primes) : 0 ≤ cap K p := by
  unfold cap
  have : 0 < floorDen := floorDen_pos
  positivity

private lemma cap_sum : Summable (cap K) :=
  (((Real.summable_nat_rpow.mpr (by norm_num : (-1-2*(1/24:ℝ)) < -1)).subtype
    Nat.Prime).mul_left (1/(1/24:ℝ)/floorDen)).mul_left (Module.finrank ℚ K : ℝ)

private lemma bounded (p : Nat.Primes) (s : ℂ) (hs : 7/12 < s.re) :
    ‖term χ p s‖ ≤ cap K p := by
  let D := 1/(1/24:ℝ)/floorDen * (p.val:ℝ)^(-1-2*(1/24:ℝ))
  refine (norm_sum_le_of_le _ (n := fun _ => D) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    have h := place_bound χ (by norm_num : (0:ℝ) < 1/24) v
      (by linarith : 1/2+2*(1/24:ℝ) ≤ s.re)
    rw [he] at h
    exact h
  rw [Finset.sum_const,nsmul_eq_mul]
  have := floorDen_pos
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold D;positivity)

private lemma term_diff (p : Nat.Primes) :
    DifferentiableOn ℂ (term χ p) {s : ℂ | 7/12 < s.re} := by
  refine DifferentiableOn.fun_sum fun v _ => ?_
  have hx : Differentiable ℂ (x χ v) :=
    (differentiable_const _).mul ((differentiable_id.neg.mul (differentiable_const _)).cexp)
  have hd : Differentiable ℂ (d χ v) := (differentiable_const _).add hx.neg
  have hn : Differentiable ℂ (fun z => (Real.log (normReal v) : ℂ) *
      (x χ v z) ^ (if v.f = 1 then 2 else 1 : ℕ)) :=
    (differentiable_const _).mul (hx.pow _)
  refine hn.differentiableOn.div hd.differentiableOn ?_
  intro z (hz : 7/12 < z.re)
  exact norm_pos_iff.mp (floorDen_pos.trans_le (floorDen_le_d χ v (by linarith)))

theorem strip_error : ∃ C, Strip (E χ) C := by
  have hu : IsOpen {s : ℂ | 7/12 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hn : 0 ≤ ∑' p, cap K p := tsum_nonneg (cap_positive (K := K))
  have hd := Complex.differentiableOn_tsum_of_summable_norm (F := term χ)
    cap_sum (term_diff χ) hu (bounded χ)
  refine ⟨_,hn,?_⟩
  intro s hl _
  have ht : 7/12 < s.re := by linarith
  refine ⟨hd.differentiableAt (hu.mem_nhds ht),?_⟩
  exact (tsum_of_norm_bounded cap_sum.hasSum fun p => bounded χ p s ht).trans
    (le_mul_of_one_le_right hn (le_add_of_nonneg_right (sq_nonneg s.im)))

def principal (χ : CFT.Hecke K) : ℂ := if χ = 1 then 1 else 0

theorem correction {Z : ℂ → ℂ} (he : ∀ z : ℂ, 1 < z.re →
      Z z = (if χ = 1 then z-1 else 1) * χ.L ∅ z)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (L χ)⁻¹ s = principal χ/(s-1) - logDeriv Z s := by
  let P (z : ℂ) := if χ = 1 then z-1 else 1
  have hp (z : ℂ) (hz : 1 < z.re) : P z ≠ 0 := by
    have hn : z ≠ 1 := by rintro rfl;simp at hz
    unfold P
    split
    · exact sub_ne_zero.mpr hn
    · exact one_ne_zero
  have hu : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : Z =ᶠ[𝓝 s] P * (L χ) := by
    filter_upwards [hu.mem_nhds hs]
      with z hz
    exact he z hz
  have hl : L χ s ≠ 0 := χ.L_ne_proof ∅ s hs
  have ha : DifferentiableAt ℂ (L χ) s :=
    (χ.L_analytic_proof ∅ s (by intro _ he';rw [he'] at hs;simp at hs)).differentiableAt
  have hpd : DifferentiableAt ℂ P s := by
    by_cases h : χ = 1
    · simp only [P,ite_eq_left h]
      fun_prop
    · simp only [P,ite_eq_right h]
      fun_prop
  have hz : Z s ≠ 0 := heq.eq_of_nhds.symm ▸ mul_ne_zero (hp s hs) hl
  have hd : DifferentiableAt ℂ Z s := (hpd.mul ha).congr_of_eventuallyEq heq
  have hid : (L χ)⁻¹ =ᶠ[𝓝 s] P / Z := by
    filter_upwards [hu.mem_nhds hs,heq]
      with z hz' he'
    rw [Pi.inv_apply,Pi.div_apply,he',Pi.mul_apply,← one_div]
    simpa only [mul_one] using (mul_div_mul_left (1:ℂ) (L χ z) (hp z hz')).symm
  rw [(logDeriv_congr_nhds hid).eq_of_nhds,logDeriv_div s (hp s hs) hz hpd hd]
  by_cases h : χ = 1
  · simp [P,principal,h,logDeriv_apply]
  · simp [P,principal,h,logDeriv_apply]

theorem first_character {Z : ℂ → ℂ} {C : ℝ} (he : ∀ s : ℂ, 1 < s.re →
      Z s = (if χ = 1 then s-1 else 1) * χ.L ∅ s)
    (hd : Strip (logDeriv Z) C) :
    First (PeriodRelations.Frobenius.CharacterSums.weight χ) (principal χ) := by
  letI : Thesis.LTheory := @Thesis.assemblyStepLTheory
  obtain ⟨B,hB⟩ := strip_error χ
  refine ⟨_,_,hd.neg.add hB.neg,?_⟩
  intro s hs
  have ht : 1 < s.re := by linarith
  have h := F_sum χ ht
  rw [F,correction χ he ht,sub_eq_add_neg,sub_eq_add_neg,add_assoc] at h
  exact h

end Goldbach.Cubic.Mellin.Hecke
end
end FileRieszHecke

section FileRieszEffective
/-!
SPDX-License-Identifier: Apache-2.0

# 按群元素计数的有效误差

沿用 project-zeros P.M88766 的计数约定，包含所有有理素数幂。
从 B05 的同一循环特征族、单项无零与 Tate 积分的闭带估计推出，
没有把分布误差或任意群的 Artin 整性作为额外输入。
-/

noncomputable section
namespace Goldbach.Cubic
open Filter Module NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

namespace Mellin

variable {K : Type} [Field K] [NumberField K]

theorem from_character (χ : CFT.Hecke K) (Z : ℂ → ℂ)
    (ha : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Z z)
    (he : ∀ z : ℂ, 1 < z.re → Z z = (if χ = 1 then z-1 else 1) * CharacterSums.L χ z)
    (hn : ∀ z : ℂ, 1/2 < z.re → Z z ≠ 0) :
    First (CharacterSums.weight χ) (Hecke.principal χ) := by
  obtain ⟨C,hC⟩ := HeckeGrowth.strip χ ha he hn
  exact Hecke.first_character χ (Z := Z) (C := C) he hC

theorem from_family (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (g : Gal(M/ℚ)) :
    First (fun p => (primeShare M g p.val:ℂ)) ((Fintype.card Gal(M/ℚ):ℂ)⁻¹) := by
  obtain ⟨L,hL,I,hI,χ,c,Z,hc,hp,hZ⟩ := HeckeFamily.frobExpansion M g
  have hfirst (i : I) : First (CharacterSums.weight (χ i)) (Hecke.principal (χ i)) :=
    from_character _ (Z i) (hZ i).1 (hZ i).2.1 (hZ i).2.2
  have hw := (First.linear hfirst c).scale ((finrank ℚ M:ℂ)⁻¹)
  have hmain : (∑ i, c i * Hecke.principal (χ i)) = 1 := by
    simpa only [Hecke.principal,mul_ite,mul_zero,mul_one] using hc
  rw [hmain,mul_one] at hw
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  refine hw.congr ?_
  have hM : (finrank ℚ M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Module.finrank_pos (R := ℚ) (M := M)).ne'
  filter_upwards [hp,Shares.eventually_share g] with p he hmass
  rw [he,hmass,inv_mul_cancel_left₀ hM]

end Mellin

theorem prime_effective (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] :
    Effective (primeShare M) :=
  Mellin.effective_of_first (fun c p => (Shares.bounds c p).1)
    (fun c p => (Shares.bounds c p).2) (Mellin.from_family M)

theorem power_error (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (K : ℕ) :
    ∃ C : ℝ, ∀ σ : Gal(M/ℚ), ∀ x : ℝ, 1 ≤ x →
      |(∑ p ∈ Finset.Iic ⌊x⌋₊ with p.Prime ∧ K < p,
          ∑ j ∈ Finset.Icc 1 ⌊x⌋₊ with ((p:ℝ)^j ≤ x),
            Real.log p * ∑ g ∈ Finset.univ.filter (fun g : Gal(M/ℚ) => g^j = σ),
              primeShare M g p) - x / Fintype.card Gal(M/ℚ)| ≤ C*x^(9/10:ℝ) :=
  prime_effective M K

end Goldbach.Cubic
end
end FileRieszEffective

section FileRieszPrimes
/-!
SPDX-License-Identifier: Apache-2.0

# 有理素数一次项的有效 Chebotarev 估计

同一个闭带展开已经把一次项和高次项分开。直接在一次项上去平滑，
因此不需要另数平方和更高次的贡献。系数是给定群元在上方素理想中的比例。
-/

noncomputable section
namespace Goldbach.Cubic.Primes
open NumberField Mellin
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {sh : G → ℕ → ℝ} {K : ℕ} {σ : G} {q : ℕ × ℕ}

/-- 只取一次幂的加权和。原点左侧由自然数下取整的约定给出零。 -/
def theta (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊x⌋₊ with p.Prime ∧ K < p, Real.log p * sh σ p

/-- 一次项支撑的直接描述。 -/
theorem supported (hw : firstWeight sh K σ q ≠ 0) :
    q.1.Prime ∧ K < q.1 ∧ q.2 = 1 := by
  have hj : q.2 = 1 := by
    by_contra hn
    exact hw (ite_eq_right hn)
  rw [firstWeight,ite_eq_left hj] at hw
  exact ⟨(support hw).1,(support hw).2.1,hj⟩

/-- 对非负的比例函数，一次项也是非负的。 -/
theorem positive (hs : ∀ g p, 0 ≤ sh g p) (K : ℕ) (σ : G) (q : ℕ × ℕ) :
    0 ≤ firstWeight sh K σ q := by
  unfold firstWeight
  split
  · exact weight_pos hs K σ q
  · exact le_rfl

/-- 逐个底素数把二元索引的截断和还原为有限和。 -/
theorem counted_first (sh : G → ℕ → ℝ) (K : ℕ) (σ : G) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun q => if normPower q ≤ x then firstWeight sh K σ q else 0)
      (theta sh K σ x) := by
  let j (n : ℕ) := (n,(1:ℕ))
  let f (q : ℕ × ℕ) := if normPower q ≤ x then firstWeight sh K σ q else 0
  have hi : Function.Injective j := fun _ _ e => congrArg Prod.fst e
  have hz (q : ℕ × ℕ) (hq : q ∉ Set.range j) : f q = 0 := by
    have hn : q.2 ≠ 1 := fun he => hq ⟨q.1,Prod.ext rfl he.symm⟩
    simp [f,firstWeight,hn]
  apply (hi.hasSum_iff hz).mp
  have he : theta sh K σ x = ∑ n ∈ Finset.Iic ⌊x⌋₊, f (j n) := by
    rw [theta,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hle : normPower (j n) ≤ x := by
      simpa [j,normPower] using (Nat.le_floor_iff hx).mp (Finset.mem_Iic.mp hn)
    rw [show f (j n) = firstWeight sh K σ (j n) from ite_eq_left hle]
    by_cases hp : n.Prime ∧ K < n
    · simp [j,firstWeight,weight,hp.1,hp.2,Finset.sum_filter]
    · simp [j,firstWeight,weight,hp]
  rw [he]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hh : ¬ normPower (j n) ≤ x := by
    simp only [j,normPower,pow_one]
    exact fun h => hn (Finset.mem_Iic.mpr (Nat.le_floor h))
  exact ite_eq_right hh

/-- 一次项的狄利克雷级数。剔除小素数只需有限次修正。 -/
theorem expansion {r : ℝ} (h : First (fun p => (sh σ p.val : ℂ)) r) (K : ℕ) :
    Expansion (firstWeight sh K σ) normPower r := by
  obtain ⟨H,C,hH,hs⟩ := restrict_first h K
  refine ⟨H,C,hH,?_⟩
  exact fun t => on_primes sh K σ (line 2 t) _ (hs _ (line_re 2 t))

/-- 去平滑给出单个群元的误差。 -/
theorem one_error {r : ℝ} (hn : ∀ g p, 0 ≤ sh g p)
    (h : First (fun p => (sh σ p.val : ℂ)) r) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 2 ≤ x → |theta sh K σ x - r*x| ≤ A * scale x := by
  have ha (q : ℕ × ℕ) (hq : firstWeight sh K σ q ≠ 0) : 0 < normPower q := by
    obtain ⟨hp,_,hj⟩ := supported hq
    simpa only [normPower,hj,pow_one] using (Nat.cast_pos.mpr hp.pos : (0:ℝ) < q.1)
  obtain ⟨C,hC,S,hS,hE⟩ := smooth_of_expansion ha (expansion h K)
  refine ⟨max 0 (3*r/16 + toll C),le_max_left _ _,?_⟩
  intro x hx
  have hx' : 0 ≤ x := by linarith
  exact (desmooth (positive hn K σ) hS (counted_first sh K σ hx') hC hE hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx' _))

/-- 群元只有有限多个，对全部一次素数计数可取同一个常数。 -/
theorem uniform_error (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ : Gal(M/ℚ), ∀ x : ℝ, 2 ≤ x →
      |theta (primeShare M) K σ x - x / Fintype.card Gal(M/ℚ)| ≤ A*x^(9/10:ℝ) := by
  let r := (Fintype.card Gal(M/ℚ):ℝ)⁻¹
  have hf (σ : Gal(M/ℚ)) : First (fun p => (primeShare M σ p.val:ℂ)) r := by
    simpa [r] using from_family M σ
  have he (σ : Gal(M/ℚ)) := one_error (fun g p => (Shares.bounds g p).1) (hf σ) K
  choose A hA hbound using he
  refine ⟨∑ g, A g,Finset.sum_nonneg (fun g _ => hA g),?_⟩
  intro σ x hx
  rw [div_eq_mul_inv,mul_comm x]
  exact (hbound σ x hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := A) (fun g _ => hA g) (Finset.mem_univ σ)) (Real.rpow_nonneg (by linarith) _))

end Goldbach.Cubic.Primes
end
end FileRieszPrimes
