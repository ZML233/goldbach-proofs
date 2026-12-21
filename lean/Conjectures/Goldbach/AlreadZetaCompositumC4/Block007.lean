import Conjectures.Goldbach.AlreadZetaCompositumC4.Block006
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Mathlib.Data.Finset.Max
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block002
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Monotone.Extension
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

section FileRieszDilate
/-!
SPDX-License-Identifier: Apache-2.0

# 固定实区间按比例推远时的计数

当端点按同一个正参数放大，九成幂误差除以尺度后趋于零。
全素数幂和一次项共用同一个极限证明。结尾从一次项取出
真正的未分歧素数及其上给定的算术 Frobenius 元。
-/

noncomputable section
namespace Goldbach.Cubic.Primes
open Filter NumberField
open Goldbach.Quotient.Window (primeShare)
open scoped Classical Topology

/-- 累计误差在膨胀后由十分之一次负幂控制。 -/
theorem normalized {F : ℝ → ℝ} {C d : ℝ}
    (he : ∀ x : ℝ, 2 ≤ x → |F x - x / d| ≤ C * x^(9/10:ℝ)) :
    Tendsto (fun x => F x / x) atTop (𝓝 (1/d)) := by
  have ht : Tendsto (fun x : ℝ => C * x^(-(1/10:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun x => dist_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hp : 0 < x := by linarith
  have heq : F x / x - 1/d = (F x - x/d) / x := by
    rw [sub_div,show x/d/x = 1/d by rw [div_right_comm,div_self hp.ne']]
  rw [Real.dist_eq,heq,abs_div,abs_of_pos hp,show -(1/10:ℝ) = 9/10-1 by norm_num,
    Real.rpow_sub_one hp.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right (he x hx) hp.le

/-- 先在放大后的端点计算累计量，再将分母换回统一尺度。 -/
theorem dilate {F : ℝ → ℝ} {d a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun x => F x / x) atTop (𝓝 (1/d))) :
    Tendsto (fun x => F (a*x) / x) atTop (𝓝 (a/d)) := by
  have ht : Tendsto (fun x : ℝ => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  have hv := (tendsto_const_nhds (x := a)).mul (h.comp ht)
  rw [mul_one_div] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change a*(F (a*x)/(a*x)) = F (a*x)/x
  field_simp

/-- 两个累计量之差对应左开右闭区间。 -/
theorem window_limit {F : ℝ → ℝ} {C d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ x : ℝ, 2 ≤ x → |F x - x / d| ≤ C * x^(9/10:ℝ)) :
    Tendsto (fun x => (F (b*x) - F (a*x))/x) atTop (𝓝 ((b-a)/d)) := by
  simpa only [sub_div] using
    (dilate hb (normalized he)).sub (dilate ha (normalized he))

variable (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
variable (K : ℕ) (σ : Gal(M/ℚ)) {a b : ℝ}

/-- 全素数幂可以直接在两个伸缩端点相减，毋须先删平方项。 -/
theorem powers_interval (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => (count (primeShare M) K σ (b*x) -
      count (primeShare M) K σ (a*x))/x) atTop
        (𝓝 ((b-a) / Fintype.card Gal(M/ℚ))) := by
  obtain ⟨C,hC⟩ := prime_effective M K
  exact window_limit (C := C) ha hb fun x hx => hC σ x (by linarith)

/-- 一次素数在伸缩区间内的显式加权和。 -/
def interval (x y : ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊y⌋₊ with p.Prime ∧ K < p ∧ x < (p:ℝ),
    Real.log p * primeShare M σ p

/-- 上端点的有限和里扣去下端点以前的全部素数。 -/
theorem interval_eq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    interval M K σ x y = theta (primeShare M) K σ y - theta (primeShare M) K σ x := by
  have hs : Finset.Iic ⌊x⌋₊ ⊆ Finset.Iic ⌊y⌋₊ :=
    Finset.Iic_subset_Iic.mpr (Nat.floor_mono hxy)
  let f (p : ℕ) := if p.Prime ∧ K < p then Real.log p * primeShare M σ p else 0
  have hlow : theta (primeShare M) K σ x =
      ∑ p ∈ Finset.Iic ⌊y⌋₊, if (p:ℝ) ≤ x then f p else 0 := by
    rw [← Finset.sum_filter]
    have eq : (Finset.Iic ⌊y⌋₊).filter (fun p : ℕ => (p:ℝ) ≤ x) = Finset.Iic ⌊x⌋₊ := by
      ext p
      rw [Finset.mem_filter,← Nat.le_floor_iff hx,← Finset.mem_Iic]
      exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
    simp only [eq,theta,Finset.sum_filter,f]
  rw [hlow,theta,interval,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : (p:ℝ) ≤ x
  · simp [hp,not_lt.mpr hp,f]
  · simp [hp,lt_of_not_ge hp,f]

/-- 一次素数在每个正长度区间的极限密度。 -/
theorem primes_interval (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x => interval M K σ (a*x) (b*x)/x) atTop
      (𝓝 ((b-a)/Fintype.card Gal(M/ℚ))) := by
  obtain ⟨C,_,he⟩ := uniform_error M K
  apply (window_limit ha (ha.trans_le hab) (he σ)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [interval_eq M K σ (mul_nonneg ha.le hx) (mul_le_mul_of_nonneg_right hab hx)]

/-- 任意给定的正比例窗，充分远时都能实现指定的 Frobenius 元。 -/
theorem frobenius_in_window (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ K < p ∧ a*x < (p:ℝ) ∧ (p:ℝ) ≤ b*x ∧
      ¬ (p:ℤ) ∣ discr M ∧ ∃ P : Ideal (𝓞 M),
        P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ σ P := by
  have hc : 0 < (b-a) / (Fintype.card Gal(M/ℚ):ℝ) :=
    div_pos (sub_pos.mpr hab) (by positivity)
  filter_upwards [(primes_interval M K σ ha hab.le).eventually (lt_mem_nhds hc),
    eventually_gt_atTop (0:ℝ)] with x h hx
  have hp : 0 < interval M K σ (a*x) (b*x) := by
    simpa only [zero_mul] using (lt_div_iff₀ hx).mp h
  unfold interval at hp
  by_contra hn
  have hz : ∀ p ∈ Finset.Iic ⌊b*x⌋₊, p.Prime ∧ K < p ∧ a*x < (p:ℝ) →
      primeShare M σ p = 0 := by
    intro p hy ht
    have hup : (p:ℝ) ≤ b*x :=
      (Nat.le_floor_iff (mul_pos (ha.trans hab) hx).le).mp (Finset.mem_Iic.mp hy)
    unfold primeShare
    split
    · rename_i hu
      have hempty : IsEmpty {P : Ideal (𝓞 M) //
          P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ σ P} :=
        ⟨fun P => hn ⟨p,ht.1,ht.2.1,ht.2.2,hup,hu.2,P.val,P.property⟩⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
    · rfl
  apply hp.ne'
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hy,ht⟩ := Finset.mem_filter.mp hp
  rw [hz p hy ht,mul_zero]

/-- 同一比例窗内能同时实现任意群元，各群元允许选不同底素数。 -/
theorem all_in_window (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∀ g : Gal(M/ℚ), ∃ p : ℕ, p.Prime ∧ K < p ∧
      a*x < (p:ℝ) ∧ (p:ℝ) ≤ b*x ∧ ¬ (p:ℤ) ∣ discr M ∧ ∃ P : Ideal (𝓞 M),
        P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ g P :=
  eventually_all.mpr fun g => frobenius_in_window M K g ha hab

/-- 任意固定的排除阈值以外，都有可用于标记的未分歧素数。 -/
theorem large_prime :
    ∃ p : ℕ, p.Prime ∧ K < p ∧ ¬ (p:ℤ) ∣ discr M ∧ ∃ P : Ideal (𝓞 M),
      P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ σ P := by
  obtain ⟨_,p,hp,hK,_,_,hd,hv⟩ :=
    (frobenius_in_window M K σ zero_lt_one (by norm_num : (1:ℝ) < 2)).exists
  exact ⟨p,hp,hK,hd,hv⟩

end Goldbach.Cubic.Primes
end
end FileRieszDilate

section FileRieszPeriod
/-!
SPDX-License-Identifier: Apache-2.0

# 相距一个大倍率的两个阶梯的交叉项

先固定高段内的坐标，再按所有素数幂累积低段的两个端点。
这样直接使用带幂次的有效计数，保留每一个共轭标签，避免逐项截去平方。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open MeasureTheory NumberField Filter
open Goldbach.Quotient.Window (primeShare)
open scoped Topology Classical

/-- 阶梯的一个端点对推远后交叉项的贡献。 -/
def edge (F : ℝ → ℝ) (a b c X : ℝ) :=
  ∫ v in a..b, F (v/c*X) / X / v^2

/-- 对端点先作计数而后积分。 -/
def cross (F : ℝ → ℝ) (a b c d X : ℝ) :=
  ∫ v in a..b, (F (v/c*X) - F (v/d*X)) / X / v^2

variable {F : ℝ → ℝ} {a b c d X e : ℝ}

/-- 积分区间与原点分离，倒数平方在其上连续。 -/
theorem inv_cont (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun v : ℝ => (v^2)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  refine (continuousOn_id.pow 2).inv₀ ?_
  intro t ht
  exact pow_ne_zero _ (ha.trans_le ht.1).ne'

/-- 单调的累计量限制到有限正区间后与倒数平方的乘积可积。 -/
theorem edge_int (hm : Monotone F) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hx : 0 < X) :
    IntervalIntegrable (fun v => F (v/c*X) / X / v^2) volume a b := by
  have hv : Monotone (fun v : ℝ => F (v/c*X)) := fun _ _ he =>
    hm (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hc.le) hx.le)
  simpa only [div_eq_mul_inv] using
    ((hv.intervalIntegrable (μ := volume) (a := a) (b := b)).div_const X).mul_continuousOn
      (inv_cont ha hab)

/-- 低段两个端点分开处理。 -/
theorem split (hm : Monotone F) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < X) : cross F a b c d X = edge F a b c X - edge F a b d X := by
  unfold cross edge
  simp only [sub_div]
  exact intervalIntegral.integral_sub (edge_int hm ha hab hc hx) (edge_int hm ha hab hd hx)

/-- 支配函数只由高段的右端点处的累计量给出。 -/
theorem edge_limit (hm : Monotone F) (hn : ∀ y, 0 ≤ F y) (he : 0 < e)
    (ht : Tendsto (fun y => F y / y) atTop (𝓝 (1/e)))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    Tendsto (edge F a b c) atTop (𝓝 (Real.log (b/a) * (1/c/e))) := by
  have hb := ha.trans_le hab
  let B := b/c/e + 1
  let kernel (x v : ℝ) := F (v/c*x) / x / v^2
  have hi : IntervalIntegrable (fun v => B / v^2) volume a b := by
    simp only [div_eq_mul_inv]
    exact (continuousOn_const.mul (inv_cont ha hab)).intervalIntegrable
  have hmeas : ∀ᶠ x : ℝ in atTop, AEStronglyMeasurable (kernel x)
      (volume.restrict (Set.uIoc a b)) := by
    apply Eventually.of_forall
    intro x
    have hF : Measurable F := hm.measurable
    unfold kernel
    exact (by fun_prop : Measurable (fun v : ℝ => F (v/c*x) / x / v^2)).aestronglyMeasurable
  have hle : ∀ᶠ x : ℝ in atTop, ∀ᵐ v : ℝ, v ∈ Set.uIoc a b → ‖kernel x v‖ ≤ B / v^2 := by
    have ht' := Primes.dilate (div_pos hb hc) ht
    have hr : b/c/e < B := lt_add_of_pos_right _ zero_lt_one
    filter_upwards [ht'.eventually (gt_mem_nhds hr),eventually_gt_atTop (0:ℝ)] with x h hx
    apply Eventually.of_forall
    intro v hv
    rw [Set.uIoc_of_le hab] at hv
    have hvb : v/c*x ≤ b/c*x :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv.2 hc.le) hx.le
    unfold kernel
    rw [Real.norm_of_nonneg (div_nonneg (div_nonneg (hn _) hx.le) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (hm hvb) hx.le).trans h.le) (sq_nonneg _)
  have hlim : ∀ᵐ v : ℝ, v ∈ Set.uIoc a b →
      Tendsto (fun x => kernel x v) atTop (𝓝 (v⁻¹ * (1/c/e))) := by
    apply Eventually.of_forall
    intro v hv
    rw [Set.uIoc_of_le hab] at hv
    have hp := ha.trans hv.1
    rw [show v⁻¹ * (1/c/e) = (v/c/e)/v^2 by field_simp]
    exact (Primes.dilate (div_pos hp hc) ht).div_const (v^2)
  have hl := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f := fun v => v⁻¹ * (1/c/e)) _ hmeas hle hi hlim
  rw [intervalIntegral.integral_mul_const,integral_inv_of_pos ha hb] at hl
  exact hl

/-- 全部素数幂的累计质量单调。 -/
theorem cumulative {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {sh : G → ℕ → ℝ} (hn : ∀ g p, 0 ≤ sh g p) (K : ℕ) (σ : G) :
    Monotone (count sh K σ) ∧ ∀ x, 0 ≤ count sh K σ x := by
  constructor
  · intro x y hxy
    refine hasSum_le (fun q => ?_) (counted sh K σ x) (counted sh K σ y)
    by_cases hp : normPower q ≤ x
    · rw [ite_eq_left hp,ite_eq_left (hp.trans hxy)]
    · rw [ite_eq_right hp]
      split <;> first | exact weight_pos hn K σ q | exact le_rfl
  · intro x
    refine hasSum_le (fun q => ?_) hasSum_zero (counted sh K σ x)
    split <;> first | exact weight_pos hn K σ q | exact le_rfl

/-- 两个真实阶梯的远段接触，极限正好等于待扣除的乘积主项。 -/
theorem distant (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (K : ℕ) (σ : Gal(M/ℚ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (cross (count (primeShare M) K σ) a b c d) atTop
      (𝓝 (Real.log (b/a) * (1/c-1/d) / Fintype.card Gal(M/ℚ))) := by
  have h := cumulative (sh := primeShare M) (fun g p => (Shares.bounds g p).1) K σ
  obtain ⟨C,hC⟩ := prime_effective M K
  have ht := Primes.normalized (F := count (primeShare M) K σ) (C := C)
    (d := Fintype.card Gal(M/ℚ)) (fun x hx => hC σ x (by linarith))
  have he : (0:ℝ) < Fintype.card Gal(M/ℚ) := by positivity
  have hh (u : ℝ) (hu : 0 < u) := edge_limit h.1 h.2 he ht ha hab hu
  have hv := (hh c hc).sub (hh d hd)
  rw [← mul_sub,← sub_div,← mul_div_assoc] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (split h.1 ha hab hc hd hx).symm

end Goldbach.Cubic.Period
end
end FileRieszPeriod

section FileRieszOverlap
/-!
SPDX-License-Identifier: Apache-2.0

# 逐幂实交长与累积量的精确换序

对高段半开区间和给定素数幂放大的低段，交长在倒数坐标下计算。
高段变量固定后，低段约束翻成左开右闭的幂次范围，恰好等于两次计数之差。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open MeasureTheory NumberField Filter Set
open Goldbach.Quotient.Window (primeShare)
open scoped Topology Classical

variable {a b c d x l h : ℝ}

/-- 倒数坐标下的交长。若两者不交，约定长度为零。 -/
def contact (a b l h : ℝ) : ℝ :=
  if max a l < min b h then (max a l)⁻¹ - (min b h)⁻¹ else 0

/-- 单点的有界区间判别。 -/
def hit (l h : ℝ) := (Ico l h).indicator (fun v : ℝ => (v^2)⁻¹)

/-- 高段与零分离，故任意低段的重叠被积函数都可积。 -/
theorem hit_int (ha : 0 < a) (hab : a ≤ b) (l h : ℝ) :
    IntervalIntegrable (hit l h) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hi := inv_cont ha hab
  rw [uIcc_of_le hab] at hi
  exact hi.integrableOn_Icc.indicator measurableSet_Ico

/-- 用倒数差计算截断积分。 -/
theorem inv_sq (ha : 0 < a) (hb : 0 < b) :
    (∫ v in a..b, (v^2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hv := integral_zpow (a := a) (b := b) (n := -2)
    (Or.inr ⟨by norm_num,notMem_uIcc_of_lt ha hb⟩)
  norm_num at hv
  exact hv.trans (by ring)

/-- 支撑取左闭右开。交换端点时只改变零测集。 -/
theorem hit_eval (ha : 0 < a) (hab : a ≤ b) (l h : ℝ) :
    (∫ v in a..b, hit l h v) = contact a b l h := by
  unfold hit contact
  rw [intervalIntegral.integral_of_le hab,← setIntegral_congr_set Ico_ae_eq_Ioc,
    setIntegral_indicator measurableSet_Ico,Ico_inter_Ico]
  change (∫ v in Ico (max a l) (min b h), (v^2)⁻¹) = _
  split
  · rename_i ht
    have hl := ha.trans_le (le_max_left a l)
    rw [setIntegral_congr_set Ico_ae_eq_Ioc,← intervalIntegral.integral_of_le ht.le]
    exact inv_sq hl (hl.trans ht)
  · rename_i ht
    rw [Ico_eq_empty ht,setIntegral_empty]

/-- 容纳给定实上界下全部有效素数幂的有限索引集。 -/
def box (y : ℝ) : Finset (ℕ × ℕ) := Finset.Iic ⌊y⌋₊ ×ˢ Finset.Icc 1 ⌊y⌋₊

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (sh : G → ℕ → ℝ) (K : ℕ) (σ : G)

/-- 可以把上界以内的所有累计量放到同一张表。 -/
theorem padded {u y : ℝ} (hy : u ≤ y) :
    count sh K σ u =
      ∑ q ∈ box y, if normPower q ≤ u then weight sh K σ q else 0 := by
  apply (counted sh K σ u).unique
  refine hasSum_sum_of_ne_finset_zero fun q hn => ?_
  by_cases hq : normPower q ≤ u
  · rw [ite_eq_left hq]
    by_contra hw
    obtain ⟨hp,_,hj⟩ := support hw
    obtain ⟨_,h₁,h₂⟩ := limits hp hj
    have ht : q.1^q.2 ≤ ⌊y⌋₊ := Nat.le_floor (by
      have h := hq.trans hy
      unfold normPower at h
      exact_mod_cast h)
    exact hn (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (h₁.trans ht),
      Finset.mem_Icc.mpr ⟨hj,h₂.trans ht⟩⟩)
  · exact ite_eq_right hq

/-- 逐个高段坐标，累计量的差恰好选中相交的素数幂。 -/
theorem chosen (hc : 0 < c) (hcd : c ≤ d) (hx : 0 < x)
    {v : ℝ} (hv : 0 ≤ v) (hvb : v ≤ b) :
    (count sh K σ (v/c*x) - count sh K σ (v/d*x)) / x / v^2 =
      ∑ q ∈ box (b/c*x), weight sh K σ q / x *
        hit (normPower q/x*c) (normPower q/x*d) v := by
  have hd := hc.trans_le hcd
  have hlow : v/d*x ≤ v/c*x :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hv hc hcd) hx.le
  have hhigh : v/c*x ≤ b/c*x :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hvb hc.le) hx.le
  rw [padded sh K σ hhigh,padded sh K σ (hlow.trans hhigh),← Finset.sum_sub_distrib,
    Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  have he : v ∈ Ico (normPower q/x*c) (normPower q/x*d) ↔
      normPower q ≤ v/c*x ∧ v/d*x < normPower q := by
    rw [mem_Ico,← div_le_iff₀ hx,le_div_iff₀ hc,← lt_div_iff₀ hx,div_lt_iff₀ hd]
  unfold hit
  by_cases hu : normPower q ≤ v/c*x
  · by_cases hl : normPower q ≤ v/d*x
    · rw [indicator_of_notMem (fun h => (he.mp h).2.not_ge hl),ite_eq_left hu,ite_eq_left hl]
      ring
    · rw [indicator_of_mem (he.mpr ⟨hu,lt_of_not_ge hl⟩),ite_eq_left hu,ite_eq_right hl,
        sub_zero,div_eq_mul_inv _ (v^2)]
  · rw [indicator_of_notMem (fun h => hu (he.mp h).1),ite_eq_right hu,
      ite_eq_right (fun h => hu (h.trans hlow))]
    ring

/-- 实际有限表以每个素数幂的对数权乘倒数交长。 -/
def table (a b c d x : ℝ) : ℝ :=
  ∑ q ∈ box (b/c*x), weight sh K σ q / x *
    contact a b (normPower q/x*c) (normPower q/x*d)

/-- 对每个正倍率，累积量表示与有限交长表逐项相等。 -/
theorem table_eq (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hx : 0 < x) :
    table sh K σ a b c d x = cross (count sh K σ) a b c d x := by
  let f (q : ℕ × ℕ) (v : ℝ) := weight sh K σ q / x *
    hit (normPower q/x*c) (normPower q/x*d) v
  have hi (q) : IntervalIntegrable (f q) volume a b :=
    (hit_int ha hab _ _).const_mul _
  symm
  calc
    _ = ∫ v in a..b, ∑ q ∈ box (b/c*x), f q v := by
      unfold cross
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hab] at hv
      exact chosen sh K σ hc hcd hx (ha.le.trans hv.1) hv.2
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun q _ => hi q)]
      apply Finset.sum_congr rfl
      intro q _
      unfold f
      rw [intervalIntegral.integral_const_mul,hit_eval ha hab]

/-- 推远后的交长表与乘积主项相消。固定截断之前的所有底素数已排除。 -/
theorem table_limit (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (N : ℕ) (g : Gal(M/ℚ)) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Tendsto (table (primeShare M) N g a b c d) atTop
      (𝓝 (Real.log (b/a) * (1/c-1/d) / Fintype.card Gal(M/ℚ))) := by
  apply (distant M N g ha hab hc (hc.trans_le hcd)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  exact (table_eq _ _ _ ha hab hc hcd hX).symm

end Goldbach.Cubic.Period
end
end FileRieszOverlap

section FileRieszProfile
/-!
SPDX-License-Identifier: Apache-2.0

# 把单对交长推广到有限阶梯

每个区间带一个群标签和一个实系数。接触按高段、低段的顺序计价。
两段各自放大，只留下相对倍率和低段的倒数尺度。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open NumberField Filter
open Goldbach.Quotient.Window (primeShare)
open scoped Topology Classical

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {x y : ℝ}

/-- 倒数交长在同时放大时按反比缩小，包括空交集。 -/
theorem rescale (a b l h : ℝ) (hx : 0 < x) :
    contact (a*x) (b*x) (l*x) (h*x) = contact a b l h / x := by
  unfold contact
  rw [← max_mul_of_nonneg _ _ hx.le,← min_mul_of_nonneg _ _ hx.le]
  simp only [mul_lt_mul_iff_left₀ hx]
  split
  · simp only [mul_inv_rev,div_eq_mul_inv]
    ring
  · exact (zero_div _).symm

/-- 逐个素数幂作变量代换，连同取整后的支持盒一起换元。 -/
theorem table_scale (sh : G → ℕ → ℝ) (K : ℕ) (g : G)
    (a b c d : ℝ) (hx : 0 < x) (hy : 0 < y) :
    table sh K g (a*x) (b*x) (c*y) (d*y) 1 = table sh K g a b c d (x/y) / y := by
  have hbox : b*x/(c*y)*1 = b/c*(x/y) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hz (q u : ℝ) : q/1*(u*y) = q/(x/y)*u*x := by field_simp
  unfold table
  rw [hbox,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  rw [hz _ c,hz _ d,rescale _ _ _ _ hx]
  field_simp

/-- 一段带标签的阶梯，可取等端点或零振幅。 -/
structure Band (G : Type*) where
  tag : G
  amp : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi

namespace Band

/-- 按一个正倍率同时移动区间端点。 -/
def move (u : Band G) (x : ℝ) (hx : 0 < x) : Band G :=
  ⟨u.tag,u.amp,u.lo*x,u.hi*x,mul_pos u.pos hx,mul_le_mul_of_nonneg_right u.ordered hx.le⟩

/-- 在对数坐标下的质量。 -/
def width (u : Band G) := u.amp * Real.log (u.hi/u.lo)

/-- 在倒数坐标下的质量。 -/
def depth (u : Band G) := u.amp * (1/u.lo-1/u.hi)

omit [Group G] [Fintype G] [DecidableEq G] in
/-- 平移对数坐标不改变宽度。 -/
theorem width_move (u : Band G) (hx : 0 < x) :
    (move u x hx).width = u.width := by
  simp only [width,move,mul_div_mul_right _ _ hx.ne']

omit [Group G] [Fintype G] [DecidableEq G] in
/-- 倒数尺度下只产生一次反比因子。 -/
theorem depth_move (u : Band G) (hx : 0 < x) :
    (move u x hx).depth = u.depth / x := by
  simp only [depth,move,div_eq_mul_inv,mul_inv_rev]
  ring

/-- 选中的群元把低段标签送到高段标签。 -/
def cost (sh : G → ℕ → ℝ) (K : ℕ) (u v : Band G) (r : ℝ) :=
  u.amp * v.amp * table sh K (u.tag*v.tag⁻¹) u.lo u.hi v.lo v.hi r

/-- 两段独立移动的精确恒等式。 -/
theorem cost_move (sh : G → ℕ → ℝ) (K : ℕ) (u v : Band G) (hx : 0 < x) (hy : 0 < y) :
    cost sh K (u.move x hx) (v.move y hy) 1 = cost sh K u v (x/y) / y := by
  simp only [cost,move,table_scale sh K _ _ _ _ _ hx hy,mul_div_assoc]

/-- 高段向远处移动时只留下矩的乘积。 -/
theorem limit (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (K : ℕ) (u v : Band Gal(M/ℚ)) :
    Tendsto (cost (primeShare M) K u v) atTop
      (𝓝 (u.width * v.depth / Fintype.card Gal(M/ℚ))) := by
  have ht := (table_limit M K (u.tag*v.tag⁻¹) u.pos u.ordered v.pos v.ordered).const_mul
    (u.amp*v.amp)
  have he : u.amp*v.amp * (Real.log (u.hi/u.lo) * (1/v.lo-1/v.hi) /
      Fintype.card Gal(M/ℚ)) = u.width * v.depth / Fintype.card Gal(M/ℚ) := by
    unfold width depth
    ring
  rw [he] at ht
  exact ht

/-- 反向远端接触最终恒等于零。 -/
theorem reverse (sh : G → ℕ → ℝ) (K : ℕ) (u v : Band G) :
    ∀ᶠ X : ℝ in atTop, cost sh K u v (1/X) / X = 0 := by
  have ht : Tendsto (fun X : ℝ => u.hi/v.lo * (1/X)) atTop (𝓝 0) := by
    simpa only [mul_zero,one_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (u.hi/v.lo)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with X hX
  have he : ⌊u.hi/v.lo * (1/X)⌋₊ = 0 := Nat.floor_eq_zero.mpr hX
  have hempty : Finset.Icc (1:ℕ) 0 = ∅ := by decide
  unfold cost table box
  rw [he,hempty]
  simp

end Band

namespace Family

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 固定两族阶梯，按高段与低段的顺序累加交长表。 -/
def cost (sh : G → ℕ → ℝ) (K : ℕ) (u : ι → Band G) (v : κ → Band G) (x : ℝ) :=
  ∑ i, ∑ j, Band.cost sh K (u i) (v j) x

/-- 有限族只需逐对应用计数极限。 -/
theorem limit (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (K : ℕ) (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    Tendsto (cost (primeShare M) K u v) atTop
      (𝓝 ((∑ i, (u i).width) * (∑ j, (v j).depth) / Fintype.card Gal(M/ℚ))) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_div]
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    Band.limit M K (u i) (v j)

/-- 在同一充分大的尺度之后，反向远段全部没有接触。 -/
theorem reverse (sh : G → ℕ → ℝ) (K : ℕ) (u : ι → Band G) (v : κ → Band G) :
    ∀ᶠ X : ℝ in atTop, cost sh K u v (1/X) / X = 0 := by
  have hr : ∀ᶠ X : ℝ in atTop, ∀ i j, Band.cost sh K (u i) (v j) (1/X) / X = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => Band.reverse sh K (u i) (v j)
  filter_upwards [hr] with X h
  simp only [cost,Finset.sum_div,h,Finset.sum_const_zero]

end Family
end Goldbach.Cubic.Period
end
end FileRieszProfile

section FileRieszRemoval
/-!
SPDX-License-Identifier: Apache-2.0

# 完整周期补集的有限处消去

对任意两族带标签阶梯，把第二族全部推远到同一倍率。两族间的反向项
最终为空；正向项刚好抵消主项中的交叉乘积。推远一族的内部费用按倍率
的倒数衰减。有限截断 K 在整个极限过程中不变。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Family
open NumberField Filter
open Goldbach.Quotient.Window (primeShare)
open scoped Topology Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {G : Type*}

/-- 一族阶梯宽度之和。 -/
def width (u : ι → Band G) := ∑ i, (u i).width

/-- 一族阶梯倒数长度之和。 -/
def depth (u : ι → Band G) := ∑ i, (u i).depth

/-- 只用正倍率。对其他参数任意延拓以便用实轴正无穷滤子。 -/
def shifted (v : κ → Band G) (x : ℝ) : κ → Band G :=
  fun j => if h : 0 < x then (v j).move x h else v j

/-- 原族和推远一族的带标签并。 -/
def joined (u : ι → Band G) (v : κ → Band G) (x : ℝ) : ι ⊕ κ → Band G :=
  Sum.elim u (shifted v x)

omit [Fintype ι] in
/-- 倍率为一不改变原族。 -/
theorem shift_one (u : ι → Band G) : shifted u 1 = u := by
  funext i
  simp [shifted,Band.move]

/-- 组装后对数宽度相加。 -/
theorem width_join (u : ι → Band G) (v : κ → Band G) {x : ℝ} (hx : 0 < x) :
    width (joined u v x) = width u + width v := by
  simp only [width,joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,shifted,
    dite_eq_left hx,Band.width_move]

/-- 倒数长度的远端部分按反比缩小。 -/
theorem depth_join (u : ι → Band G) (v : κ → Band G) {x : ℝ} (hx : 0 < x) :
    depth (joined u v x) = depth u + depth v / x := by
  simp only [depth,joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,shifted,
    dite_eq_left hx,Band.depth_move,Finset.sum_div]

variable [Group G] [Fintype G] [DecidableEq G] (sh : G → ℕ → ℝ) (K : ℕ)

/-- 有限处费用减去平均主项。 -/
def residual (u : ι → Band G) :=
  cost sh K u u 1 - width u * depth u / Fintype.card G

/-- 两族分别被移动时，换元可穿过所有带标签的有限求和。 -/
theorem cost_shift (u : ι → Band G) (v : κ → Band G)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cost sh K (shifted u x) (shifted v y) 1 = cost sh K u v (x/y) / y := by
  simp only [cost,shifted,dite_eq_left hx,dite_eq_left hy,Band.cost_move sh K _ _ hx hy,Finset.sum_div]

/-- 展开并集形成的四个矩形。 -/
theorem four (u : ι → Band G) (v : κ → Band G) {x : ℝ} (hx : 0 < x) :
    cost sh K (joined u v x) (joined u v x) 1 =
      (cost sh K u u 1 + cost sh K u v (1/x) / x) +
      (cost sh K v u x + cost sh K v v 1 / x) := by
  have h₁ := cost_shift sh K u v zero_lt_one hx
  have h₂ := cost_shift sh K v u hx zero_lt_one
  have h₃ := cost_shift sh K v v hx hx
  rw [shift_one] at h₁
  rw [shift_one,div_one,div_one] at h₂
  rw [div_self hx.ne'] at h₃
  rw [← h₁,← h₂,← h₃]
  simp only [cost,joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  ac_rfl

/-- 上述展开扣去宽度与倒数长度的乘积。 -/
theorem eventually_decomposed (u : ι → Band G) (v : κ → Band G) :
    ∀ᶠ x : ℝ in atTop, residual sh K (joined u v x) =
      residual sh K u + (residual sh K v - width u * depth v / Fintype.card G) / x +
      (cost sh K v u x - width v * depth u / Fintype.card G) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),reverse sh K u v] with x hx hr
  unfold residual
  rw [four sh K u v hx,width_join u v hx,depth_join u v hx,hr]
  ring

/-- 固定低段，任意一族补段都能沿正实倍率退出。 -/
theorem removal (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (N : ℕ)
    (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    Tendsto (fun x => residual (primeShare M) N (joined u v x)) atTop
      (𝓝 (residual (primeShare M) N u)) := by
  let A := residual (primeShare M) N v - width u * depth v / Fintype.card Gal(M/ℚ)
  have h₁ : Tendsto (fun x : ℝ => A / x) atTop (𝓝 0) := tendsto_id.const_div_atTop A
  have h₂ := (limit M N v u).sub_const (width v * depth u / Fintype.card Gal(M/ℚ))
  change Tendsto _ _ (𝓝 (width v * depth u / Fintype.card Gal(M/ℚ) -
    width v * depth u / Fintype.card Gal(M/ℚ))) at h₂
  rw [sub_self] at h₂
  have h := (h₁.const_add (residual (primeShare M) N u)).add h₂
  rw [add_zero,add_zero] at h
  exact h.congr' ((eventually_decomposed (primeShare M) N u v).mono fun _ hx => hx.symm)

/-- 固定用作标记的素数之后，每次跨越整数个完整周期。 -/
theorem removal_powers (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (N : ℕ)
    (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) (p : ℕ) (hp : p.Prime) :
    Tendsto (fun n : ℕ => residual (primeShare M) N (joined u v ((p:ℝ)^n))) atTop
      (𝓝 (residual (primeShare M) N u)) :=
  (removal M N u v).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p))

end Goldbach.Cubic.Period.Family
end
end FileRieszRemoval

section FileGBLabels
/-!
# 按标签与正幂重排有限读数

标签可以重合，单段振幅可以带符号。群不要求交换。
-/

noncomputable section
namespace Goldbach.Arithmetic.Contact
open Finset
open scoped Classical

variable {G E S D : Type} [Fintype G] [Fintype E] [Fintype D] [Fintype S]
variable {N : ℕ}

def tagged (tag : E → G) (x : E → ℝ) (g : G) : ℝ :=
  ∑ i, if tag i = g then x i else 0

theorem pair_tag (tag : E → G) (x : E → ℝ) (f : G → ℝ) :
    (∑ g, f g * tagged tag x g) = ∑ i, f (tag i) * x i := by
  unfold tagged
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem sum_tag (tag : E → G) (x : E → ℝ) :
    (∑ g, tagged tag x g) = ∑ i, x i := by
  simpa using pair_tag tag x (fun _ => 1)

theorem times_tag [Group G] (tag : E → G) (t : G) (x y : E → ℝ) :
    (∑ g, tagged tag x (t*g) * tagged tag y g) =
      ∑ i, ∑ k, if t = tag i * (tag k)⁻¹ then x i*y k else 0 := by
  rw [pair_tag tag y (fun g => tagged tag x (t*g)),Finset.sum_comm (f := fun i k =>
    if t = tag i * (tag k)⁻¹ then x i*y k else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tagged,sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : tag i = t*tag k ↔ t = tag i * (tag k)⁻¹ := eq_comm.trans eq_mul_inv_iff_mul_eq.symm
  rw [ite_mul,zero_mul,he]

theorem delays (s : Fin N) (f : Fin N → ℝ) (g : ℕ → ℝ)
    (he : ∀ j u, 1 ≤ j → j+u.val = s.val → f u = g j) (hz : ∀ j, s.val < j → g j = 0) :
    ∑ u ∈ univ.filter (· < s), f u = ∑ j ∈ Icc 1 N, g j := by
  refine Eq.trans (b := ∑ j ∈ Icc 1 s.val, g j) ?_ (Finset.sum_subset ?_ ?_)
  · refine Finset.sum_bij (fun u _ => s.val-u.val) ?_ ?_ ?_ ?_
    · intro u hu
      have hl := (mem_filter.mp hu).2
      rw [mem_Icc]
      omega
    · intro u hu v hv eq
      have ht := (mem_filter.mp hu).2
      have hw := (mem_filter.mp hv).2
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      let u : Fin N := ⟨s.val-j, by omega⟩
      refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change s.val-j < s.val
        omega
      · change s.val-(s.val-j) = j
        omega
    · intro u hu
      have ht := (mem_filter.mp hu).2
      exact he _ u (by omega) (by omega)
  · exact fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans s.isLt.le⟩
  · intro j hj hn
    exact hz j (lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,h⟩))

theorem sum_outer {I : Type} (t : Finset I) (f : S → D → I → ℝ) :
    (∑ s, ∑ d, ∑ i ∈ t, f s d i) = ∑ i ∈ t, ∑ s, ∑ d, f s d i := by
  simp_rw [Finset.sum_comm (s := (univ : Finset D)) (t := t)]
  exact Finset.sum_comm

theorem sum_grid (J : Finset ℕ) (f : S → D → ℕ → E → E → ℝ) :
    (∑ s, ∑ d, ∑ j ∈ J, ∑ i, ∑ k, f s d j i k) =
      ∑ i, ∑ k, ∑ j ∈ J, ∑ s, ∑ d, f s d j i k := by
  rw [sum_outer J]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_outer univ]
    arg 2
    ext i
    rw [sum_outer univ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem weighted_tags [Group G] (tag : E → G) (μ : G → ℝ) (J : Finset ℕ)
    (f : E → E → ℕ → ℝ) :
    ∑ c, μ c * (∑ i, ∑ k, ∑ j ∈ J, if c^j = tag i*(tag k)⁻¹ then f i k j else 0) =
      ∑ i, ∑ k, ∑ j ∈ J, (∑ c ∈ univ.filter (fun c => c^j = tag i*(tag k)⁻¹), μ c) *
        f i k j := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_filter]

end Goldbach.Arithmetic.Contact
end
end FileGBLabels

section FileGBWindow
/-!
# 总表按底素数及一次提升分列

有限族已给定。所有区间对共用上界，冗余正幂的交长恰为零。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open Goldbach.Arithmetic.Contact Finset
open scoped Classical

variable {G E : Type} [Group G] [Fintype G] [Fintype E]
variable (sh : G → ℕ → ℝ) (K : ℕ) {T p j : ℕ} {a b c d : ℝ}

theorem no_overlap (hx : b ≤ c) : contact a b c d = 0 :=
  ite_eq_right <| not_lt.mpr ((min_le_left ..).trans (hx.trans (le_max_right ..)))

theorem pad (σ : G) (hc : 0 < c) (hT : ⌊b/c⌋₊ ≤ T) :
    table sh K σ a b c d 1 =
      ∑ p ∈ Iic T with p.Prime ∧ K < p, ∑ j ∈ Icc 1 T,
        (Real.log p * ∑ g ∈ univ.filter (fun g : G => g^j = σ), sh g p) *
          contact a b ((p:ℝ)^j*c) ((p:ℝ)^j*d) := by
  let f := fun q : ℕ × ℕ => weight sh K σ q *
    contact a b (normPower q*c) (normPower q*d)
  have hp : ∑ q ∈ box (b/c), f q = ∑ q ∈ (Iic T ×ˢ Icc 1 T), f q := by
    apply Finset.sum_subset
    · intro q hq
      obtain ⟨h₁,h₂⟩ := mem_product.mp hq
      exact mem_product.mpr ⟨mem_Iic.mpr ((mem_Iic.mp h₁).trans hT),
        mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,(mem_Icc.mp h₂).2.trans hT⟩⟩
    · intro q _ hn
      by_cases hw : weight sh K σ q = 0
      · simp [f,hw]
      obtain ⟨hq,_,hj⟩ := support hw
      have hs : b ≤ normPower q*c := le_of_not_gt fun hh => by
        have h : q.1^q.2 ≤ ⌊b/c⌋₊ := Nat.le_floor (by
          have hz := (lt_div_iff₀ hc).mpr hh
          unfold normPower at hz
          exact_mod_cast hz.le)
        obtain ⟨_,h₁,h₂⟩ := limits hq hj
        exact hn (mem_product.mpr ⟨mem_Iic.mpr (h₁.trans h),mem_Icc.mpr ⟨hj,h₂.trans h⟩⟩)
      simp only [f,no_overlap hs,mul_zero]
  simp only [table,mul_one,div_one]
  rw [hp, Finset.sum_product,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime ∧ K < p
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc' := (mem_Icc.mp hj).1
    simp only [f,weight,normPower,h.1,h.2,hc',and_self,ite_true]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : ¬ (p.Prime ∧ K < p ∧ 1 ≤ j) := fun he => h ⟨he.1,he.2.1⟩
    simp only [f,weight,ite_eq_right hn,zero_mul]

namespace Family

def capIndex (u : E → Band G) : ℕ :=
  univ.sup (fun i => univ.sup fun k => ⌊(u i).hi / (u k).lo⌋₊)

omit [Group G] [Fintype G] in
theorem lt_capIndex (u : E → Band G) (i k : E) :
    ⌊(u i).hi/(u k).lo⌋₊ ≤ capIndex u :=
  le_trans (le_sup (f := fun k => ⌊(u i).hi/(u k).lo⌋₊) (mem_univ k))
    (le_sup (f := fun i => univ.sup fun k => ⌊(u i).hi/(u k).lo⌋₊) (mem_univ i))

def atPower (u : E → Band G) (p T : ℕ) (φ : G) : ℝ :=
  ∑ i, ∑ k, ∑ j ∈ Icc 1 T, if φ^j = (u i).tag*(u k).tag⁻¹ then
    Real.log p * ((u i).amp * (u k).amp) *
      contact (u i).lo (u i).hi ((p:ℝ)^j*(u k).lo) ((p:ℝ)^j*(u k).hi)
    else 0

theorem decompose (u : E → Band G) (hT : capIndex u ≤ T) :
    cost sh K u u 1 =
      ∑ p ∈ Iic T with p.Prime ∧ K < p, ∑ φ, sh φ p * atPower u p T φ := by
  have he (i k) := pad sh K ((u i).tag * (u k).tag⁻¹) (a := (u i).lo)
    (d := (u k).hi) (u k).pos ((lt_capIndex u i k).trans hT)
  unfold cost Band.cost
  simp_rw [he, Finset.mul_sum]
  rw [sum_outer]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold atPower
  rw [weighted_tags (fun i => (u i).tag) (fun φ => sh φ p) (Icc 1 T)
    (fun i k j => Real.log p * ((u i).amp * (u k).amp) *
      contact (u i).lo (u i).hi ((p:ℝ)^j*(u k).lo) ((p:ℝ)^j*(u k).hi))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

end Family
end Goldbach.Cubic.Period
end
end FileGBWindow

section FileGBCuts
/-!
# 半开带的公共分割

全用精确实端点。总和由逐段差分望远镜化，容许目标区间退化成单点。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Band
open Finset

variable {I J : Band} {D : Type} {C : Finset ℝ} {a b x : ℝ}

structure Piece (I : Band) (C : Finset ℝ) where
  cell : Band
  inside : cell ≤ I
  left : cell.lo ∈ C
  right : cell.hi ∈ C
  gap : ∀ z ∈ C, cell.lo < z → cell.hi ≤ z

namespace Piece

theorem eq_if_meet (i j : Piece I C) (hi : x ∈ i.cell) (hj : x ∈ j.cell) : i = j := by
  have h₁ : i.cell.lo = j.cell.lo := le_antisymm
    (le_of_not_gt fun h => hj.2.not_ge <| (j.gap _ i.left h).trans hi.1)
    (le_of_not_gt fun h => hi.2.not_ge <| (i.gap _ j.left h).trans hj.1)
  have h₂ : i.cell.hi = j.cell.hi := le_antisymm
    (i.gap _ j.right (h₁.trans_lt j.cell.lt))
    (j.gap _ i.right (h₁.symm.trans_lt i.cell.lt))
  have he := Band.ext h₁ h₂
  cases i
  cases j
  cases he
  rfl

instance finite : Finite (Piece I C) :=
  Finite.of_injective (fun i => (⟨i.cell.lo,i.left⟩ : C)) fun i j h =>
    eq_if_meet i j i.cell.lo_mem (by rw [show i.cell.lo = j.cell.lo from congrArg Subtype.val h]; exact j.cell.lo_mem)

theorem cover (hL : I.lo ∈ C) (hR : I.hi ∈ C) (hx : x ∈ I) :
    ∃ i : Piece I C, x ∈ i.cell := by
  let s := C.filter (· ≤ x)
  let t := C.filter (x < ·)
  have hl : I.lo ∈ s := mem_filter.mpr ⟨hL,hx.1⟩
  have hr : I.hi ∈ t := mem_filter.mpr ⟨hR,hx.2⟩
  let a := s.max' ⟨_,hl⟩
  let b := t.min' ⟨_,hr⟩
  have ha : a ∈ s := max'_mem ..
  have hb : b ∈ t := min'_mem ..
  obtain ⟨haC,hax⟩ := mem_filter.mp ha
  obtain ⟨hbC,hxb⟩ := mem_filter.mp hb
  have hla : I.lo ≤ a := le_max' _ _ hl
  have hbr : b ≤ I.hi := min'_le _ _ hr
  let J : Band := ⟨a,b,I.pos.trans_le hla,hax.trans_lt hxb⟩
  refine ⟨⟨J,le_iff.mpr ⟨hla,hbr⟩,haC,hbC,?_⟩,hax,hxb⟩
  intro z hz haz
  have hxz : x < z := lt_of_not_ge fun hzx =>
    haz.not_ge (le_max' s z (mem_filter.mpr ⟨hz,hzx⟩))
  exact min'_le t z (mem_filter.mpr ⟨hz,hxz⟩)

theorem stable (i : Piece I C) (ha : a ∈ C) (hx : x ∈ i.cell) :
    a ≤ x ↔ a ≤ i.cell.lo :=
  ⟨fun h => le_of_not_gt fun h' => hx.2.not_ge ((i.gap a ha h').trans h),
    fun h => h.trans hx.1⟩

end Piece

structure Cuts (I : Band) (C : Finset ℝ) (D : Type) where
  cell : D → Band
  inside : ∀ d, cell d ≤ I
  sep : ∀ d e, d ≠ e → Disjoint (cell d : Set ℝ) (cell e : Set ℝ)
  cover : ∀ x ∈ I, ∃ d, x ∈ cell d
  stable : ∀ d a, a ∈ C → ∀ x ∈ cell d, a ≤ x ↔ a ≤ (cell d).lo

theorem refine_cuts (I : Band) (C : Finset ℝ) :
    ∃ (D : Type) (_ : Fintype D), Nonempty (Cuts I C D) := by
  classical
  let U := insert I.lo (insert I.hi C)
  refine ⟨Piece I U,Fintype.ofFinite _,⟨⟨Piece.cell,Piece.inside,?_,?_,?_⟩⟩⟩
  · intro i j hne
    exact Set.disjoint_left.mpr fun _ hi hj => hne (Piece.eq_if_meet i j hi hj)
  · intro x hx
    exact Piece.cover (by simp [U]) (by simp [U]) hx
  · intro i a ha x hx
    exact i.stable (by simp [U,ha]) hx

theorem sum_steps (f : D → Band) (u : ℝ → ℝ)
    (hs : ∀ i j, i ≠ j → Disjoint (f i : Set ℝ) (f j : Set ℝ))
    (s : Finset D) (hab : a ≤ b)
    (he : ∀ x, x ∈ Set.Ico a b ↔ ∃ i ∈ s, x ∈ f i) :
    ∑ i ∈ s, (u (f i).hi - u (f i).lo) = u b - u a := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  rename_i s ih
  have hsub i (hi : i ∈ s) : a ≤ (f i).lo ∧ (f i).hi ≤ b := by
    apply (Set.Ico_subset_Ico_iff (f i).lt).mp
    exact fun x hx => (he x).mpr ⟨i,hi,hx⟩
  rcases hab.eq_or_lt with h|h
  · have hz : s = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have hl := hsub i hi
      exact (lt_irrefl b) ((h.symm.trans_le hl.1).trans_lt ((f i).lt.trans_le hl.2))
    rw [hz,Finset.sum_empty,h,sub_self]
  obtain ⟨i,hi,ha⟩ := (he a).mp ⟨le_rfl,h⟩
  have hl := hsub i hi
  have heq := hl.1.antisymm ha.1
  have hk : ∀ x, x ∈ Set.Ico (f i).hi b ↔ ∃ j ∈ s.erase i, x ∈ f j := by
    intro x
    constructor
    · intro hx
      obtain ⟨j,hj,hxj⟩ := (he x).mp ⟨(heq.trans_lt (f i).lt).le.trans hx.1,hx.2⟩
      have hn : j ≠ i := fun hj' => (show x ∈ f i from hj' ▸ hxj).2.not_ge hx.1
      exact ⟨j,mem_erase.mpr ⟨hn,hj⟩,hxj⟩
    · rintro ⟨j,hj,hxj⟩
      obtain ⟨hne,hjs⟩ := mem_erase.mp hj
      have hx := (he x).mpr ⟨j,hjs,hxj⟩
      exact ⟨le_of_not_gt fun hlt => Set.disjoint_left.mp (hs j i hne)
        hxj ⟨heq ▸ hx.1,hlt⟩,hx.2⟩
  rw [← Finset.add_sum_erase _ _ hi,ih _ (Finset.erase_ssubset hi) hl.2 hk,heq]
  abel

end OAI.NumberTheory.Beal.Band
end
end FileGBCuts

section FileGBMesh
/-!
# 从多个任意实端点的带构造同一张周期表

中性层和空带都保留。所有移回基域的上下端点一次性分割。
分层覆盖使用整数幂，不对对数坐标作舍入。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Finset

variable {p : Nat.Primes} {D E : Type} {N : ℕ} {x : ℝ}

structure Mesh (p : Nat.Primes) (N : ℕ) (D : Type) where
  whole : Band
  single : Period p whole
  band : D → Band
  inside : ∀ d, band d ≤ whole
  sep : ∀ d e, d ≠ e → Disjoint (band d : Set ℝ) (band e : Set ℝ)
  cover : ∀ x ∈ whole, ∃ d, x ∈ band d

namespace Mesh

variable (M : Mesh p N D)

def slab (s : Fin N) (d : D) : Band := tile p (M.band d) s.val

def upper : ℝ := factor p N * M.whole.lo

def Aligned (lo hi : E → ℝ) : Prop :=
  (∀ i, M.whole.lo ≤ lo i) ∧ (∀ i, hi i ≤ M.upper) ∧
  ∀ i s d x, x ∈ M.slab s d →
    (x ∈ Set.Ico (lo i) (hi i) ↔ (M.slab s d).lo ∈ Set.Ico (lo i) (hi i))

theorem slab_lo (s : Fin N) (d : D) : (M.slab s d).lo = factor p s.val * (M.band d).lo := rfl

theorem slab_width (s : Fin N) (d : D) :
    (M.slab s d).width = (M.band d).width / factor p s.val := Band.width_scale _ _ (factor_pos p s.val)

theorem slab_len (s : Fin N) (d : D) : (M.slab s d).len = (M.band d).len := Band.len_scale _ _ (factor_pos p s.val)

theorem exists_mesh (p : Nat.Primes) [Fintype E] (lo hi : E → ℝ)
    (hlo : ∀ i, 0 < lo i) :
    ∃ (N : ℕ) (D : Type) (_ : Fintype D) (M : Mesh p N D), M.Aligned lo hi := by
  classical
  let L := insert 1 (univ.image lo)
  have hL : L.Nonempty := ⟨1,mem_insert_self ..⟩
  let l := L.min' hL
  have hl : l ∈ L := min'_mem ..
  have hmin i : l ≤ lo i := min'_le L _ (mem_insert_of_mem (mem_image_of_mem lo (mem_univ i)))
  have hl0 : 0 < l := by
    rcases mem_insert.mp hl with h|h
    · exact h.symm ▸ one_pos
    · obtain ⟨i,_,he⟩ := mem_image.mp h
      exact he ▸ hlo i
  obtain ⟨r,hr⟩ := (Set.finite_range hi).bddAbove
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (r/l) (prime_gt p)
  rw [div_lt_iff₀ hl0] at hN
  let f (x : E × Fin N) := lo x.1 / factor p x.2.val
  let g (x : E × Fin N) := hi x.1 / factor p x.2.val
  let C := univ.image f ∪ univ.image g
  let I := Strip.period p l hl0
  obtain ⟨D,hD,⟨F⟩⟩ := Band.refine_cuts I C
  let M : Mesh p N D := ⟨I,rfl,F.cell,F.inside,F.sep,F.cover⟩
  refine ⟨N,D,hD,M,hmin,
    fun i => (hr ⟨i,rfl⟩).trans hN.le,?_⟩
  intro i s d x hx
  have hp := factor_pos p s.val
  have hx' : x / factor p s.val ∈ F.cell d := (Band.mem_scale _ _ hp).mp hx
  have hf : lo i / factor p s.val ∈ C :=
    mem_union_left _ (mem_image.mpr ⟨(i,s),mem_univ _,rfl⟩)
  have hg : hi i / factor p s.val ∈ C :=
    mem_union_right _ (mem_image.mpr ⟨(i,s),mem_univ _,rfl⟩)
  have ha := F.stable d _ hf _ hx'
  have hb := F.stable d _ hg _ hx'
  rw [div_le_div_iff_of_pos_right hp,div_le_iff₀' hp] at ha hb
  rw [Set.mem_Ico,Set.mem_Ico,← not_le,← not_le (a := hi i)]
  exact and_congr ha (not_congr hb)

theorem cycle {L : ℝ} (hL : 0 < L) (hx : L ≤ x) (hN : x < factor p N * L) :
    ∃ s : Fin N, x / factor p s.val ∈ Strip.period p L hL := by
  induction N with
  | zero =>
    simp only [factor,pow_zero,one_mul] at hN
    exact (hN.not_ge hx).elim
  | succ n ih =>
    by_cases h : x < factor p n * L
    · obtain ⟨s,hs⟩ := ih h
      exact ⟨s.castSucc,hs⟩
    refine ⟨Fin.last n,?_⟩
    change L ≤ x / factor p n ∧ x / factor p n < p.val * L
    rw [le_div_iff₀' (factor_pos ..),div_lt_iff₀' (factor_pos ..)]
    refine ⟨le_of_not_gt h,?_⟩
    rwa [factor,pow_succ,mul_assoc] at hN

theorem slab_cover (hx : x ∈ Set.Ico M.whole.lo M.upper) :
    ∃ s : Fin N, ∃ d, x ∈ M.slab s d := by
  obtain ⟨s,hs⟩ := cycle (p := p) (N := N) M.whole.pos hx.1 hx.2
  have ht : Strip.period p M.whole.lo M.whole.pos = M.whole := Band.ext rfl (show M.whole.hi = _ from M.single).symm
  rw [ht] at hs
  obtain ⟨d,hd⟩ := M.cover _ hs
  exact ⟨s,d,(Band.mem_scale _ _ (factor_pos p s.val)).mpr hd⟩

theorem slab_in (s : Fin N) (d : D) (hx : x ∈ M.slab s d) :
    factor p s.val * M.whole.lo ≤ x ∧ x < factor p (s.val+1) * M.whole.lo := by
  have hp := factor_pos p s.val
  have hb := M.inside d ((Band.mem_scale _ _ hp).mp hx)
  have ht := (div_lt_iff₀' hp).mp hb.2
  rw [M.single] at ht
  constructor
  · exact (le_div_iff₀' hp).mp hb.1
  · simpa only [factor,pow_succ,mul_assoc] using ht

theorem slabs_sep (i j : Fin N × D) (hne : i ≠ j) :
    Disjoint (M.slab i.1 i.2 : Set ℝ) (M.slab j.1 j.2 : Set ℝ) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hle {s t : Fin N} {d e : D} (h : x ∈ M.slab s d) (k : x ∈ M.slab t e) : t ≤ s := by
    by_contra! hlt
    have hh : factor p (s.val+1) ≤ factor p t.val :=
      pow_le_pow_right₀ (prime_gt p).le hlt
    exact (M.slab_in s d h).2.not_ge <| (mul_le_mul_of_nonneg_right hh M.whole.pos.le).trans
      (M.slab_in t e k).1
  have he := le_antisymm (hle hy hx) (hle hx hy)
  apply hne
  refine Prod.ext he ?_
  by_contra hd
  rw [he] at hx
  exact Set.disjoint_left.mp (M.sep _ _ hd) ((Band.mem_scale _ _ (factor_pos p j.1.val)).mp hx) ((Band.mem_scale _ _ (factor_pos p j.1.val)).mp hy)

end Mesh
end OAI.NumberTheory.Beal.Jets
end
end FileGBMesh

section FileGBRange
/-!
# 两种截断的等同

公共网格以层数为上界。素数幂表以端点比为上界。每个非空交集同时满足两个界。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets Finset
open scoped Classical

variable {p : Nat.Primes} {N T : ℕ} {D E G : Type} [Fintype E] [Group G]
variable (u : E → Band G) (M : Mesh p N D)

def onMesh : Prop := M.Aligned (fun i => (u i).lo) (fun i => (u i).hi)

theorem atPower_onMesh (h : onMesh u M) (ht : capIndex u ≤ T) (φ : G) :
    atPower u p.val T φ = atPower u p.val N φ := by
  unfold atPower
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  let f (j : ℕ) := if φ^j = (u i).tag * (u k).tag⁻¹ then
      Real.log p.val * ((u i).amp * (u k).amp) *
        contact (u i).lo (u i).hi (factor p j * (u k).lo) (factor p j * (u k).hi)
    else 0
  have hz (j : ℕ) (hj : ¬ j ≤ min T N) : f j = 0 := by
    have hh : (u i).hi ≤ factor p j * (u k).lo := by
      by_contra! ha
      have h₁ : p.val^j ≤ ⌊(u i).hi/(u k).lo⌋₊ := Nat.le_floor (by
        have he := (lt_div_iff₀ (u k).pos).mpr ha
        unfold factor at he
        exact_mod_cast he.le)
      refine hj (le_min ((Nat.lt_pow_self p.property.one_lt).le.trans
        (h₁.trans ((lt_capIndex u i k).trans ht))) ?_)
      by_contra! hn
      have hw : factor p N ≤ factor p j := pow_le_pow_right₀ (prime_gt p).le hn.le
      exact ha.not_ge ((h.2.1 i).trans
        (mul_le_mul hw (h.1 k) M.whole.pos.le (factor_pos p j).le))
    simp [f,no_overlap hh]
  have he (n : ℕ) (hn : min T N ≤ n) :
      ∑ j ∈ Icc 1 (min T N), f j = ∑ j ∈ Icc 1 n, f j := by
    refine Finset.sum_subset (fun j hj => mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hn⟩) ?_
    intro j hj hp
    exact hz j fun hle => hp (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,hle⟩)
  exact (he T (min_le_left ..)).symm.trans (he N (min_le_right ..))

theorem realize (u : E → Band G) (p : Nat.Primes) :
    ∃ (N : ℕ) (D : Type) (_ : Fintype D) (M : Mesh p N D), onMesh u M :=
  Mesh.exists_mesh p _ _ fun i => (u i).pos

end Goldbach.Cubic.Period.Family
end
end FileGBRange

section FileGBSlabs
/-!
# 精确求出各层的对数长度、倒数长度和移位交长

只要求上下端点在同一个公共细分上恒定。移位阶数没有上界假设。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Mesh
open Finset

variable {p : Nat.Primes} {D E : Type} {N : ℕ} {M : Mesh p N D}
variable {lo hi : E → ℝ} {a b x : ℝ}

def active (M : Mesh p N D) (lo hi : E → ℝ) (i : E) (s : Fin N) (d : D) : Prop :=
  (M.slab s d).lo ∈ Set.Ico (lo i) (hi i)

def echo (M : Mesh p N D) (lo hi : E → ℝ) (i : E) (j : ℕ) (s : Fin N) (d : D) : Prop :=
  (M.slab s d).lo / factor p j ∈ Set.Ico (lo i) (hi i)

theorem slab_div (M : Mesh p N D) (s u : Fin N) (d : D) (j : ℕ) (h : j+u.val = s.val) :
    M.slab s d = (M.slab u d).scale (factor p j) (factor_pos ..) := by
  unfold slab tile
  rw [Band.scale_scale]
  have he : factor p j * factor p u.val = factor p s.val := by rw [factor,factor,← pow_add,h,factor]
  exact Band.ext (by simp [he]) (by simp [he])

theorem echo_eq (M : Mesh p N D) (lo hi : E → ℝ) (i : E) (j : ℕ) (s u : Fin N) (d : D)
    (h : j+u.val = s.val) : M.echo lo hi i j s d ↔ M.active lo hi i u d := by
  rw [echo,active,M.slab_div s u d j h,Band.lo_scale,mul_div_cancel_left₀ _ (factor_pos ..).ne']

theorem below_base (M : Mesh p N D) (s : Fin N) (d : D) (j : ℕ) (h : s.val < j)
    (hx : x ∈ M.slab s d) : x / factor p j < M.whole.lo := by
  rw [div_lt_iff₀' (factor_pos ..)]
  exact (M.slab_in s d hx).2.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt p).le h) M.whole.pos.le)

namespace Aligned

theorem off (h : M.Aligned lo hi) (i : E) (j : ℕ) (s : Fin N) (d : D) (hs : s.val < j) :
    ¬ M.echo lo hi i j s d :=
  fun hh => (M.below_base s d j hs (M.slab s d).lo_mem).not_ge ((h.1 i).trans hh.1)

theorem delayed (h : M.Aligned lo hi) (i : E) (j : ℕ) (s : Fin N) (d : D)
    (hx : x ∈ M.slab s d) :
    x / factor p j ∈ Set.Ico (lo i) (hi i) ↔ M.echo lo hi i j s d := by
  by_cases hs : s.val < j
  · exact iff_of_false (fun hh => (M.below_base s d j hs hx).not_ge ((h.1 i).trans hh.1))
      (h.off i j s d hs)
  let u : Fin N := ⟨s.val-j,by omega⟩
  have he : j+u.val = s.val := by dsimp [u]; omega
  rw [M.echo_eq lo hi i j s u d he]
  rw [M.slab_div s u d j he,Band.mem_scale] at hx
  exact h.2.2 i u d _ hx

end Aligned

open scoped Classical

theorem sum_cells [Fintype D] (M : Mesh p N D) (L : ℝ → ℝ)
    (f : Fin N → D → Prop) (ha : M.whole.lo ≤ a) (hb : b ≤ M.upper)
    (hf : ∀ s d x, x ∈ M.slab s d → (x ∈ Set.Ico a b ↔ f s d)) :
    (∑ s, ∑ d, if f s d then L (M.slab s d).hi - L (M.slab s d).lo else 0) =
      if a < b then L b - L a else 0 := by
  by_cases hab : a < b
  · rw [ite_eq_left hab, ← Fintype.sum_prod_type',← Finset.sum_filter]
    refine Band.sum_steps (fun i : Fin N × D => M.slab i.1 i.2) L M.slabs_sep _ hab.le ?_
    intro x
    constructor
    · intro hx
      obtain ⟨s,d,hd⟩ := M.slab_cover (x := x) ⟨ha.trans hx.1,hx.2.trans_le hb⟩
      exact ⟨(s,d),mem_filter.mpr ⟨mem_univ _,(hf _ _ _ hd).mp hx⟩,hd⟩
    · rintro ⟨⟨s,d⟩,ht,hx⟩
      exact (hf _ _ _ hx).mpr (mem_filter.mp ht).2
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    intro hh
    have he := (hf s d _ (M.slab s d).lo_mem).mpr hh
    exact hab (he.1.trans_lt he.2)

namespace Aligned
variable [Fintype D]

theorem length (h : M.Aligned lo hi) (i : E) (he : lo i ≤ hi i) :
    (∑ s, ∑ d, if M.active lo hi i s d then (M.band d).len else 0) =
      Real.log (hi i / lo i) := by
  have hl := M.whole.pos.trans_le (h.1 i)
  have ht := M.sum_cells Real.log (M.active lo hi i) (h.1 i) (h.2.1 i) (h.2.2 i)
  simp_rw [← Band.len_eq,M.slab_len] at ht
  rw [ht,Real.log_div (hl.trans_le he).ne' hl.ne']
  split
  · rfl
  · rw [he.antisymm (le_of_not_gt (by assumption)),sub_self]

theorem weight (h : M.Aligned lo hi) (i : E) (he : lo i ≤ hi i) :
    (∑ s, ∑ d, if M.active lo hi i s d then (M.band d).width / factor p s.val else 0) =
      1 / lo i - 1 / hi i := by
  have ht := M.sum_cells (fun z => -(1/z)) (M.active lo hi i) (h.1 i) (h.2.1 i) (h.2.2 i)
  simp only [neg_sub_neg] at ht
  have heq (s : Fin N) (d : D) : 1 / (M.slab s d).lo - 1 / (M.slab s d).hi =
      (M.band d).width / factor p s.val := M.slab_width s d
  simp_rw [heq] at ht
  rw [ht]
  split
  · rfl
  · rw [he.antisymm (le_of_not_gt (by assumption)),sub_self]

def overlap (a b c d : ℝ) : ℝ :=
  if max a c < min b d then (max a c)⁻¹ - (min b d)⁻¹ else 0

theorem pair (h : M.Aligned lo hi) (i k : E) (j : ℕ) :
    (∑ s, ∑ d, if M.active lo hi i s d ∧ M.echo lo hi k j s d
        then (M.band d).width / factor p s.val else 0) =
    overlap (lo i) (hi i) (factor p j * lo k) (factor p j * hi k) := by
  let f s d := M.active lo hi i s d ∧ M.echo lo hi k j s d
  let a := max (lo i) (factor p j * lo k)
  let b := min (hi i) (factor p j * hi k)
  have ha : M.whole.lo ≤ a := (h.1 i).trans (le_max_left ..)
  have hb : b ≤ M.upper := (min_le_left ..).trans (h.2.1 i)
  have hf (s d x) (hx : x ∈ M.slab s d) : x ∈ Set.Ico a b ↔ f s d := by
    unfold f a b
    rw [← Set.Ico_inter_Ico,Set.mem_inter_iff,← h.delayed k j s d hx]
    refine and_congr (h.2.2 i s d _ hx) ?_
    rw [Set.mem_Ico,Set.mem_Ico,le_div_iff₀' (factor_pos ..),div_lt_iff₀' (factor_pos ..)]
  have ht := M.sum_cells (fun z => -(1/z)) f ha hb hf
  simp only [neg_sub_neg,one_div] at ht
  have heq (s : Fin N) (d : D) : (M.slab s d).lo⁻¹ - (M.slab s d).hi⁻¹ =
      (M.band d).width / factor p s.val := by simpa only [Band.width,one_div] using M.slab_width s d
  simp_rw [heq] at ht
  exact ht

end Aligned
end OAI.NumberTheory.Beal.Jets.Mesh
end
end FileGBSlabs

section FileGBCollate
/-!
# 全部输入带的精确素数幂配对

高带下标在前，低带在后。用端点交长代替网格内层号，不引入平滑误差。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Mesh

open Finset Goldbach.Arithmetic.Contact
open scoped Classical

variable {p : Nat.Primes} {D E G : Type} {N : ℕ} {M : Mesh p N D}
variable {lo hi : E → ℝ}

def select (M : Mesh p N D) (lo hi amp : E → ℝ) (s : Fin N) (d : D) (i : E) : ℝ :=
  if M.active lo hi i s d then amp i else 0

def portion (M : Mesh p N D) (lo hi : E → ℝ)
    (s : Fin N) (d : D) (j : ℕ) (i k : E) : ℝ :=
  if M.active lo hi i s d ∧ M.echo lo hi k j s d
  then (M.band d).width / factor p s.val else 0

def coefficient [Group G] (p : Nat.Primes) (φ : G) (tag : E → G) (amp : E → ℝ)
    (j : ℕ) (i k : E) : ℝ :=
  if φ^j = tag i*(tag k)⁻¹ then Real.log p.val * (amp i * amp k) else 0

variable [Fintype E] [Group G] [Fintype G]

def signal (M : Mesh p N D) (lo hi : E → ℝ) (tag : E → G) (amp : E → ℝ)
    (d : D) (s : Fin N) (g : G) : ℝ :=
  tagged tag (M.select lo hi amp s d) g

namespace Aligned

theorem signal_at (h : M.Aligned lo hi) (φ : G) (tag : E → G) (amp : E → ℝ)
    (s : Fin N) (d : D) :
    (M.band d).width * ((∑ u ∈ univ.filter (· < s),
      Real.log p.val * ∑ g, M.signal lo hi tag amp d s (φ^(s.val-u.val)*g) *
        M.signal lo hi tag amp d u g) / p.val ^ s.val) =
      ∑ j ∈ Icc 1 N, ∑ i, ∑ k,
        coefficient p φ tag amp j i k * M.portion lo hi s d j i k := by
  rw [← mul_div_assoc,← div_mul_eq_mul_div,Finset.mul_sum]
  apply delays
  · intro j u _ hju
    have he : s.val-u.val = j := by omega
    simp only [signal,he,times_tag,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [coefficient,portion,M.echo_eq lo hi k j s u d hju,select]
    by_cases ht : φ^j = tag i*(tag k)⁻¹
    · by_cases hx : M.active lo hi i s d <;> by_cases hy : M.active lo hi k u d <;>
        simp [ht,hx,hy,factor,mul_comm]
    · simp [ht]
  · intro j hj
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    simp [portion,h.off k j s d hj]

variable [Fintype D]

theorem powers (h : M.Aligned lo hi) (φ : G) (tag : E → G) (amp : E → ℝ) :
    (∑ d, (M.band d).width * Prism.powers φ p (M.signal lo hi tag amp d)) =
    ∑ i, ∑ k, ∑ j ∈ Icc 1 N,
      if φ^j = tag i*(tag k)⁻¹ then
        Real.log p.val * (amp i * amp k) *
          overlap (lo i) (hi i) (factor p j * lo k) (factor p j * hi k)
      else 0 := by
  conv_lhs =>
    arg 2
    ext d
    rw [Prism.powers,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h.signal_at φ tag amp]
  rw [sum_grid]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum,portion]
  rw [h.pair,coefficient,ite_mul,zero_mul]

theorem average (h : M.Aligned lo hi) (μ : G → ℝ) (tag : E → G) (amp : E → ℝ) :
    (∑ φ, μ φ * ∑ d, (M.band d).width * Prism.powers φ p (M.signal lo hi tag amp d)) =
    ∑ i, ∑ k, ∑ j ∈ Icc 1 N,
      (∑ φ ∈ univ.filter (fun φ : G => φ^j = tag i*(tag k)⁻¹), μ φ) *
      (Real.log p.val * (amp i * amp k) *
        overlap (lo i) (hi i) (factor p j * lo k) (factor p j * hi k)) := by
  simp_rw [h.powers]
  exact weighted_tags tag μ (Icc 1 N) (fun i k j => Real.log p.val * (amp i * amp k) *
    overlap (lo i) (hi i) (factor p j * lo k) (factor p j * hi k))

end Aligned

end OAI.NumberTheory.Beal.Jets.Mesh
end
end FileGBCollate

section FileGBPhysical
/-!
# 实际读数表上的各项

任意带族可有重复标签，多个同标签的重叠部分会累加阶数。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Mesh

open Finset Goldbach.Arithmetic.Contact NumberField
open scoped Classical

variable {p : Nat.Primes} {D E G : Type} {N : ℕ} {K : Type} [Field K] [NumberField K]
variable (M : Mesh p N D) (e : G ≃ (K →+* ℂ_[p]))

def toTable : Table p K D (Fin N ×ₗ G) where
  band := M.band
  pos := fun _ a => ((ofLex a).1.val,e (ofLex a).2)
  uniq _ := by
    intro a b h
    apply ofLex.injective
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  whole := M.whole
  single := M.single
  inside := M.inside
  sep := M.sep

variable [Fintype E] (lo hi : E → ℝ) (tag : E → G) (amp : E → ℕ)

def orders (d : D) (a : Fin N ×ₗ G) : ℕ :=
  ∑ i, if tag i = (ofLex a).2 then
    if M.active lo hi i (ofLex a).1 d then amp i else 0 else 0

theorem sample_orders :
    Table.sample (M.orders lo hi tag amp) =
      M.signal lo hi tag (fun i => (amp i:ℝ)) := by
  funext d s g
  unfold Table.sample orders signal tagged select
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((if tag i = g then if M.active lo hi i s d then amp i else 0 else 0 : ℕ) : ℝ) =
    if tag i = g then if M.active lo hi i s d then (amp i:ℝ) else 0 else 0
  simp only [Nat.cast_ite,Nat.cast_zero]

variable [Fintype G]

theorem sum_orders (d : D) (s : Fin N) :
    (∑ g, (M.orders lo hi tag amp d (toLex (s,g)) : ℝ)) =
      ∑ i, if M.active lo hi i s d then (amp i:ℝ) else 0 := by
  change (∑ g, Table.sample (M.orders lo hi tag amp) d s g) = _
  rw [M.sample_orders]
  exact sum_tag tag _

variable [Fintype D]

theorem moment (W : Fin N → D → ℝ) :
    (∑ d, ∑ s, (∑ g, (M.orders lo hi tag amp d (toLex (s,g)) : ℝ)) * W s d) =
      ∑ i, (amp i:ℝ) * ∑ s, ∑ d, if M.active lo hi i s d then W s d else 0 := by
  rw [Finset.sum_comm]
  simp_rw [M.sum_orders, Finset.sum_mul]
  rw [sum_outer]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]

variable {M lo hi}

namespace Aligned

theorem volume (h : M.Aligned lo hi) (he : ∀ i, lo i ≤ hi i) :
    (M.toTable e).volume (M.orders lo hi tag amp) =
      ∑ i, (amp i:ℝ) * Real.log (hi i / lo i) := by
  have ht := M.moment lo hi tag amp (fun _ d => (M.band d).len)
  have hx i := h.length i (he i)
  simp_rw [hx] at ht
  refine Eq.trans ?_ ht
  unfold Table.volume
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [lex_sum,Finset.sum_mul]
  rfl

theorem radial (h : M.Aligned lo hi) (he : ∀ i, lo i ≤ hi i) :
    (M.toTable e).radial (M.orders lo hi tag amp) =
      ∑ i, (amp i:ℝ) * (1/lo i-1/hi i) := by
  have ht := M.moment lo hi tag amp (fun s d => (M.band d).width / factor p s.val)
  have hx i := h.weight i (he i)
  simp_rw [hx] at ht
  refine Eq.trans ?_ ht
  rw [Table.radial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [lex_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [toTable,ofLex_toLex,← Finset.sum_div,factor]
  ring

def reading [Group G] (p : Nat.Primes) (N : ℕ) (lo hi : E → ℝ) (φ : G)
    (tag : E → G) (amp : E → ℕ) : ℝ :=
    ∑ i, ∑ k, ∑ j ∈ Icc 1 N, if φ^j = tag i*(tag k)⁻¹ then
        Real.log p.val * ((amp i:ℝ) * amp k) *
          overlap (lo i) (hi i) (factor p j * lo k) (factor p j * hi k)
      else 0

theorem cross [Group G] [LinearOrder G] (h : M.Aligned lo hi) (P : Prism p K) (φ : G)
    (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1) :
    (M.toTable e).cross P (M.orders lo hi tag amp) =
      reading p N lo hi φ tag amp := by
  refine Eq.trans ?_ (h.powers φ tag (fun i => (amp i:ℝ)))
  unfold Table.cross
  refine Finset.sum_congr rfl fun d _ => ?_
  change (M.band d).width * _ = _
  rw [(M.toTable e).pair_powers P e _ φ hu hf d (fun _ _ => rfl),M.sample_orders]

end Aligned
end OAI.NumberTheory.Beal.Jets.Mesh
end
end FileGBPhysical

section FileGBTransport
/-!
# 频率表的三种读数与原带族的三项一一对应

同一张表用于任意整数阶数，也用于抽取部分标签后重新加权的每个子族。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
variable {N T : ℕ} {D E G : Type} [Fintype E] [Fintype D] [Fintype G]
variable (u : E → Period.Band G) (M : Mesh p N D) (a : E → ℕ)

def marks := M.orders (fun i => (u i).lo) (fun i => (u i).hi) (fun i => (u i).tag) a

def withOrders : E → Period.Band G := fun i => { u i with amp := (a i:ℝ) }

omit [Fintype D] [Fintype G] [Fintype E] in
theorem same_orders (ha : ∀ i, (u i).amp = a i) : withOrders u a = u := by
  funext i
  simp only [withOrders, ← ha]

variable {M}

theorem moments (h : onMesh u M) (e : G ≃ (K →+* ℂ_[p])) :
    (M.toTable e).volume (marks u M a) = width (withOrders u a) ∧
    (M.toTable e).radial (marks u M a) = depth (withOrders u a) := by
  unfold onMesh at h
  exact ⟨h.volume e (fun i => (u i).tag) a (fun i => (u i).ordered),
    h.radial e (fun i => (u i).tag) a (fun i => (u i).ordered)⟩

theorem through [Group G] [LinearOrder G] (h : onMesh u M) (ht : capIndex u ≤ T)
    (e : G ≃ (K →+* ℂ_[p])) (P : Prism p K) (φ : G)
    (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1) :
    (M.toTable e).cross P (marks u M a) = atPower (withOrders u a) p.val T φ := by
  rw [atPower_onMesh (withOrders u a) M h ht φ]
  unfold onMesh at h
  exact h.cross e (fun i => (u i).tag) a P φ hu hf

variable [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] (v : FinPlace K)
variable (f : E → Period.Band Gal(K/ℚ)) {J : Mesh v.resPrime N D}

def actual (J : Mesh v.resPrime N D) :=
  J.toTable (Prism.branchEquiv (Prism.atPlace v))

theorem through_place (h : onMesh f J) (ht : capIndex f ≤ T)
    (P : Prism v.resPrime K) (φ : Gal(K/ℚ))
    (hd : ¬ (v.resPrime.val:ℤ) ∣ discr K) (hf : IsArithFrobAt ℤ φ v.asIdeal) :
    (actual v J).cross P (marks f J a) = atPower (withOrders f a) v.resPrime.val T φ :=
  through f a h ht _ P φ (Prism.unit_place v hd) (Prism.frob_place v hf)

theorem read_place (ha : ∀ i, (f i).amp = a i) (h : onMesh f J) (ht : capIndex f ≤ T)
    (P : Prism v.resPrime K) (φ : Gal(K/ℚ))
    (hd : ¬ (v.resPrime.val:ℤ) ∣ discr K) (hf : IsArithFrobAt ℤ φ v.asIdeal) :
    (actual v J).volume (marks f J a) = width f ∧
    (actual v J).radial (marks f J a) = depth f ∧
    (actual v J).cross P (marks f J a) = atPower f v.resPrime.val T φ := by
  obtain ⟨h₁,h₂⟩ := moments f a h (Prism.branchEquiv (Prism.atPlace v))
  have h₃ := through_place a v f h ht P φ hd hf
  rw [same_orders f a ha] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Goldbach.Cubic.Period.Family
end


/-!
# 每个非分歧素数的真实位置加权

直接对全部上方有限位分配权重，无须取剩余类的代表。
The ramification criterion follows OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace Goldbach.Cubic
open NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

namespace Shares

theorem weighted (p : Nat.Primes) (h : ¬ (p.val:ℤ) ∣ discr K)
    (f : Gal(K/ℚ) → ℝ) (q : FinPlace K → ℝ)
    (hf : ∀ v, v.resPrime = p → ∀ g, IsArithFrobAt ℤ g v.asIdeal → f g = q v) :
    ∑ g, primeShare K g p.val * f g = ∑ v ∈ pPlaces K p.val, v.place.weight * q v := by
  have hu (v : FinPlace K) (hv : v ∈ pPlaces K p.val) : v.e = 1 := by
    have hn := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp p.property)).mp h
    exact hn.ramificationIdx_eq_one ⟨by rw [v.under_int,mem_pPlaces_iff.mp hv]⟩
  have hm (g : Gal(K/ℚ)) : primeShare K g p.val = mass g p := by
    rw [local_formula g p h,marked_eq g p hu,mass_eq]
  simp only [hm,mass,frobPlaces,Finset.sum_mul,Finset.sum_filter,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨g,hg⟩ := exists_isFrob (hu v hv)
  have hp := mem_pPlaces_iff.mp hv
  have ha : IsArithFrobAt ℤ g v.asIdeal := by
    intro x
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hg.2 x
  rw [Finset.sum_eq_single_of_mem g (mem_univ _),ite_eq_left hg,hf v hp g ha]
  intro k _ hne
  exact ite_eq_right (fun hk => hne (IsFrob.unique hk hg))

end Shares

namespace Period.Family
variable {E : Type} [Fintype E] (f : E → Band Gal(K/ℚ)) {T A : ℕ}

def localSum (A T : ℕ) (q : FinPlace K → ℝ) :=
  ∑ p ∈ Iic T with p.Prime ∧ A < p, ∑ v ∈ pPlaces K p, v.place.weight * q v

theorem on_places (ht : capIndex f ≤ T)
    (hd : ∀ p : ℕ, p.Prime → A < p → ¬ (p:ℤ) ∣ discr K)
    (q : FinPlace K → ℝ)
    (hf : ∀ v : FinPlace K, A < v.resPrime.val → v.resPrime.val ≤ T →
      ∀ g, IsArithFrobAt ℤ g v.asIdeal → atPower f v.resPrime.val T g = q v) :
    cost (primeShare K) A f f 1 = localSum A T q := by
  rw [decompose _ _ f ht,localSum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp
  refine Shares.weighted ⟨p,h₂⟩ (hd p h₂ h₃) (atPower f p T) q ?_
  intro v hv g hg
  have he : v.resPrime.val = p := congrArg Subtype.val hv
  rw [← he] at h₁ h₃ ⊢
  exact hf v h₃ (mem_Iic.mp h₁) g hg

end Period.Family
end Goldbach.Cubic
end


/-!
# 所有非分歧底素数的有限表示

区间端点只需对每个底素数切一次。之后任意改阶数、换参数或选上方位置，
仍可复用同一张表。右端与实际表中所选的棱镜无关。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets NumberField
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable {E G : Type} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {T A : ℕ}

structure Chart (u : E → Band G) (p : Nat.Primes) where
  N : ℕ
  D : Type
  finite : Fintype D
  mesh : Mesh p N D
  good : onMesh u mesh

variable [Fintype E]

def chart [Group G] (u : E → Band G) (p : Nat.Primes) : Chart u p :=
  Classical.choice (by
    obtain ⟨N,D,h,M,hM⟩ := realize u p
    exact ⟨⟨N,D,h,M,hM⟩⟩)

variable (u : E → Band Gal(K/ℚ)) (a : E → ℕ)

def target (A : ℕ) (u : E → Band Gal(K/ℚ)) :=
  cost (primeShare K) A u u 1

variable [LinearOrder Gal(K/ℚ)]
variable (m : ∀ p, Chart u p) (P : ∀ v : FinPlace K, Prism v.resPrime K)

def value (v : FinPlace K) :=
  letI := (m v.resPrime).finite
  (actual v (m v.resPrime).mesh).cross (P v) (marks u (m v.resPrime).mesh a)

theorem table_sum (ht : capIndex u ≤ T)
    (hd : ∀ p : ℕ, p.Prime → A < p → ¬ (p:ℤ) ∣ discr K) :
    target A (withOrders u a) = localSum A T (value u a m P) := by
  refine on_places (withOrders u a) ht hd _ ?_
  intro v hv _ g hg
  letI := (m v.resPrime).finite
  exact (through_place a v u (m v.resPrime).good ht (P v) g
    (hd _ v.resPrime.property hv) hg).symm

theorem table_direct (ha : ∀ i, (u i).amp = a i) (ht : capIndex u ≤ T)
    (hd : ∀ p : ℕ, p.Prime → A < p → ¬ (p:ℤ) ∣ discr K) :
    target A u = localSum A T (value u a m P) := by
  have h := table_sum u a m P ht hd
  rwa [same_orders u a ha] at h

end Goldbach.Cubic.Period.Family
end
end FileGBTransport

section FileGBBranches
/-!
# 从标记叶到任意有限乘法树

每一步乘法都保留两端的阶数之和。允许在中间节点换成具有较窄类型的代表，
只检查差在目标深度的读数。原叶片可以是未标记的零阶输入。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
variable {x y : W.Val (fun _ => 𝓞 K)} {C : Cut} {D : Band} {t : ℝ} {n : ℕ}

inductive Branches (L : ScaledModel v κ) (W : World L.series) (g : Gal(K/ℚ)) :
    Cut → Band → ℕ → ℝ → W.Val (fun _ => 𝓞 K) → Prop where
  | basal {C : Cut} {D : Band} {t : ℝ} {x : W.Val (fun _ => 𝓞 K)} : W.HasTapMod C 0 0 x → Branches L W g C D 0 t x
  | known {C : Cut} {D : Band} {n : ℕ} {t : ℝ} {x : W.Val (fun _ => 𝓞 K)} : W.HasTapMod C t 0 x → Branches L W g C D n t x
  | leaf {C : Cut} {D : Band} {t : ℝ} {x : W.Val (fun _ => 𝓞 K)} : L.RealizesProfile W C (D.up 0 t) (g • x) → Branches L W g C D 1 t x
  | add {C : Cut} {D : Band} {n : ℕ} {t : ℝ} {x y : W.Val (fun _ => 𝓞 K)} :
      Branches L W g C D n t x → Branches L W g C D n t y → Branches L W g C D n t (x+y)
  | linear {C : Cut} {D : Band} {n : ℕ} {t : ℝ} {x : W.Val (fun _ => 𝓞 K)} :
      Branches L W g C D n t x → ∀ c : 𝓞 K, Branches L W g C D n t (c • x)
  | narrow {C : Cut} {D : Band} {n : ℕ} {t : ℝ} {x y : W.Val (fun _ => 𝓞 K)} :
      Branches L W g C D n t x → W.Typed C.J y → W.HasTapMod C t 0 (y-x) →
      Branches L W g (.full C.J) D n t y
  | product {a : Angle} {D : Band} {m n : ℕ} {t u : ℝ} {x y : W.Val (fun _ => 𝓞 K)} :
      3*t ≤ u → Branches L W g (.full a.left) (a.leaf D) m u x →
      Branches L W g (.full a.right) (a.leaf D) n u y →
      Branches L W g a.cut D (m+n) t (x*y)

theorem Strip.leaf_wants {p : Nat.Primes} {b : Budget p} {q : ℝ} (hq : 0 < q)
    (a : Angle) (D : Band) (ht : 0 ≤ t) :
    (leaf b hq a D t).Wants q (a.leaf D) t := by
  constructor
  · intro r hr
    refine (leaf_le hq r hr).trans ?_
    by_cases hd : q*r ∈ a.leaf D
    · rw [Band.up_of_mem _ _ _ hd,max_eq_right ht]
    · rwa [Band.up_of_notMem _ _ _ hd]
  · intro r hr hd
    refine le_antisymm ((leaf_le hq r hr).trans ?_) (Strip.nonneg _ _)
    rw [Band.up_of_notMem _ _ _ hd]

theorem Frame.to_full {Q : BProbe L.series C.J T.X} (ht : W.Typed C.J x)
    (hx : W.Supplies C Q (T.push W x)) :
    W.Supplies (.full C.J) Q (T.push W x) := by
  apply World.supplies_full.mpr
  rw [← Q.raw.res_focus 0 C.le,World.has_res C.le]
  exact ⟨ht.map (fun i z => T.global i z), hx⟩

variable [IsGalois ℚ K] {g : Gal(K/ℚ)}

theorem Branches.supplies (hr : Ready T) {s : ℕ} (hs : s ≤ b.shifts)
    (h : Branches L W g C D n t x) (hn : 2*n ≤ b.n)
    {q : Strip b} (hq : q.Wants (freq v κ s) D t) :
    W.Supplies C (T.jet C.J (s,Prism.branchEquiv (Prism.atPlace v) g) n q) (T.push W x) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  induction h generalizing q with
  | basal h =>
    rw [T.jet_zero _ (s := (s,Prism.branchEquiv (Prism.atPlace v) g)) hs,World.supplies_bot]
    exact World.has_tap.mpr ⟨h.typed.map (fun i z => T.global i z),h.floor.map (fun i z => T.global i z)⟩
  | known h => exact Frame.supply_exact (T.ceil_jet _ _ _ hq.1) h
  | leaf h => exact hr.marker hs h (Band.window_up ..) hq.le
  | add _ _ ih jh => rw [map_add]; exact (ih hn hq).add (jh hn hq)
  | linear _ c ih => exact Frame.supply_smul (T.stable_jet _ _ _ _) (ih hn hq) c
  | narrow _ ht hd ih =>
    apply Frame.to_full ht
    have he := (ih hn hq).add (Frame.supply_exact (T.ceil_jet _ _ _ hq.1) hd)
    rwa [← map_add,add_comm,sub_add_cancel] at he
  | @product a D m n t u x y ht _ _ ih jh =>
    have hu : 0 ≤ u := (mul_nonneg (by norm_num) hq.1.nonneg).trans ht
    have hle : t ≤ (1-a.η)/2 * u :=
      (show t ≤ 1/3*u by linarith).trans
        (mul_le_mul_of_nonneg_right (by linarith [a.small]) hu)
    have hl := Strip.leaf_wants (b := b) (freq_pos (v := v) (m := s) hr.pos) a D hu
    have hx := ih (by omega) hl
    have hy := jh (by omega) hl
    refine Frame.product_order hs hn ?_ ?_ hx hy
    · refine hq.gate ?_ (Strip.lit_leaf _ hu) Strip.lit_bot
      simpa using hle
    · refine hq.gate ?_ Strip.lit_bot (Strip.lit_leaf _ hu)
      simpa using hle

end OAI.NumberTheory.Beal.Jets
end

noncomputable section
namespace Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith NumberField Finset
open Jets ProbeCalculus Cone Filter
open scoped Classical
abbrev TagBand := OAI.NumberTheory.Beal.Band

variable {G E D : Type} [Fintype E] {N : ℕ}
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {v : FinPlace K}
variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series} {C : Cut}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
variable {d H : ℝ} {n : ℕ} [NeZero n]
variable {x : W.Val (fun _ => 𝓞 K)}

def counts (u : E → Period.Band G) (a : E → ℕ) (g : G) (t : ℝ) :=
  ∑ i, if (u i).tag = g then if t ∈ Set.Ico (u i).lo (u i).hi then a i else 0 else 0

def cell (u : E → Period.Band G) (I : TagBand) : Prop :=
  ∀ i t, t ∈ I → (t ∈ Set.Ico (u i).lo (u i).hi ↔ I.lo ∈ Set.Ico (u i).lo (u i).hi)

variable (u : E → Period.Band Gal(K/ℚ)) (a : E → ℕ)

def markedOn (L : ScaledModel v κ) (W : World L.series) (C : Cut) (hk : 0 < κ)
    (H : ℝ) (x : W.Val (fun _ => 𝓞 K)) : Prop :=
  ∀ (g : Gal(K/ℚ)) (I : TagBand), cell u I →
    Branches L W g C (I.scale κ hk) (counts u a g I.lo) H x

variable [Fintype D] (M : Mesh v.resPrime N D)

omit [Fintype D] in
theorem wanted (hr : Ready T) (hh : (actual v M).fits b H) (i : D) (s : Fin N) :
    ((actual v M).rect b H i).Wants (freq v κ s) ((M.slab s i).scale κ hr.pos) H := by
  have h := (actual v M).flat hh i
  refine ⟨h.ceil,fun r _ h₀ => h.onBand fun hmem => h₀ ?_⟩
  change κ * factor v.resPrime s.val * r ∈
    ((M.band i).scale _ (factor_pos v.resPrime s.val)).scale κ hr.pos
  rw [mul_assoc,OAI.NumberTheory.Beal.Band.mul_mem_scale,OAI.NumberTheory.Beal.Band.mul_mem_scale]
  exact hmem

omit [Fintype D] in
theorem counts_at (i : D) (z : Fin N ×ₗ Gal(K/ℚ)) :
    counts u a (ofLex z).2 (M.slab (ofLex z).1 i).lo = marks u M a i z := by
  unfold counts marks Mesh.orders Mesh.active
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (u j).tag = (ofLex z).2
  · by_cases h' : (M.slab (ofLex z).1 i).lo ∈ Set.Ico (u j).lo (u j).hi <;> simp [h,h']
  · simp [h]

set_option maxHeartbeats 480000 in
theorem give (hr : Ready T) (hn : v.resPrime.val ^ b.n ∣ n)
    (hm : onMesh u M) (hh : (actual v M).fits b H) (hl : (actual v M).legal b)
    (ha : 2 * ∑ i, a i ≤ b.n) (hx : W.HasTapMod C d 0 x)
    (ht : markedOn u a L W C hr.pos H x) :
    W.Supplies C ((actual v M).bundle T C.J hn (marks u M a) H) (fun i w => modO n (x i w)) := by
  apply (actual v M).from_cells hn _ _ hx
  intro i z
  have hce : cell u (M.slab (ofLex z).1 i) := fun j => hm.2.2 j _ _
  have hb : marks u M a i z ≤ ∑ j, a j := by
    unfold marks Mesh.orders
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> simp
  have he := ht (ofLex z).2 _ hce
  rw [counts_at u a M i z] at he
  exact he.supplies hr (hl i z)
    ((Nat.mul_le_mul_left 2 hb).trans ha) (wanted M hr hh i (ofLex z).1)

end Goldbach.Cubic.Period.Family
end
end FileGBBranches

section FileGBLayers
/-!
# 按高层和层差分别记权的完整接触表

等频项占一半，低到高的项只计一次。权可以逐层变化，适用于分歧位。
-/

noncomputable section
namespace Goldbach.Arithmetic.Contact
open Finset
open scoped Classical

variable {E G : Type} [Fintype G] [Fintype E]

theorem tagged_mixed (tag : E → G) (Q : G → G → ℝ) (x y : E → ℝ) :
    mixed Q (tagged tag x) (tagged tag y) =
      ∑ i, ∑ k, Q (tag i) (tag k) * (x i * y k) := by
  have h (g : G) : ∑ h, Q g h * (tagged tag x g * tagged tag y h) =
      ∑ k, Q g (tag k) * (tagged tag x g * y k) := by
    simpa only [mul_assoc] using pair_tag tag y (fun h => Q g h * tagged tag x g)
  simp only [mixed,h]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i k => Q (tag i) (tag k)*(x i*y k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [mul_assoc,mul_comm (y k)] using pair_tag tag x (fun g => Q g (tag k)*y k)

theorem zeroth {N : ℕ} (f : ℕ → ℝ) : ∑ j ∈ Iic N, f j = f 0 + ∑ j ∈ Icc 1 N, f j := by
  have he : Iic N = insert 0 (Icc 1 N) := by ext x; simp only [mem_Iic,mem_insert,mem_Icc]; omega
  rw [he,Finset.sum_insert (by simp)]

end Goldbach.Arithmetic.Contact

namespace OAI.NumberTheory.Beal.Jets.Mesh
open Goldbach.Arithmetic.Contact Finset
open scoped Classical

variable {p : Nat.Primes} {N : ℕ} {D E G : Type} [Fintype E] [Group G] [Fintype G]
variable {M : Mesh p N D} {lo hi : E → ℝ}

def partWeight (j : ℕ) : ℝ := if j = 0 then 1/2 else 1

variable (Q : Fin N → ℕ → G → G → ℝ) (tag : E → G) (amp : E → ℝ)

def chunk (M : Mesh p N D) (lo hi : E → ℝ)
    (Q : Fin N → ℕ → G → G → ℝ) (tag : E → G) (amp : E → ℝ)
    (s : Fin N) (d : D) (j : ℕ) (i k : E) :=
  partWeight j * (Q s j (tag i) (tag k) * (amp i * amp k)) * M.portion lo hi s d j i k

theorem atom (M : Mesh p N D) (lo hi : E → ℝ) (s u : Fin N) (d : D) (j : ℕ)
    (hju : j+u.val = s.val) :
    (M.band d).width / factor p s.val *
      (partWeight j * mixed (Q s j) (M.signal lo hi tag amp d s) (M.signal lo hi tag amp d u)) =
      ∑ i, ∑ k, M.chunk lo hi Q tag amp s d j i k := by
  change (M.band d).width / factor p s.val * (partWeight j * mixed (Q s j)
    (tagged tag (M.select lo hi amp s d)) (tagged tag (M.select lo hi amp u d))) = _
  simp only [tagged_mixed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [chunk,portion,select,M.echo_eq lo hi k j s u d hju]
  by_cases hx : M.active lo hi i s d <;> by_cases hy : M.active lo hi k u d <;>
    simp [hx,hy,mul_comm]

namespace Aligned

theorem at_layer (h : M.Aligned lo hi) (s : Fin N) (d : D) :
    (M.band d).width *
      ((mixed (Q s 0) (M.signal lo hi tag amp d s) (M.signal lo hi tag amp d s) / 2 +
        ∑ u ∈ univ.filter (· < s),
          mixed (Q s (s.val-u.val)) (M.signal lo hi tag amp d s) (M.signal lo hi tag amp d u)) /
        p.val ^ s.val) =
      ∑ j ∈ Iic N, ∑ i, ∑ k, M.chunk lo hi Q tag amp s d j i k := by
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, mul_add, Finset.mul_sum, zeroth]
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa only [partWeight,ite_true,one_div,inv_mul_eq_div,factor] using
      M.atom Q tag amp lo hi s s d 0 (zero_add _)
  apply delays
  · intro j u hj hju
    have he : s.val - u.val = j := by omega
    rw [he]
    simpa only [partWeight,ite_eq_right (show j ≠ 0 from by omega),one_mul,factor] using
      M.atom Q tag amp lo hi s u d j hju
  · intro j hj
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    simp [chunk,portion,h.off k j s d hj]

variable [Fintype D]

theorem layered (h : M.Aligned lo hi) :
    (∑ d, (M.band d).width * levels (fun s u => Q s (s.val-u.val))
       (M.signal lo hi tag amp d) (fun s => p.val ^ s.val)) =
      ∑ i, ∑ k, ∑ j ∈ Iic N, ∑ s, ∑ d, M.chunk lo hi Q tag amp s d j i k := by
  conv_lhs =>
    arg 2
    ext d
    rw [levels,Finset.mul_sum]
    simp only [Nat.sub_self]
  rw [Finset.sum_comm]
  simp_rw [h.at_layer Q tag amp]
  rw [sum_grid]

end Aligned
end OAI.NumberTheory.Beal.Jets.Mesh
end

/-!
# 固定底素数上一致的逐层绝对界

同层取一整元区分给定两嵌入。异层使用行和。常数与精度、
层号、网格、切分及局部棱镜的选择均无关。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset Goldbach.Arithmetic.Contact

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem uniform_same (σ τ : K →+* ℂ_[p]) :
    ∃ C : ℝ, ∀ (P : Prism p K) (s : ℕ), P.contactAt s 0 σ τ ≤ C := by
  by_cases h : σ = τ
  · subst τ
    exact ⟨0,fun P s => (P.contactAt_diagonal s σ).le⟩
  obtain ⟨x,hx⟩ : ∃ x : 𝓞 K, σ x ≠ τ x := by
    by_contra! hn
    exact h (Fontaine.branch_ext hn)
  have h0 := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  exact ⟨_,fun P s => P.contactAt_upper s 0 σ τ x h0 (by simp)⟩

def Bounded (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (P : Prism p K) s j σ τ, P.contactAt s j σ τ ≤ C

theorem uniform_bound (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    ∃ C, Bounded p K C := by
  classical
  choose c hc using (fun x : (K →+* ℂ_[p]) × (K →+* ℂ_[p]) => uniform_same x.1 x.2)
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨max B (Real.log p.val), (Real.log_natCast_nonneg _).trans (le_max_right ..),?_⟩
  intro P s j σ τ
  rcases j.eq_zero_or_pos with h|h
  · subst j
    exact (hc (σ,τ) P s).trans ((hB ⟨(σ,τ),rfl⟩).trans (le_max_left ..))
  · refine le_trans ?_ (le_max_right _ _)
    rw [← P.row_total s j σ h]
    exact Finset.single_le_sum (f := fun y => P.contactAt s j σ y)
      (fun y _ => P.contactAt_nonneg s j σ y) (mem_univ τ)

variable {G : Type} [Group G] [Fintype G] {C : ℝ}

theorem Bounded.average (hb : Bounded p K C)
    (P : Prism p K) (e : G ≃ (K →+* ℂ_[p])) (s j : ℕ) (g h : G) :
    |shifted (P.indexed e s j) g h| ≤ C := by
  rw [abs_of_nonneg (shifted_nonneg (P.indexed e s j) (fun _ _ => P.contactAt_nonneg ..) g h)]
  exact shifted_le _ (fun _ => hb.2 ..)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-!
# 固定同一个局部参数，平均所有标签的右平移

对角层和正幂均保留，即使底素数分歧也可使用。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Mesh

open Goldbach.Arithmetic.Contact NumberField Finset
open scoped Classical

variable {p : Nat.Primes} {N : ℕ} {D E G : Type} [Fintype E] [Group G] [Fintype G]
variable {M : Mesh p N D} {lo hi : E → ℝ}

def atDelay (Q : Fin N → Fin N → G → G → ℝ) (s : Fin N) (j : ℕ) :=
  Q s ⟨s.val-j, lt_of_le_of_lt (Nat.sub_le ..) s.isLt⟩

omit [Group G] in
theorem levels_delay (Q : Fin N → Fin N → G → G → ℝ) (x : Fin N → G → ℝ) (w : Fin N → ℝ) :
    levels Q x w = levels (fun s u => atDelay Q s (s.val-u.val)) x w := by
  have he (s u : Fin N) (h : u ≤ s) : atDelay Q s (s.val-u.val) = Q s u :=
    congrArg (Q s) (Fin.ext (Nat.sub_sub_self h))
  unfold levels
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [he s s le_rfl]
  apply congrArg (fun z => (mixed (Q s s) (x s) (x s) / 2 + z) / w s)
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [he s u (mem_filter.mp hu).2.le]

omit [Fintype G] in
theorem signal_shift (M : Mesh p N D) (lo hi : E → ℝ) (tag : E → G) (a : E → ℝ)
    (r : G) (d : D) :
    M.signal lo hi (fun i => tag i*r) a d = fun s g => M.signal lo hi tag a d s (g*r⁻¹) := by
  funext s g
  simp only [signal,tagged,eq_mul_inv_iff_mul_eq]

variable [Fintype D] {K : Type} [Field K] [NumberField K]
variable (P : Prism p K) (e : G ≃ (K →+* ℂ_[p]))
variable (tag : E → G) (a : E → ℕ)

def layers (M : Mesh p N D) (lo hi : E → ℝ) (tag : E → G) (a : E → ℝ)
    (Q : Fin N → Fin N → G → G → ℝ) :=
  ∑ d, (M.band d).width * levels Q (M.signal lo hi tag a d) (fun s => p.val ^ s.val)

theorem layers_eq (h : M.Aligned lo hi) (Q : Fin N → Fin N → G → G → ℝ) (x : E → ℝ) :
    M.layers lo hi tag x Q =
    ∑ i, ∑ k, ∑ j ∈ Iic N, ∑ s, ∑ d, M.chunk lo hi (atDelay Q) tag x s d j i k := by
  unfold layers
  simp_rw [levels_delay Q]
  exact h.layered (atDelay Q) tag x

variable [LinearOrder G]

omit [Group G] in
theorem real_layers (M : Mesh p N D) (lo hi : E → ℝ) :
    (M.toTable e).cross P (M.orders lo hi tag a) =
      M.layers lo hi tag (fun i => (a i:ℝ)) (P.stack e) := by
  unfold Table.cross layers
  refine Finset.sum_congr rfl fun d _ => ?_
  change (M.band d).width * _ = _
  rw [(M.toTable e).pair_levels P e _ d (fun _ _ => rfl),M.sample_orders]

theorem average_layers (M : Mesh p N D) (lo hi : E → ℝ) :
    (∑ r : G, (M.toTable e).cross P (M.orders lo hi (fun i => tag i*r) a)) /
        (Fintype.card G:ℝ) =
      M.layers lo hi tag (fun i => (a i:ℝ)) (fun s u => shifted (P.stack e s u)) := by
  simp_rw [real_layers P e]
  unfold layers
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum,mul_div_assoc,average_levels]
  simp_rw [M.signal_shift]

theorem average_contact (h : M.Aligned lo hi) :
    (∑ r : G, (M.toTable e).cross P (M.orders lo hi (fun i => tag i*r) a)) /
        (Fintype.card G:ℝ) =
    ∑ i, ∑ k, ∑ j ∈ Iic N, ∑ s, ∑ d,
      M.chunk lo hi (atDelay fun s u => shifted (P.stack e s u)) tag
        (fun i => (a i:ℝ)) s d j i k := by
  rw [average_layers,layers_eq tag h]

end OAI.NumberTheory.Beal.Jets.Mesh
end
end FileGBLayers

section FileScalarCore
/-!
# 分块比较的实变量公共定义

上界只用有限个延迟与置换，算术权和端点处半开约定在应用中固定。
-/

noncomputable section
namespace Goldbach.Triangle.Phase
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G]
def common (W : ℝ → ℝ) (_ : G) := W

def wave (R : ℝ → ℝ) (b T γ y : ℝ) : ℝ :=
  if b ≤ y ∧ y < b + T then Real.exp (y/2) * R (γ*y) else 0

def perturb (W : ℝ → ℝ) (a : G → ℝ) (R : ℝ → ℝ) (δ b T γ : ℝ) (g : G) (y : ℝ) :=
  W y + (δ * wave R b T γ y) * a g

def mass (U : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, (∑ g, U g y) * Real.exp (-t*y)

def main (U : G → ℝ → ℝ) : ℝ := mass U 0 * mass U 1 / (Fintype.card G : ℝ)

def pair (U : G → ℝ → ℝ) (σ : G) (x y : ℝ) : ℝ :=
  (∑ g, U g (y-x) * U (σ*g) y) * Real.exp (-y)

def paired (U : G → ℝ → ℝ) (σ : G) (x : ℝ) : ℝ :=
  ∫ y, pair U σ x y

def Good (U : G → ℝ → ℝ) : Prop :=
  ∀ σ : G, ∀ x : ℝ, 0 ≤ x → Integrable (pair U σ x)


def spanEnd (m : ℕ) : ℝ := (m:ℝ) * Real.log 2
def block (b : ℕ) := Ico (spanEnd b) (spanEnd (b+1))
def height (b : ℕ) : ℝ := (2:ℝ)^(b/2+1)

def Supported (m : ℕ) (U : G → ℝ → ℝ) : Prop :=
  ∀ g : G, ∀ y : ℝ, y ∉ Ico 0 (spanEnd m) → U g y = 0

def Simple (m : ℕ) (U : G → ℝ → ℝ) : Prop :=
  Supported m U ∧ ∀ b : ℕ, b < m →
    ∃ (tag : G) (r : ℝ), r ∈ Icc (spanEnd b) (spanEnd (b+1)) ∧
      ∀ g : G, ∀ y ∈ block b, U g y = if g = tag ∧ r ≤ y then height b else 0

def Test (m : ℕ) (U : G → ℝ → ℝ) : Prop :=
  Supported m U ∧ ∀ b : ℕ, b < m → ∀ g : G, MonotoneOn (U g) (block b) ∧
      ∀ y ∈ block b, 0 ≤ U g y ∧ U g y ≤ 4 * height b

variable {ι : Type}

def charge (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (U : G → ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, w i * paired U (σ i) (x i)

end Goldbach.Triangle.Phase
end
end FileScalarCore

section FileScalarGood
/-!
# 有限分块测试函数的可测性和可积性

先在各块作单调延拓，再取半开区间上的限制。以下支配函数与标签、阈值
及平移量无关，故也能用于单块随机替换时的二重积分。
-/
noncomputable section
namespace Goldbach.Triangle.Phase
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {m b c : ℕ} {U : G → ℝ → ℝ}

namespace Mix

theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem span_add (b : ℕ) : spanEnd (b+1) = spanEnd b + Real.log 2 := by
  simp [spanEnd, add_mul]

theorem span_mono : Monotone spanEnd := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) log_pos.le

theorem span_nonneg (b : ℕ) : 0 ≤ spanEnd b := mul_nonneg (Nat.cast_nonneg _) log_pos.le

theorem ht_pos (b : ℕ) : 0 < height b := by unfold height; positivity
theorem ht_mono : Monotone height := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i / 2 + 1 ≤ j / 2 + 1)

theorem cover {y : ℝ} (hy : y ∈ Ico 0 (spanEnd m)) :
    ∃ b < m, y ∈ block b := by
  induction m with
  | zero => simp [spanEnd] at hy
  | succ n ih =>
    by_cases h : y < spanEnd n
    · obtain ⟨i,hi,hiy⟩ := ih ⟨hy.1,h⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,hiy⟩
    · exact ⟨n,Nat.lt_succ_self _,le_of_not_gt h,hy.2⟩

theorem inside {y : ℝ} (hb : b < m) (hy : y ∈ block b) : y ∈ Ico 0 (spanEnd m) :=
  ⟨(span_nonneg b).trans hy.1, hy.2.trans_le (span_mono hb)⟩

theorem unique {y : ℝ} (hb : y ∈ block b) (hc : y ∈ block c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact ((hb.2.trans_le (span_mono h)).not_ge hc.1).elim
  · exact h
  · exact ((hc.2.trans_le (span_mono h)).not_ge hb.1).elim

def cap (m : ℕ) (B : ℝ) : ℝ → ℝ :=
  (Ico 0 (spanEnd m)).indicator (fun _ => B)

theorem cap_int (m : ℕ) (B : ℝ) : Integrable (cap m B) := by
  rw [cap, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

def row (U : G → ℝ → ℝ) (t y : ℝ) := (∑ g, U g y) * Real.exp (-t*y)

theorem row_meas {α : Type} [MeasurableSpace α] {V : α → G → ℝ → ℝ} {y : α → ℝ}
    (hy : Measurable y) (hv : ∀ g, Measurable fun p => V p g (y p)) (t : ℝ) :
    Measurable fun p => row (V p) t (y p) :=
  (Finset.measurable_fun_sum _ (fun g _ => hv g)).mul ((measurable_const.mul hy).exp)

theorem pair_meas {α : Type} [MeasurableSpace α] {V : α → G → ℝ → ℝ} {y : α → ℝ}
    (hy : Measurable y) (σ : G) (x : ℝ)
    (hv : ∀ g, Measurable fun p => V p g (y p))
    (hw : ∀ g, Measurable fun p => V p g (y p - x)) :
    Measurable fun p => pair (V p) σ x (y p) :=
  (Finset.measurable_fun_sum _ (fun g _ => (hw g).mul (hv (σ*g)))).mul hy.neg.exp

theorem cap_bound {f : G → ℝ} {B t y : ℝ} (ht : 0 ≤ t)
    (hp : ∀ g, 0 ≤ f g) (hb : ∀ g, f g ≤ B)
    (hz : y ∉ Ico 0 (spanEnd m) → ∀ g, f g = 0) :
    ‖(∑ g, f g) * Real.exp (-t*y)‖ ≤ cap m (Fintype.card G * B) y := by
  by_cases h : y ∈ Ico 0 (spanEnd m)
  · have hs := Finset.sum_nonneg (s := Finset.univ) (fun g _ => hp g)
    rw [Real.norm_of_nonneg (mul_nonneg hs (Real.exp_pos _).le), cap, indicator_of_mem h]
    refine (mul_le_of_le_one_right hs (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) h.1))).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun g _ => hb g))
  · simp [cap, h, hz h]

end Mix
open Mix

theorem Test.meas (h : Test m U) (g : G) : Measurable (U g) := by
  have aux (b : ℕ) (hb : b < m) : Measurable ((block b).indicator (U g)) := by
    obtain ⟨hm,hu⟩ := h.2 b hb g
    obtain ⟨f,hf,he⟩ := hm.exists_monotone_extension
      ⟨0,by rintro _ ⟨y,hy,rfl⟩; exact (hu y hy).1⟩
      ⟨4 * height b,by rintro _ ⟨y,hy,rfl⟩; exact (hu y hy).2⟩
    have heq : (block b).indicator (U g) = (block b).indicator f := by
      funext y
      by_cases hy : y ∈ block b
      · rw [indicator_of_mem hy, indicator_of_mem hy, he hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    rw [heq]
    exact hf.measurable.indicator measurableSet_Ico
  have e : U g = fun y => ∑ b ∈ Finset.range m, (block b).indicator (U g) y := by
    funext y
    by_cases hy : y ∈ Ico 0 (spanEnd m)
    · obtain ⟨b,hb,hyb⟩ := cover hy
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb), indicator_of_mem hyb]
      exact fun c _ hne => indicator_of_notMem (fun hc => hne (Mix.unique hc hyb)) _
    · rw [h.1 g y hy]
      exact (Finset.sum_eq_zero (fun b hb => indicator_of_notMem
        (fun hby => hy (inside (Finset.mem_range.mp hb) hby)) _)).symm
  rw [e]
  exact Finset.measurable_fun_sum _ fun b hb => aux b (Finset.mem_range.mp hb)

theorem Test.bounds (h : Test m U) (g : G) (y : ℝ) :
    0 ≤ U g y ∧ U g y ≤ 4 * height m := by
  by_cases hy : y ∈ Ico 0 (spanEnd m)
  · obtain ⟨b,hb,hyb⟩ := cover hy
    obtain ⟨hl,hu⟩ := (h.2 b hb g).2 y hyb
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_left (ht_mono hb.le) (by norm_num))⟩
  · rw [h.1 g y hy]
    exact ⟨le_rfl,mul_nonneg (by norm_num) (ht_pos m).le⟩

theorem Test.row_cap (h : Test m U) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ‖row U t y‖ ≤ cap m (Fintype.card G * (4 * height m)) y :=
  cap_bound (f := fun g => U g y) ht (fun g => (h.bounds g y).1)
    (fun g => (h.bounds g y).2) (fun hy g => h.1 g y hy)

theorem Test.pair_cap (h : Test m U) (σ : G) (x y : ℝ) :
    ‖pair U σ x y‖ ≤ cap m (Fintype.card G * ((4 * height m) * (4 * height m))) y := by
  have hh := cap_bound (m := m) (y := y) (f := fun g => U g (y-x) * U (σ*g) y)
    (by norm_num : (0:ℝ) ≤ 1)
    (fun g => mul_nonneg (h.bounds _ _).1 (h.bounds _ _).1)
    (fun g => mul_le_mul (h.bounds _ _).2 (h.bounds _ _).2
      (h.bounds _ _).1 (mul_nonneg (by norm_num) (ht_pos m).le))
    (fun hy g => by rw [h.1 _ _ hy, mul_zero])
  simpa only [pair, neg_one_mul] using hh

theorem Test.row_int (h : Test m U) {t : ℝ} (ht : 0 ≤ t) : Integrable (row U t) :=
  (cap_int _ _).mono' (row_meas (V := fun _ => U) measurable_id h.meas t).aestronglyMeasurable
    (ae_of_all _ (h.row_cap ht))

theorem Test.good (h : Test m U) : Good U := by
  intro σ x _
  exact (cap_int _ _).mono' (pair_meas (V := fun _ => U) measurable_id σ x h.meas
    (fun g => (h.meas g).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
    (ae_of_all _ (h.pair_cap σ x))

end Goldbach.Triangle.Phase
end
end FileScalarGood

section FileScalarAtoms
/-!
# 半开右尾的参数化与两项质量

切口可以等于块的右端点。此时右尾为空，标签仍可任意选取。
先把 Simple 逐点写成有限和，再计算不带权和指数加权的积分。
-/
noncomputable section
namespace Goldbach.Triangle.Phase.Contact
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {m b : ℕ} {r : ℕ → ℝ} {U : G → ℝ → ℝ}

def Cut (m : ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ b < m, r b ∈ Icc (spanEnd b) (spanEnd (b+1))

def tail (r : ℕ → ℝ) (b : ℕ) : ℝ → ℝ :=
  (Ico (r b) (spanEnd (b+1))).indicator (fun _ => height b)

def atoms (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) (g : G) (y : ℝ) : ℝ :=
  ∑ b ∈ Finset.range m, if g = t b then tail r b y else 0

def mass0 (m : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ b ∈ Finset.range m, height b * (spanEnd (b+1) - r b)

def mass1 (m : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ b ∈ Finset.range m, height b * (Real.exp (-(r b)) - Real.exp (-spanEnd (b+1)))

theorem tail_sub (hr : Cut m r) (hb : b < m) :
    Ico (r b) (spanEnd (b+1)) ⊆ block b :=
  fun _ hy => ⟨(hr b hb).1.trans hy.1,hy.2⟩

omit [Group G] [Fintype G] in
theorem atoms_out (t : ℕ → G) (hr : Cut m r) (g : G) (y : ℝ)
    (hy : y ∉ Ico 0 (spanEnd m)) : atoms m t r g y = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  have hb' := Finset.mem_range.mp hb
  have hn : y ∉ Ico (r b) (spanEnd (b+1)) :=
    fun h => hy (Mix.inside hb' (tail_sub hr hb' h))
  simp [tail,indicator_of_notMem hn]

omit [Group G] [Fintype G] in
theorem atoms_on (t : ℕ → G) (hr : Cut m r) (hb : b < m) (g : G) (y : ℝ)
    (hy : y ∈ block b) :
    atoms m t r g y = if g = t b ∧ r b ≤ y then height b else 0 := by
  unfold atoms
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)]
  · by_cases he : g = t b <;> simp [tail, indicator, hy.2, he]
  · intro c hc hne
    have hn : y ∉ Ico (r c) (spanEnd (c+1)) :=
      fun h => hne (Mix.unique (tail_sub hr (Finset.mem_range.mp hc) h) hy)
    simp [tail,indicator_of_notMem hn]

omit [Group G] [Fintype G] in
theorem simple_atoms (t : ℕ → G) (hr : Cut m r) : Simple m (atoms m t r) :=
  ⟨atoms_out t hr, fun b hb => ⟨t b,r b,hr b hb,atoms_on t hr hb⟩⟩

omit [Fintype G] in
theorem simple_iff : Simple m U ↔ ∃ (t : ℕ → G) (r : ℕ → ℝ), Cut m r ∧ U = atoms m t r := by
  constructor
  · intro h
    choose tag cut hc he using h.2
    let t (b : ℕ) : G := if hb : b < m then tag b hb else 1
    let r (b : ℕ) : ℝ := if hb : b < m then cut b hb else spanEnd b
    have ht (b : ℕ) (hb : b < m) : t b = tag b hb := dite_eq_left hb
    have hr (b : ℕ) (hb : b < m) : r b = cut b hb := dite_eq_left hb
    have hcut : Cut m r := by
      intro b hb
      rw [hr b hb]
      exact hc b hb
    refine ⟨t,r,hcut,?_⟩
    funext g y
    by_cases hy : y ∈ Ico 0 (spanEnd m)
    · obtain ⟨b,hb,hyb⟩ := Mix.cover hy
      rw [atoms_on t hcut hb g y hyb,he b hb g y hyb,ht b hb,hr b hb]
    · rw [h.1 g y hy,atoms_out t hcut g y hy]
  · rintro ⟨t,r,hcut,rfl⟩
    exact simple_atoms t hcut

omit [Group G] in
theorem sum_atoms (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) (y : ℝ) :
    (∑ g, atoms m t r g y) = ∑ b ∈ Finset.range m, tail r b y := by
  unfold atoms
  rw [Finset.sum_comm]
  simp

/-- 同一个指数积分用于单个右尾和两个平移右尾的交。 -/
def arc (l u : ℝ) : ℝ → ℝ := (Ico l u).indicator (fun y => Real.exp (-y))

theorem exp_int (l : ℝ) : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ici l) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_neg_Ioi l

theorem arc_int (l u : ℝ) : Integrable (arc l u) := by
  rw [arc,integrable_indicator_iff measurableSet_Ico]
  exact (exp_int l).mono_set Ico_subset_Ici_self

theorem arc_eval (l u : ℝ) :
    (∫ y, arc l u y) = max (Real.exp (-l) - Real.exp (-u)) 0 := by
  rw [arc,integral_indicator measurableSet_Ico]
  rcases le_total l u with h | h
  · rw [← intervalIntegral.integral_Ici_sub_Ici (exp_int l) h,
      integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi,integral_exp_neg_Ioi]
    exact (max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))).symm
  · rw [Ico_eq_empty_of_le h,setIntegral_empty,
      max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]

theorem tail_int (r : ℕ → ℝ) (b : ℕ) : Integrable (tail r b) := by
  rw [tail,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem tail_eval (hr : Cut m r) (hb : b < m) :
    (∫ y, tail r b y) = height b * (spanEnd (b+1) - r b) := by
  rw [tail,integral_indicator measurableSet_Ico,setIntegral_const,
    Real.volume_real_Ico_of_le (hr b hb).2,smul_eq_mul,mul_comm]

theorem tail_weight (r : ℕ → ℝ) (b : ℕ) (y : ℝ) :
    tail r b y * Real.exp (-y) = height b * arc (r b) (spanEnd (b+1)) y := by
  by_cases hy : y ∈ Ico (r b) (spanEnd (b+1))
  · rw [tail,arc,indicator_of_mem hy,indicator_of_mem hy]
  · rw [tail,arc,indicator_of_notMem hy,indicator_of_notMem hy,zero_mul,mul_zero]

omit [Group G] in
theorem mass_zero (t : ℕ → G) (hr : Cut m r) : mass (atoms m t r) 0 = mass0 m r := by
  unfold mass mass0
  simp only [sum_atoms,neg_zero,zero_mul,Real.exp_zero,mul_one]
  rw [integral_finsetSum _ (fun b _ => tail_int r b)]
  exact Finset.sum_congr rfl (fun b hb => tail_eval hr (Finset.mem_range.mp hb))

omit [Group G] in
theorem mass_one (t : ℕ → G) (hr : Cut m r) : mass (atoms m t r) 1 = mass1 m r := by
  unfold mass mass1
  simp only [sum_atoms,neg_one_mul,Finset.sum_mul,tail_weight]
  rw [integral_finsetSum _ (fun b _ => (arc_int (r b) (spanEnd (b+1))).const_mul (height b))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [integral_const_mul,arc_eval,max_eq_left
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (hr b (Finset.mem_range.mp hb)).2)))]

omit [Group G] in
theorem main_eq (t : ℕ → G) (hr : Cut m r) :
    main (atoms m t r) = mass0 m r * mass1 m r / (Fintype.card G : ℝ) := by
  rw [main,mass_zero t hr,mass_one t hr]

end Goldbach.Triangle.Phase.Contact
end
end FileScalarAtoms

section FileScalarContact
/-!
# 有限延迟表的接触长度公式

在 y−x 处读低块 d，在 y 处读高块 b。第一项选出的标签是 t d，
第二项必须满足 σ * t d = t b。交集仍是半开区间，空交集贡献零。
-/
noncomputable section
namespace Goldbach.Triangle.Phase.Contact
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {ι : Type} {m : ℕ} {r : ℕ → ℝ}

/-- 在 exp(−y) 坐标下的接触长度。 -/
def overlap (r : ℕ → ℝ) (x : ℝ) (d b : ℕ) : ℝ :=
  max (min (Real.exp (-r b)) (Real.exp (-(r d + x))) -
    max (Real.exp (-spanEnd (b+1))) (Real.exp (-(spanEnd (d+1) + x)))) 0

def value (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) (σ : G) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.range m, ∑ b ∈ Finset.range m,
    if σ * t d = t b then height d * height b * overlap r x d b else 0

def objective (s : Finset ι) (w x : ι → ℝ) (σ : ι → G)
    (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, w i * value m t r (σ i) (x i)) -
    mass0 m r * mass1 m r / (Fintype.card G : ℝ)

def Bound (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (m : ℕ) (C : ℝ) : Prop :=
  ∀ t r, Cut m r → objective s w x σ m t r ≤ C*m

/-- 指数积分的一对端点。 -/
def contactArc (r : ℕ → ℝ) (x : ℝ) (d b : ℕ) : ℝ → ℝ :=
  arc (max (r b) (r d + x)) (min (spanEnd (b+1)) (spanEnd (d+1) + x))

theorem in_intersection (r : ℕ → ℝ) (x : ℝ) (d b : ℕ) (y : ℝ) :
    y ∈ Ico (max (r b) (r d + x)) (min (spanEnd (b+1)) (spanEnd (d+1) + x)) ↔
    y-x ∈ Ico (r d) (spanEnd (d+1)) ∧ y ∈ Ico (r b) (spanEnd (b+1)) := by
  rw [mem_Ico,mem_Ico,mem_Ico,max_le_iff,lt_min_iff,le_sub_iff_add_le,sub_lt_iff_lt_add]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,h.1.1,h.2.1⟩, fun h => ⟨⟨h.2.1,h.1.1⟩,h.2.2,h.1.2⟩⟩

theorem tails_eq (r : ℕ → ℝ) (x : ℝ) (d b : ℕ) (y : ℝ) :
    tail r d (y-x) * tail r b y * Real.exp (-y) =
      height d * height b * contactArc r x d b y := by
  by_cases hd : y-x ∈ Ico (r d) (spanEnd (d+1))
  · by_cases hb : y ∈ Ico (r b) (spanEnd (b+1))
    · rw [tail,tail,contactArc,arc,indicator_of_mem hd,indicator_of_mem hb,
        indicator_of_mem ((in_intersection r x d b y).mpr ⟨hd,hb⟩)]
    · have hn := mt (in_intersection r x d b y).mp (fun h => hb h.2)
      rw [tail,tail,contactArc,arc,indicator_of_notMem hb,indicator_of_notMem hn,
        mul_zero,zero_mul,mul_zero]
  · have hn := mt (in_intersection r x d b y).mp (fun h => hd h.1)
    rw [tail,contactArc,arc,indicator_of_notMem hd,indicator_of_notMem hn,
      zero_mul,zero_mul,mul_zero]

theorem contact_eval (r : ℕ → ℝ) (x : ℝ) (d b : ℕ) :
    (∫ y, contactArc r x d b y) = overlap r x d b := by
  have ha : Antitone fun u : ℝ => Real.exp (-u) :=
    fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg h)
  rw [contactArc,arc_eval,overlap]
  have h₁ := ha.map_max (a := r b) (b := r d + x)
  have h₂ := ha.map_min (a := spanEnd (b+1)) (b := spanEnd (d+1) + x)
  rw [h₁,h₂]

omit [Group G] in
/-- 先对原标签求和，固定低块后只剩 t d 这一项。 -/
theorem select_low (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) (z : ℝ) (f : G → ℝ) :
    (∑ g, atoms m t r g z * f g) =
      ∑ d ∈ Finset.range m, tail r d z * f (t d) := by
  unfold atoms
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single_of_mem (t d) (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · intro g _ hne
    rw [ite_eq_right hne,zero_mul]

def piece (t : ℕ → G) (r : ℕ → ℝ) (σ : G) (x : ℝ) (d b : ℕ) (y : ℝ) : ℝ :=
  if σ * t d = t b then height d * height b * contactArc r x d b y else 0

theorem pair_atoms (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) (σ : G) (x y : ℝ) :
    pair (atoms m t r) σ x y =
      ∑ d ∈ Finset.range m, ∑ b ∈ Finset.range m, piece t r σ x d b y := by
  rw [pair,select_low m t r (y-x) (fun g => atoms m t r (σ*g) y),Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [atoms,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases he : σ * t d = t b
  · rw [piece,ite_eq_left he,ite_eq_left he,tails_eq]
  · rw [piece,ite_eq_right he,ite_eq_right he,mul_zero,zero_mul]

omit [Fintype G] in
theorem piece_int (t : ℕ → G) (r : ℕ → ℝ) (σ : G) (x : ℝ) (d b : ℕ) :
    Integrable (piece t r σ x d b) := by
  change Integrable (fun y => piece t r σ x d b y)
  by_cases he : σ * t d = t b
  · simp only [piece,ite_eq_left he,contactArc]
    exact (arc_int _ _).const_mul _
  · simp only [piece,ite_eq_right he]
    exact integrable_zero _ _ _

omit [Fintype G] in
theorem piece_eval (t : ℕ → G) (r : ℕ → ℝ) (σ : G) (x : ℝ) (d b : ℕ) :
    (∫ y, piece t r σ x d b y) =
      if σ * t d = t b then height d * height b * overlap r x d b else 0 := by
  by_cases he : σ * t d = t b
  · simp only [piece,ite_eq_left he,integral_const_mul,contact_eval]
  · simp [piece,he]

/-- 两个块和有限，故可对每项独立积分。公式甚至允许负延迟。 -/
theorem paired_eq (m : ℕ) (t : ℕ → G) (r : ℕ → ℝ) (σ : G) (x : ℝ) :
    paired (atoms m t r) σ x = value m t r σ x := by
  have hi (d : ℕ) : Integrable (fun y =>
      ∑ b ∈ Finset.range m, piece t r σ x d b y) :=
    integrable_finsetSum _ fun b _ => piece_int t r σ x d b
  unfold paired value
  simp_rw [pair_atoms]
  rw [integral_finsetSum _ (fun d _ => hi d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ (fun b _ => piece_int t r σ x d b)]
  exact Finset.sum_congr rfl fun b _ => piece_eval t r σ x d b

variable {s : Finset ι} {w x : ι → ℝ} {σ : ι → G} {C : ℝ}

theorem objective_eq (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (t : ℕ → G) (hr : Cut m r) :
    charge s w x σ (atoms m t r) - main (atoms m t r) = objective s w x σ m t r := by
  simp only [objective,charge,paired_eq,main_eq t hr]

/-- 用纯端点不等式提供 Simple 上界，亦可把已有上界还原到给定切口。 -/
theorem simple_bound_iff :
    (∀ U, Simple m U → charge s w x σ U - main U ≤ C*m) ↔ Bound s w x σ m C := by
  constructor
  · intro h t r hr
    rw [← objective_eq s w x σ t hr]
    exact h _ (simple_atoms t hr)
  · intro h U hu
    obtain ⟨t,r,hr,rfl⟩ := simple_iff.mp hu
    rw [objective_eq s w x σ t hr]
    exact h t r hr

end Goldbach.Triangle.Phase.Contact
end
end FileScalarContact

section FileScalarDyadic
/-!
# 只测试共同二进网格上的端点

在第 b 块用 z b = exp(−r b) 表示右尾。对 n ≥ m，每个块的上下界都在
步长为 2^(−n) 的网格上，因而逐个向下取整不会离开允许区间。
不需要权重同号，也不必把极限移入积分。
-/
noncomputable section
namespace Goldbach.Triangle.Phase.Contact
open Set Filter Topology
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {ι : Type} {m n b : ℕ}
  {r z : ℕ → ℝ} {k : ℕ → ℕ}
  {s : Finset ι} {w x : ι → ℝ} {σ : ι → G} {C : ℝ}

def zMass0 (m : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ b ∈ Finset.range m, height b * Real.log (2^(b+1) * z b)

def zMass1 (m : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ b ∈ Finset.range m, height b * (z b - ((2:ℝ)^(b+1))⁻¹)

def zOverlap (z : ℕ → ℝ) (x : ℝ) (d b : ℕ) : ℝ :=
  max (min (z b) (z d / Real.exp x) -
    max ((2:ℝ)^(b+1))⁻¹ (((2:ℝ)^(d+1))⁻¹ / Real.exp x)) 0

def zValue (m : ℕ) (t : ℕ → G) (z : ℕ → ℝ) (g : G) (v : ℝ) : ℝ :=
  ∑ d ∈ Finset.range m, ∑ b ∈ Finset.range m,
    if g * t d = t b then height d * height b * zOverlap z v d b else 0

def zObjective (s : Finset ι) (w x : ι → ℝ) (σ : ι → G)
    (m : ℕ) (t : ℕ → G) (z : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, w i * zValue m t z (σ i) (x i)) -
    zMass0 m z * zMass1 m z / (Fintype.card G : ℝ)

def Mesh (m n : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ b < m, 2^(n-(b+1)) ≤ k b ∧ k b ≤ 2^(n-b)

def grid (n : ℕ) (k : ℕ → ℕ) (b : ℕ) : ℝ := (k b : ℝ) / 2^n

/-- 在整数 k 上验证完全显式的端点上界。 -/
def GridBound (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (m : ℕ) (C : ℝ) : Prop :=
  ∀ n, m ≤ n → ∀ t k, Mesh m n k → zObjective s w x σ m t (grid n k) ≤ C*m

theorem exp_span (b : ℕ) : Real.exp (-spanEnd b) = ((2:ℝ)^b)⁻¹ := by
  rw [Real.exp_neg,spanEnd,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem mass0_z (h : ∀ b < m, z b = Real.exp (-r b)) :
    mass0 m r = zMass0 m z := by
  unfold mass0 zMass0
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [h b (Finset.mem_range.mp hb),
    Real.log_mul (by positivity : (2:ℝ)^(b+1) ≠ 0) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp,
    spanEnd, sub_eq_add_neg]

theorem mass1_z (h : ∀ b < m, z b = Real.exp (-r b)) :
    mass1 m r = zMass1 m z := by
  unfold mass1 zMass1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [h b (Finset.mem_range.mp hb),exp_span]

theorem overlap_z {d : ℕ} (hd : z d = Real.exp (-r d)) (hb : z b = Real.exp (-r b))
    (v : ℝ) : overlap r v d b = zOverlap z v d b := by
  have shift (y : ℝ) : Real.exp (-(y+v)) = Real.exp (-y) / Real.exp v := by
    rw [neg_add,Real.exp_add,Real.exp_neg v,div_eq_mul_inv]
  rw [overlap,zOverlap,shift,shift,exp_span,exp_span,hb,hd]

omit [Fintype G] in
theorem value_z (h : ∀ b < m, z b = Real.exp (-r b)) (t : ℕ → G) (g : G) (v : ℝ) :
    value m t r g v = zValue m t z g v := by
  unfold value zValue
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun b hb => ?_
  rw [overlap_z (h d (Finset.mem_range.mp hd)) (h b (Finset.mem_range.mp hb))]

theorem objective_z (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (t : ℕ → G)
    (h : ∀ b < m, z b = Real.exp (-r b)) :
    objective s w x σ m t r = zObjective s w x σ m t z := by
  simp only [objective,zObjective,value_z h,mass0_z h,mass1_z h]

/-- 在每个允许的网格上，块边界乘分母后都是整数。 -/
theorem span_count (hb : b ≤ n) :
    Real.exp (-spanEnd b) * 2^n = ((2^(n-b) : ℕ) : ℝ) := by
  rw [exp_span,mul_comm,← pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hb]
  norm_cast

def recover (z : ℕ → ℝ) (b : ℕ) : ℝ := -Real.log (z b)

theorem grid_box (hm : m ≤ n) (hk : Mesh m n k) (hb : b < m) :
    grid n k b ∈ Icc (Real.exp (-spanEnd (b+1))) (Real.exp (-spanEnd b)) := by
  have hp : 0 < (2:ℝ)^n := by positivity
  rw [mem_Icc,grid,le_div_iff₀ hp,div_le_iff₀ hp,
    span_count (show b+1 ≤ n from le_trans hb hm),span_count (hb.le.trans hm)]
  exact_mod_cast hk b hb

theorem grid_cut (hm : m ≤ n) (hk : Mesh m n k) :
    Cut m (recover (grid n k)) ∧
    ∀ b < m, grid n k b = Real.exp (-recover (grid n k) b) := by
  have he (j : ℕ) (hj : j < m) : grid n k j = Real.exp (-recover (grid n k) j) := by
    have hp := (Real.exp_pos _).trans_le (grid_box hm hk hj).1
    rw [recover,neg_neg,Real.exp_log hp]
  refine ⟨?_,he⟩
  intro j hj
  have hz := grid_box hm hk hj
  rw [mem_Icc,he j hj,Real.exp_le_exp,Real.exp_le_exp,neg_le_neg_iff,neg_le_neg_iff] at hz
  exact ⟨hz.2,hz.1⟩

def index (n : ℕ) (r : ℕ → ℝ) (b : ℕ) : ℕ :=
  ⌊Real.exp (-r b) * (2:ℝ)^n⌋₊

theorem index_mesh (hm : m ≤ n) (hr : Cut m r) : Mesh m n (index n r) := by
  intro j hj
  have hp : 0 ≤ (2:ℝ)^n := by positivity
  have hl := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (hr j hj).2)) hp)
  have hu := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (hr j hj).1)) hp)
  rw [span_count (show j+1 ≤ n from le_trans hj hm),Nat.floor_natCast] at hl
  rw [span_count (hj.le.trans hm),Nat.floor_natCast] at hu
  exact ⟨hl,hu⟩

theorem grid_limit (r : ℕ → ℝ) :
    Tendsto (fun n => recover (grid n (index n r))) atTop (𝓝 r) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hp := Real.exp_pos (-r j)
  have ht : Tendsto (fun n => grid n (index n r) j) atTop (𝓝 (Real.exp (-r j))) :=
    (tendsto_nat_floor_mul_div_atTop hp.le).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  simpa only [recover,Real.log_exp,neg_neg] using (ht.log hp.ne').neg

omit [Fintype G] in
theorem value_continuous (m : ℕ) (t : ℕ → G) (g : G) (v : ℝ) :
    Continuous (fun r => value m t r g v) := by
  unfold value
  refine continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun b _ => ?_
  by_cases he : g * t d = t b
  · simp only [ite_eq_left he,overlap]
    fun_prop
  · simp only [ite_eq_right he]
    exact continuous_const

theorem objective_continuous (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (m : ℕ) (t : ℕ → G) :
    Continuous (fun r => objective s w x σ m t r) := by
  have h₀ : Continuous (mass0 m) := by
    unfold mass0
    refine continuous_finsetSum _ fun b _ => ?_
    fun_prop
  have h₁ : Continuous (mass1 m) := by
    unfold mass1
    refine continuous_finsetSum _ fun b _ => ?_
    fun_prop
  unfold objective
  refine Continuous.sub ?_ ((h₀.mul h₁).div_const _)
  exact continuous_finsetSum s fun i _ =>
    continuous_const.mul (value_continuous m t (σ i) (x i))

/-- 每个实切口都由保持合法性的共同二进网格逼近。 -/
theorem bound_grid_iff : Bound s w x σ m C ↔ GridBound s w x σ m C := by
  constructor
  · intro h n hm t k hk
    obtain ⟨hr,he⟩ := grid_cut hm hk
    rw [← objective_z s w x σ t he]
    exact h t _ hr
  · intro h t r hr
    have ht := ((objective_continuous s w x σ m t).tendsto r).comp (grid_limit r)
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop m] with n hn
    have hk := index_mesh hn hr
    change objective s w x σ m t (recover (grid n (index n r))) ≤ C*m
    rw [objective_z s w x σ t (grid_cut hn hk).2]
    exact h n hn t _ hk

theorem simple_grid_iff :
    (∀ U, Simple m U → charge s w x σ U - main U ≤ C*m) ↔ GridBound s w x σ m C :=
  simple_bound_iff.trans bound_grid_iff

end Goldbach.Triangle.Phase.Contact
end
end FileScalarDyadic
