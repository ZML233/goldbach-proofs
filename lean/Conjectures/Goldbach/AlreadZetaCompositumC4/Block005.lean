import Conjectures.Goldbach.AlreadZetaCompositumC4.Block004
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.NumberField.ClassNumber

section FileQWLink
/-!
# 临界点的有符号零阶与有限素数幂窗

原卷 P.M29129.w991658 的第 133–147 行需要两个诱导项的有符号阶数非负。
这里从 C3 的欧拉对数公式出发独立证明该整数的有限窗极限。
不经过任意表示、谱矩阵正定性或高斯窗的同时逼近。
上游原始证明 Copyright 2026 Levent Alpöge。可读版 Copyright 2026 Andrew V. Sutherland。
原作 Alpöge、匿名合作者与 Claude。许可 Apache-2.0。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology Metric NumberField ArtinLSeries
open Goldbach.Compositum.Continuation
open ArtinLSeries.RestrictMapQTheory

/-- 两个复函数相差指数级数因子。由于变量沿负方向平移，
指数的导数等于底域对数导数减上域对数导数。 -/
theorem log_identity {ι : Type*} (D : Data ι) {A B : ℂ → ℂ} {ρ : ℂ}
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hn : A (ray ρ 0) ≠ 0)
    (he : ∀ᶠ w in 𝓝 0, Complex.exp (D.series 0 w) * A (ray ρ w) = B (ray ρ w)) :
    D.series 1 =ᶠ[𝓝 0] traceAt A ρ - traceAt B ρ := by
  have hr : Continuous (ray ρ) := continuous_const.sub continuous_id
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), A (ray ρ w) ≠ 0 :=
    (ha.continuous.comp hr).continuousAt.eventually_ne hn
  have hl := logDeriv_congr_nhds
    (show (fun w => Complex.exp (D.series 0 w) * (A ∘ ray ρ) w) =ᶠ[𝓝 0] B ∘ ray ρ from he)
  filter_upwards [hl, hne, ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/8)] with w hw hn' hw'
  have hdr : HasDerivAt (ray ρ) (-1) w := (hasDerivAt_id' w).const_sub (ρ+1)
  have hd := D.deriv_series 0 hw'
  have hx : logDeriv (fun t => Complex.exp (D.series 0 t)) w = D.series 1 w := by
    rw [logDeriv_apply, hd.cexp.deriv]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  change logDeriv (fun t => Complex.exp (D.series 0 t) * (A ∘ ray ρ) t) w =
    logDeriv (B ∘ ray ρ) w at hw
  rw [logDeriv_fun_mul (f := fun t => Complex.exp (D.series 0 t)) (g := A ∘ ray ρ)
    w (Complex.exp_ne_zero _) hn' hd.cexp.differentiableAt
      ((ha _).comp w hdr.differentiableAt), hx,
    logDeriv_comp (ha _) hdr.differentiableAt, logDeriv_comp (hb _) hdr.differentiableAt,
    hdr.deriv] at hw
  change D.series 1 w = logDeriv A (ray ρ w) - logDeriv B (ray ρ w)
  linear_combination hw

/-- 单个有限窗与有符号整数之间的误差对所有阶数绝对可和。 -/
theorem signed_error {ι : Type*} (D : Data ι) {A B : ℂ → ℂ} {ρ : ℂ}
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (ha2 : A 2 ≠ 0) (hb2 : B 2 ≠ 0)
    (ha0 : ∀ s : ℂ, ρ.re < s.re → A s ≠ 0) (hb0 : ∀ s : ℂ, ρ.re < s.re → B s ≠ 0)
    (he : ∀ᶠ w in 𝓝 0, Complex.exp (D.series 0 w) * A (ray ρ w) = B (ray ρ w)) :
    Summable (fun n => D.band n -
      ((analyticOrderNatAt A ρ : ℂ) - (analyticOrderNatAt B ρ : ℂ))) := by
  have hr : ρ.re < (ray ρ 0).re := by simp [ray]
  have hl := log_identity D ha hb (ha0 _ hr) he
  have atZero (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hn : F (ray ρ 0) ≠ 0) :
      AnalyticAt ℂ (traceAt F ρ) 0 :=
    ((hF.analyticAt _).deriv.div (hF.analyticAt _) hn).comp
      (show AnalyticAt ℂ (ray ρ) 0 from analyticAt_const.sub analyticAt_id)
  have h1 := order_error_summable ha ha2 ha0
  have h2 := order_error_summable hb hb2 hb0
  refine ((h1.sub h2).sub D.band_error).congr ?_
  intro n
  have hc : D.moment n = coeff (traceAt A ρ) n - coeff (traceAt B ρ) n := by
    rw [← D.coeff_series]
    unfold coeff
    rw [hl.iteratedDeriv_eq n, iteratedDeriv_sub (atZero A ha (ha0 _ hr)).contDiffAt
      (atZero B hb (hb0 _ hr)).contDiffAt, sub_div]
  simp only [hc]
  ring

variable {k K M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field M] [NumberField M] [IsGalois ℚ M]

/-- 直接用 C3 对子群诱导平凡特征标的定义，无需实际表示。 -/
def pair (H J : Subgroup Gal(M/ℚ)) (g : Gal(M/ℚ)) : ℂ :=
  subtypeToMonoidHom H (fun _ => 1) g - subtypeToMonoidHom J (fun _ => 1) g

/-- 商题采用的估计。每个临界点只需一条无界子序列上的实部上界。
所取两子群必须嵌套，常数二分之一利用了阶数为整数。 -/
def NestedBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H J : Subgroup Gal(L/ℚ)), H ≤ J → ∀ ρ : ℂ, ρ.re = 1/2 →
      ∃ᶠ n in atTop, (primeWindow (pair H J) ρ n).re ≤ 1/2

section
variable [Algebra k M] [Algebra K M] {A B : ℂ → ℂ}

/-- 右半平面内相除无需选取对数支，因为 C3 给的是指数恒等式。 -/
theorem pair_identity (ha : Regularizes k A) (hb : Regularizes K B)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ∀ᶠ w in 𝓝 0, Complex.exp ((primeData (pair (subgroupGal K M) (subgroupGal k M))
      hρ).series 0 w) * A (ray ρ w) = B (ray ρ w) := by
  have : IsGalois k M := IsGalois.tower_top_of_isGalois ℚ k M
  have : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  have hr : Continuous (ray ρ) := continuous_const.sub continuous_id
  have h0 : 1 < (ray ρ 0).re := by simp [ray, hρ]
  have he : ∀ᶠ w in 𝓝 0, 1 < (ray ρ w).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hr)).mem_nhds h0
  filter_upwards [he] with w hw
  unfold pair
  rw [series_zero, ha.2 _ hw, hb.2 _ hw, dedekindZetaEqExp_2 (K := k) (M := M) hw,
    dedekindZetaEqExp_2 (K := K) (M := M) hw, subIdentity_204 _ _ hw,
    mul_left_comm, ← Complex.exp_add, sub_add_cancel]

/-- 只需两个正规化函数在右侧无零。极限是底域的零阶减上域的零阶。 -/
theorem prime_order_limit (ha : Regularizes k A) (hb : Regularizes K B)
    (ha0 : ∀ s : ℂ, 1/2 < s.re → A s ≠ 0) (hb0 : ∀ s : ℂ, 1/2 < s.re → B s ≠ 0)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    Tendsto (fun n => (primeWindow (pair (subgroupGal K M) (subgroupGal k M)) ρ n).re)
      atTop (𝓝 ((analyticOrderNatAt A ρ : ℝ) - (analyticOrderNatAt B ρ : ℝ))) := by
  have h := signed_error _ ha.1 hb.1 (ha.ne_zero (by norm_num)) (hb.ne_zero (by norm_num))
    (fun s h => ha0 s (hρ ▸ h)) (fun s h => hb0 s (hρ ▸ h))
    (pair_identity (M := M) ha hb hρ)
  have hc := h.tendsto_atTop_zero.add
    (tendsto_const_nhds (x := (analyticOrderNatAt A ρ : ℂ) - (analyticOrderNatAt B ρ : ℂ)))
  simpa [Function.comp_def, band_eq_primeWindow] using (Complex.continuous_re.tendsto _).comp hc
end

/-- 从两域的完备化及临界线定位连接 gb2 的临界点接口。
这里只需嵌套子群的有限窗估计，不要求任何非嵌套测试。 -/
theorem quotient_of_windows [Algebra k K] {A B X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (ha : Regularizes k A) (hb : Regularizes K B)
    (hbase : ∀ z : ℂ, 0 < z.re → A z = 0 → z.re = 1/2)
    (htop : ∀ z : ℂ, 1/2 < z.re → B z ≠ 0) (hwin : NestedBound) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  obtain ⟨M, _, _, _, _, _, _⟩ := existsGaloisTower k K
  have hsub : subgroupGal K M ≤ subgroupGal k M := by
    intro g hg x
    rw [IsScalarTower.algebraMap_apply k K M]
    exact hg _
  have hfree (s : ℂ) (h : 1/2 < s.re) : A s ≠ 0 := by
    intro h0
    linarith [hbase s (by linarith) h0]
  apply (quotient_iff_critical hx hy ha hb hbase).mpr
  intro ρ hρ
  have ht := prime_order_limit (M := M) ha hb hfree htop hρ
  have hbnd := le_of_tendsto_of_frequently ht (hwin M _ _ hsub ρ hρ)
  by_contra hn
  have hn' : analyticOrderNatAt B ρ + 1 ≤ analyticOrderNatAt A ρ := by omega
  have hc : (analyticOrderNatAt B ρ : ℝ) + 1 ≤ (analyticOrderNatAt A ρ : ℝ) := by exact_mod_cast hn'
  linarith

end Goldbach.Quotient.Window
end
end FileQWLink

section FileQWSubgroups
/-!
# 嵌套子群的一条测试向量

上游 Alpöge、匿名合作者与 Claude，P.M41277.w959766 和 P.M71019.w184098。
原作 Copyright 2026 Levent Alpöge。可读版 Copyright 2026 Andrew V. Sutherland。
Apache-2.0。以下投影计算独立完成，说明实际只要两个子群平均的差。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open scoped Classical
open ArtinLSeries

section Group
variable {G : Type} [Group G] [Fintype G]

/-- 归一化子群指标函数。 -/
def uniform (H : Subgroup G) (s : G) : ℝ :=
  if s ∈ H then (Nat.card H : ℝ)⁻¹ else 0

/-- 自相关按原件约定在左边平移。 -/
def corr (u v : G → ℝ) (s : G) : ℝ := ∑ y, u (s*y) * v y

/-- 只需要的实值测试向量。 -/
def test (H J : Subgroup G) : G → ℝ := uniform H - uniform J

/-- 每个子群指标的总质量是一。 -/
theorem uniform_sum (H : Subgroup G) : ∑ g, uniform H g = 1 := by
  have hp : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [uniform, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype (fun g => g ∈ H), Nat.card_eq_fintype_card] at *
  exact mul_inv_cancel₀ hp

/-- 只要右端向量有质量，左侧的大子群指标即不变。 -/
theorem corr_big_small {H J : Subgroup G} (h : H ≤ J) (s : G) :
    corr (uniform J) (uniform H) s = uniform J s := by
  calc
    _ = ∑ y, uniform J s * uniform H y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ H
      · have he : s*y ∈ J ↔ s ∈ J := by
          constructor
          · intro hs
            simpa using J.mul_mem hs (J.inv_mem (h hy))
          · exact fun hs => J.mul_mem hs (h hy)
        simp [uniform, he]
      · simp [uniform, hy]
    _ = _ := by rw [← Finset.mul_sum, uniform_sum, mul_one]

/-- 交换两个函数相当于反转平移。 -/
theorem corr_flip (u v : G → ℝ) (s : G) : corr u v s = corr v u s⁻¹ := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun y => ?_
  simp [mul_comm]

/-- 两个交叉项各为大子群的归一化指标。 -/
theorem corr_small_big {H J : Subgroup G} (h : H ≤ J) (s : G) :
    corr (uniform H) (uniform J) s = uniform J s := by
  rw [corr_flip, corr_big_small h]
  simp [uniform]

/-- 嵌套是自相关复原测试向量的唯一群论条件。 -/
theorem corr_test {H J : Subgroup G} (h : H ≤ J) (s : G) :
    corr (test H J) (test H J) s = test H J s := by
  have he : corr (test H J) (test H J) s =
      (corr (uniform H) (uniform H) s - corr (uniform J) (uniform H) s) -
      (corr (uniform H) (uniform J) s - corr (uniform J) (uniform J) s) := by
    simp only [test, corr, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [he, corr_big_small (le_refl H), corr_big_small h, corr_small_big h,
    corr_big_small (le_refl J), sub_self, sub_zero]
  rfl

/-- 诱导平凡特征标等于归一化指标在共轭轨道上的未除群阶和。 -/
theorem induced_eq_uniform (H : Subgroup G) (g : G) :
    subtypeToMonoidHom H (fun _ => 1) g =
      ((∑ x : G, uniform H (x⁻¹*g*x) : ℝ) : ℂ) := by
  unfold subtypeToMonoidHom
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x⁻¹*g*x ∈ H <;> simp [uniform, hx]

/-- 类平均。求和不除以群阶，尺度与平凡诱导特征标一致。 -/
def central (d : G → ℝ) (t : G) : ℝ := ∑ x, d (x*t*x⁻¹)

/-- 求一个中心化权在子群上的平均。 -/
def subgroupMean (d : G → ℝ) (H : Subgroup G) : ℝ :=
  ∑ t, central d t * uniform H t

/-- 将原群的共轭轨道配对压到有限子群的单一平均。 -/
theorem central_pairing (d u : G → ℝ) :
    ∑ g, d g * (∑ x, u (x⁻¹*g*x)) = ∑ t, central d t * u t := by
  simp only [central, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t x => d (x*t*x⁻¹) * u t)]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ fun g => ?_
  simp [mul_assoc]

/-- 只测试一条相关向量就等于两子群平均的差。 -/
theorem correlation_is_difference (d : G → ℝ) {H J : Subgroup G} (h : H ≤ J) :
    (∑ g, d g * ∑ x, corr (test H J) (test H J) (x⁻¹*g*x)) =
      subgroupMean d H - subgroupMean d J := by
  simp only [corr_test h]
  rw [central_pairing]
  simp only [test, subgroupMean, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end Group

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 商题中两个子群的指数系数由上述一条测试向量给出。 -/
theorem pair_eq_corr {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J) (g : Gal(M/ℚ)) :
    pair H J g =
      ((∑ x, corr (test H J) (test H J) (x⁻¹*g*x) : ℝ) : ℂ) := by
  simp only [corr_test h]
  simp only [pair, induced_eq_uniform, test, Pi.sub_apply,
    Finset.sum_sub_distrib, Complex.ofReal_sub]

end Goldbach.Quotient.Window
end

/-!
# 素数及平方的单向平均差测试

原作 Alpöge、匿名合作者与 Claude。原卷 Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland。Apache-2.0。
由 C3 受信的有限线性性将两层窗拆成同一群函数的两个子群平均。
这里只保留每个高度的一族标量测试，不要求所有群函数的一致正性。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory.NatCastLogHasDerivAtTsumOfIsTheory
open Goldbach.Compositum.Continuation
open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 每个群元的孤立权。 -/
def point (g s : Gal(M/ℚ)) : ℂ := if g = s then 1 else 0

/-- 两层有限窗对输入类函数线性，分歧素理想也包含在内。 -/
theorem expand_two (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) :
    twoWindow χ ρ n = ∑ g, χ g * twoWindow (point g) ρ n := by
  have he (i : PrimeIndex) : idealAbsNorm_4 χ (ρ+1) i =
      ∑ g, χ g * idealAbsNorm_4 (point g) (ρ+1) i := by
    have hd : (fun s => ∑ g, χ g * point g s) = χ := by
      funext s
      simp [point]
    simpa only [hd] using sumIdentity_848 Finset.univ χ point (ρ+1) i
  unfold twoWindow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := indices n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.2 < 2
  · simp only [h, ite_true, he, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [h]

/-- 在给定高度与窗阶上，一次构造的实函数对所有子群通用。 -/
def bias (ρ : ℂ) (n : ℕ) (g : Gal(M/ℚ)) : ℝ := (twoWindow (point g) ρ n).re

/-- 两个平均之差精确等于有符号有限素数幂窗的实部。 -/
theorem two_eq_means {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J) (ρ : ℂ) (n : ℕ) :
    (twoWindow (pair H J) ρ n).re =
      subgroupMean (bias ρ n) H - subgroupMean (bias ρ n) J := by
  rw [expand_two, Complex.re_sum, ← correlation_is_difference _ h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [pair_eq_corr h]
  simp [bias, Complex.mul_re, mul_comm]

/-- 固定扩张、固定高度、同一正规闭包中的两个子群平均差趋向一个整数。 -/
theorem mean_limit {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k M] [Algebra K M] {A B : ℂ → ℂ}
    (ha : Regularizes k A) (hb : Regularizes K B)
    (ha0 : ∀ s : ℂ, 1/2 < s.re → A s ≠ 0) (hb0 : ∀ s : ℂ, 1/2 < s.re → B s ≠ 0)
    {ρ : ℂ} (hρ : ρ.re = 1/2) (h : subgroupGal K M ≤ subgroupGal k M) :
    Tendsto (fun n => subgroupMean (bias ρ n) (subgroupGal K M) -
      subgroupMean (bias ρ n) (subgroupGal k M))
      atTop (𝓝 ((analyticOrderNatAt A ρ : ℝ) - (analyticOrderNatAt B ρ : ℝ))) := by
  have hh := (high_error (pair (subgroupGal K M) (subgroupGal k M)) hρ).tendsto_atTop_zero
  have ht := (prime_order_limit (M := M) ha hb ha0 hb0 hρ).sub
    ((Complex.continuous_re.tendsto _).comp hh)
  simpa [Function.comp_def, two_eq_means h] using ht

/-- 实际剩余估计。允许各自不同的无界子序列，以及任意严格小于一的界。
不需要同一高度上所有子群对同时通过。 -/
def MeanBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H J : Subgroup Gal(L/ℚ)), H ≤ J → ∀ ρ : ℂ, ρ.re = 1/2 →
    ∃ b : ℝ, b < 1 ∧ ∃ᶠ n in atTop,
      subgroupMean (bias ρ n) H - subgroupMean (bias ρ n) J ≤ b

/-- 如果能控制两层窗中的两子群平均，就能消去底域的全部临界线零点。 -/
theorem quotient_of_means {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] {A B X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (ha : Regularizes k A) (hb : Regularizes K B)
    (hbase : ∀ z : ℂ, 0 < z.re → A z = 0 → z.re = 1/2)
    (htop : ∀ z : ℂ, 1/2 < z.re → B z ≠ 0) (hm : MeanBound) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  obtain ⟨M, _, _, _, _, _, _⟩ := existsGaloisTower k K
  have hsub : subgroupGal K M ≤ subgroupGal k M := by
    intro g hg x
    rw [IsScalarTower.algebraMap_apply k K M]
    exact hg _
  have hfree (s : ℂ) (h : 1/2 < s.re) : A s ≠ 0 := by
    intro h0
    linarith [hbase s (by linarith) h0]
  apply (quotient_iff_critical hx hy ha hb hbase).mpr
  intro ρ hρ
  obtain ⟨b, hb1, hfreq⟩ := hm M _ _ hsub ρ hρ
  have hlim := mean_limit ha hb hfree htop hρ hsub
  have hlt := lt_of_le_of_lt (le_of_tendsto_of_frequently hlim hfreq) hb1
  by_contra hn
  have hn' : analyticOrderNatAt B ρ + 1 ≤ analyticOrderNatAt A ρ := by omega
  have hc : (analyticOrderNatAt B ρ : ℝ) + 1 ≤ (analyticOrderNatAt A ρ : ℝ) := by exact_mod_cast hn'
  linarith

end Goldbach.Quotient.Window
end

/-!
# 平方置换特征标的初等分解

本文件给出独立的有限群论证明。平方落入给定子群的元素构成若干循环子群的并。
对并集做有限容斥，只会用到子群的交。因而平方后的置换特征标属于平凡诱导张成的空间，
不需要一般 Brauer 诱导。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

/-- 由子群置换特征标张成的空间。 -/
def permutationSpace (G : Type) [Group G] [Fintype G] : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (permChar (G := G)))

/-- 固定命题的判定实例，令容斥在同一指示函数中运算。 -/
def oneIf (p : Prop) : ℂ := if p then 1 else 0

/-- 先对一个包含条件做共轭求和，不除子群阶。 -/
def orbitCount (P : G → Prop) (s : G) : ℂ :=
  ∑ x : G, oneIf (P (x⁻¹*s*x))

/-- 单一子群的共轭计数只相差一个非零整数因子。 -/
theorem orbit_subgroup (H : Subgroup G) :
    orbitCount (fun g => g ∈ H) ∈ permutationSpace G := by
  have hp : permChar H ∈ permutationSpace G := Submodule.subset_span ⟨H, rfl⟩
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he : orbitCount (fun g => g ∈ H) = (Nat.card H : ℂ) • permChar H := by
    funext s
    simp only [orbitCount, oneIf, Pi.smul_apply, smul_eq_mul, permChar, ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul]
  rw [he]
  exact (permutationSpace G).smul_mem _ hp

/-- 每次递归保留一个附加交集 B，容斥时无需展开全部子集。 -/
theorem orbit_union (S : Finset G) (B : Subgroup G) :
    orbitCount (fun g => g ∈ B ∧ ∃ y ∈ S, g ∈ Subgroup.zpowers y) ∈ permutationSpace G := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    have he : orbitCount (fun g => g ∈ B ∧ ∃ y ∈ (∅ : Finset G), g ∈ Subgroup.zpowers y) = 0 := by
      funext s
      simp [orbitCount, oneIf]
    rw [he]
    exact (permutationSpace G).zero_mem
  | @insert a S _ ih =>
    let C := B ⊓ Subgroup.zpowers a
    have hstep (g : G) :
        oneIf (g ∈ B ∧ ∃ y ∈ insert a S, g ∈ Subgroup.zpowers y) =
        oneIf (g ∈ C) +
          oneIf (g ∈ B ∧ ∃ y ∈ S, g ∈ Subgroup.zpowers y) -
          oneIf (g ∈ C ∧ ∃ y ∈ S, g ∈ Subgroup.zpowers y) := by
      by_cases hb : g ∈ B <;> by_cases ha : g ∈ Subgroup.zpowers a <;>
        by_cases hs : ∃ y ∈ S, g ∈ Subgroup.zpowers y <;>
          simp [oneIf, C, Subgroup.mem_inf, hb, ha, hs]
    have he : orbitCount (fun g => g ∈ B ∧ ∃ y ∈ insert a S, g ∈ Subgroup.zpowers y) =
        orbitCount (fun g => g ∈ C) +
          orbitCount (fun g => g ∈ B ∧ ∃ y ∈ S, g ∈ Subgroup.zpowers y) -
          orbitCount (fun g => g ∈ C ∧ ∃ y ∈ S, g ∈ Subgroup.zpowers y) := by
      funext s
      simp only [orbitCount, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => hstep _
    rw [he]
    exact (permutationSpace G).sub_mem
      ((permutationSpace G).add_mem (orbit_subgroup C) (ih B)) (ih C)

/-- 若生成元的平方属于 H，任意整数次幂的平方仍属于 H。 -/
theorem square_closed (H : Subgroup G) {g y : G} (hy : y^2 ∈ H)
    (hg : g ∈ Subgroup.zpowers y) : g^2 ∈ H := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have h : (y^m)^2 = (y^2)^m := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast]
  rw [h]
  exact H.zpow_mem hy m

/-- 共轭计数下的平方条件，由所有平方落入 H 的生成元给出。 -/
theorem orbit_square (H : Subgroup G) :
    orbitCount (fun g => g^2 ∈ H) ∈ permutationSpace G := by
  let S := Finset.univ.filter (fun y : G => y^2 ∈ H)
  have he : (fun g => g^2 ∈ H) =
      (fun g => g ∈ (⊤ : Subgroup G) ∧ ∃ y ∈ S, g ∈ Subgroup.zpowers y) := by
    funext g
    apply propext
    constructor
    · intro h
      exact ⟨Subgroup.mem_top _, g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        Subgroup.mem_zpowers g⟩
    · rintro ⟨_, y, hy, hg⟩
      exact square_closed H (Finset.mem_filter.mp hy).2 hg
  rw [he]
  exact orbit_union S ⊤

/-- 平方层只需置换特征标的线性包，不需要控制所有不可约特征标。 -/
theorem square_in_permutationSpace (H : Subgroup G) :
    (fun g => permChar H (g^2)) ∈ permutationSpace G := by
  have he : (fun g => permChar H (g^2)) =
      (Nat.card H : ℂ)⁻¹ • orbitCount (fun g => g^2 ∈ H) := by
    funext g
    simp only [permChar, Pi.smul_apply, smul_eq_mul, orbitCount]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (x⁻¹*g*x)^2 = x⁻¹*g^2*x by simp [pow_two, mul_assoc]]
    simp [oneIf]
  rw [he]
  exact (permutationSpace G).smul_mem _ (orbit_square H)

end Goldbach.Quotient.Window
end

/-!
# 有限个例外素位之外的局部幂次

原件 Alpöge、匿名合作者与 Claude。Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland。Apache-2.0。
复用 C3 的 Frobenius 幂同余。独立用有限群作用的忠实性选取
有限多个见证元，给出可剔除的有限坏素位集，不需要判别式上界。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open NumberField IsDedekindDomain ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory
open ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory.IsMaximalOfIsIntegralOfIsMaximalTheory

variable (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]

/-- 所有上方素理想的剩余域作用都能区分任意两个不同群元。 -/
def separates (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∀ Q : Ideal (𝓞 M), Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = v.asIdeal →
    ∀ g h : Gal(M/ℚ), (∀ x : 𝓞 M, g • x - h • x ∈ Q) → g = h

/-- 一个非零差值只落在有限多个理想中，故它下方也只有有限多个有理素位。 -/
theorem finite_below {a : 𝓞 M} (ha : a ≠ 0) :
    {v : HeightOneSpectrum (𝓞 ℚ) | ∃ Q : Ideal (𝓞 M),
      Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = v.asIdeal ∧ a ∈ Q}.Finite := by
  let I := Ideal.span ({a} : Set (𝓞 M))
  have hI : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using ha
  have hn : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))
  have hf := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 M) (Ideal.absNorm I)).image
    (Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 M)))
  refine (hf.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  rintro v ⟨Q,hQ,hx⟩
  have hle : I ≤ Q := (Q.span_singleton_le_iff_mem).mpr hx
  exact ⟨Q, Nat.le_of_dvd hn (Ideal.absNorm_dvd_absNorm_of_le hle), hQ⟩

/-- 不同自同构在整数环上的作用不同。每对只选一个元，取有限并。 -/
theorem finite_not_separates :
    {v : HeightOneSpectrum (𝓞 ℚ) | ¬ separates M v}.Finite := by
  classical
  let P := {p : Gal(M/ℚ) × Gal(M/ℚ) // p.1 ≠ p.2}
  haveI : FaithfulSMul Gal(M/ℚ) (𝓞 M) := IsGaloisGroup.faithful (𝓞 ℚ)
  have hdiff (p : P) : ∃ x : 𝓞 M, p.val.1 • x - p.val.2 • x ≠ 0 := by
    by_contra! h
    exact p.property (eq_of_smul_eq_smul (fun x : 𝓞 M => sub_eq_zero.mp (h x)))
  choose x hx using hdiff
  refine (Set.finite_iUnion (fun p : P => finite_below M (hx p))).subset ?_
  intro v hv
  change ¬ separates M v at hv
  unfold separates at hv
  push Not at hv
  obtain ⟨Q, hQ, g, h, he, hne⟩ := hv
  let p : P := ⟨(g,h), hne⟩
  exact Set.mem_iUnion.mpr ⟨p, Q, hQ, he (x p)⟩

variable {M}

/-- 同一个算术 Frobenius 同时提供每一个正整数幂上的局部代表。 -/
theorem lifts {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal (𝓞 M)}
    (hp : Q.IsPrime) (hc : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = v.asIdeal) :
    ∃ σ : Gal(M/ℚ), ∀ j : ℕ, (Q, σ^j) ∈ idealGal (L := M) v j := by
  have hu : Q.under (𝓞 ℚ) = v.asIdeal := hc
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [hu]; exact v.isMaximal)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 ℚ) Gal(M/ℚ) Q
  refine ⟨σ, fun j => ⟨hp, hc, fun y => ?_⟩⟩
  have he := cardMemQ_2 hσ j y
  rwa [hu] at he

/-- 分离条件给出同一上方理想、同一指数处的唯一性。 -/
theorem lift_unique {v : HeightOneSpectrum (𝓞 ℚ)} {j : ℕ} (hv : separates M v)
    {Q : Ideal (𝓞 M)} {g h : Gal(M/ℚ)} (hg : (Q,g) ∈ idealGal (L := M) v j)
    (hh : (Q,h) ∈ idealGal (L := M) v j) : g = h := by
  apply hv Q hg.2.1 g h
  intro x
  simpa using Q.sub_mem (hg.2.2 x) (hh.2.2 x)

/-- 将一次幂的代表送到 j 次幂。这一操作给出两个有限平均之间的严格等式。 -/
theorem local_power (χ : Gal(M/ℚ) → ℂ) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : separates M v) (j : ℕ) :
    idealGalNcard χ v j = idealGalNcard (fun g => χ (g^j)) v 1 := by
  classical
  have hf (m : ℕ) := InfinitePlaceIsDedekindDomainTheory.asIdealIsMaximal (L := M) v m
  let S (m : ℕ) := (hf m).toFinset
  have mem (m : ℕ) (p : Ideal (𝓞 M) × Gal(M/ℚ)) :
      p ∈ S m ↔ p ∈ idealGal (L := M) v m := Set.Finite.mem_toFinset _
  let f := fun (p : Ideal (𝓞 M) × Gal(M/ℚ)) (_ : p ∈ S 1) => (p.1, p.2 ^ j)
  have into : ∀ p hp, f p hp ∈ S j := by
    rintro ⟨Q,g⟩ hg
    have h := (mem 1 _).mp hg
    obtain ⟨σ, hσ⟩ := lifts h.1 h.2.1
    have he : g = σ := by simpa using lift_unique hv h (hσ 1)
    apply (mem j _).mpr
    change (Q, g^j) ∈ _
    rw [he]
    exact hσ j
  have inj : ∀ a ha b hb, f a ha = f b hb → a = b := by
    rintro ⟨Q,g⟩ hg ⟨R,t⟩ ht he
    have hqr : Q = R := congrArg Prod.fst he
    subst R
    exact Prod.ext rfl (lift_unique hv ((mem 1 _).mp hg) ((mem 1 _).mp ht))
  have onto : ∀ b ∈ S j, ∃ a ha, f a ha = b := by
    rintro ⟨Q,g⟩ hg
    have h := (mem j _).mp hg
    obtain ⟨σ, hσ⟩ := lifts h.1 h.2.1
    have h1 : (Q,σ) ∈ S 1 := (mem 1 _).mpr (by simpa using hσ 1)
    exact ⟨(Q,σ), h1, Prod.ext rfl (lift_unique hv (hσ j) h)⟩
  have hcard : (S 1).card = (S j).card := Finset.card_bij f into inj onto
  have hsum : (∑ p ∈ S 1, χ (p.2^j)) = ∑ p ∈ S j, χ p.2 :=
    Finset.sum_bij f into inj onto (fun _ _ => rfl)
  unfold idealGalNcard
  rw [finsum_mem_eq_finite_toFinset_sum _ (hf j), finsum_mem_eq_finite_toFinset_sum _ (hf 1),
    Set.ncard_eq_toFinset_card _ (hf j), Set.ncard_eq_toFinset_card _ (hf 1)]
  change (∑ p ∈ S j, χ p.2) / ((S j).card : ℂ) =
    (∑ p ∈ S 1, χ (p.2^j)) / ((S 1).card : ℂ)
  rw [hcard, hsum]

end Goldbach.Quotient.Window
end


/-!
# 以 2s 为自变量的窗口

原始工作 Alpöge、匿名合作者与 Claude。Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
复用 C3 对数项和其绝对收敛界。以下独立提取 ζ(2s) 的边界极点。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open NumberField IsDedekindDomain ArtinLSeries Filter Topology
open Goldbach.Compositum.Continuation
open ArtinLSeries.GalIsDedekindDomainTheory ArtinLSeries.RestrictMapQTheory

variable {M : Type} [Field M] [NumberField M]

/-- 以两倍实部移动时，长度也加倍。 -/
theorem double_shift (χ : Gal(M/ℚ) → ℂ) (ρ w : ℂ) (i : PrimeIndex) :
    idealAbsNorm_4 χ (2 * ray ρ w) i =
      idealAbsNorm_4 χ (2*(ρ+1)) i * Complex.exp (w * ((2 * length i : ℝ) : ℂ)) := by
  have h := prime_shift χ (2*(ρ+1)-1) (2*w) i
  rw [sub_add_cancel, show ray (2*(ρ+1)-1) (2*w) = 2 * ray ρ w by unfold ray; ring] at h
  rw [h, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm]

/-- 倍尺度上算术输入只需实部 5/2 的绝对收敛。 -/
def doubleData (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) : Data PrimeIndex where
  a := idealAbsNorm_4 χ (2*(ρ+1))
  t := fun i => 2 * length i
  pos := fun i => mul_nonneg (by norm_num) (length_nonneg i)
  mass := by
    have hr : 1 < (2 * ray ρ (1/4)).re := by norm_num [ray, hρ]
    refine (summableInProof χ hr).norm.congr ?_
    intro i
    have hw : ((1/4 : ℂ) * ((2 * length i : ℝ) : ℂ)).re = (2 * length i) / 4 := by
      simp
      <;> ring
    rw [double_shift, norm_mul, Complex.norm_exp, hw]

/-- 在扩张的固定域上，写出仅含一个诱导平凡特征标的有理数对数。 -/
def permuted (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] :
    Gal(M/ℚ) → ℂ := subtypeToMonoidHom (subgroupGal F M) (fun _ => 1)

/-- 非平凡的极点只出现在 ρ=1/2。 -/
def poleMass (ρ : ℂ) : ℂ := if 2*ρ = 1 then 1 else 0

/-- 线性极点因子的零点均为一阶，直接用局部单位分解。 -/
theorem linear_order (ρ : ℂ) :
    (analyticOrderNatAt (fun s : ℂ => 2*s-1) ρ : ℂ) = poleMass ρ := by
  let f := fun s : ℂ => 2*s-1
  have hd : Differentiable ℂ f := by unfold f; fun_prop
  by_cases h : 2*ρ = 1
  · have ho : analyticOrderNatAt f ρ = 1 := by
      apply ((hd.analyticAt ρ).analyticOrderNatAt_eq_iff
        (finite_order hd (by norm_num [f]) ρ)).mpr
      refine ⟨fun _ => 2, analyticAt_const, by norm_num, Eventually.of_forall fun s => ?_⟩
      simp only [f, pow_one, smul_eq_mul]
      linear_combination h
    change (analyticOrderNatAt f ρ : ℂ) = _
    simp [ho, poleMass, h]
  · have ho : analyticOrderNatAt f ρ = 0 := by
      by_contra hn
      have hz := apply_eq_zero_of_analyticOrderNatAt_ne_zero hn
      exact h (sub_eq_zero.mp hz)
    change (analyticOrderNatAt f ρ : ℂ) = _
    simp [ho, poleMass, h]

/-- 倍尺度的全窗口收敛到极点指示量。正则化 ζ 只须在 2ρ 处非零。 -/
theorem double_limit (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    {F : Type} [Field F] [NumberField F] [Algebra F M] {A : ℂ → ℂ}
    (ha : Regularizes F A) {ρ : ℂ} (hρ : ρ.re = 1/2) (hn : A (2*ρ) ≠ 0) :
    Tendsto (doubleData (permuted F M) hρ).band atTop (𝓝 (poleMass ρ)) := by
  let B := fun s : ℂ => A (2*s)
  let P := fun s : ℂ => 2*s-1
  have : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  have hp : Differentiable ℂ P := by unfold P; fun_prop
  have hb : Differentiable ℂ B := ha.1.comp (by fun_prop : Differentiable ℂ (fun s : ℂ => 2*s))
  have hr (s : ℂ) (h : ρ.re < s.re) : 1 < (2*s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hpf (s : ℂ) (h : ρ.re < s.re) : P s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h' := hr s h
    rw [he, Complex.one_re] at h'
    exact lt_irrefl _ h'
  have hbf (s : ℂ) (h : ρ.re < s.re) : B s ≠ 0 := ha.ne_zero (hr s h)
  have h2 : ρ.re < (2 : ℂ).re := by norm_num [hρ]
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), Complex.exp
      ((doubleData (permuted F M) hρ).series 0 w) * P (ray ρ w) = B (ray ρ w) := by
    have hc : Continuous (ray ρ) := continuous_const.sub continuous_id
    have he' : ∀ᶠ w in 𝓝 (0 : ℂ), ρ.re < (ray ρ w).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp hc)).mem_nhds
        (show ρ.re < (ray ρ 0).re by simp [ray])
    filter_upwards [he'] with w hw
    have hs : (doubleData (permuted F M) hρ).series 0 w =
        artinLSeries_6 (permuted F M) (2 * ray ρ w) := by
      unfold Data.series artinLSeries_6
      refine tsum_congr fun i => ?_
      rw [double_shift]
      simp [Data.term, doubleData]
    unfold B P
    rw [hs, ha.2 _ (hr _ hw), dedekindZetaEqExp_2 (K := F) (M := M) (hr _ hw), mul_comm]
    rfl
  have hbo : analyticOrderNatAt B ρ = 0 := by
    by_contra h
    have hz := apply_eq_zero_of_analyticOrderNatAt_ne_zero h
    exact hn hz
  have hpo : (analyticOrderNatAt P ρ : ℂ) = poleMass ρ := linear_order ρ
  have he' := (signed_error _ hp hb (hpf _ h2) (hbf _ h2) hpf hbf he).tendsto_atTop_zero
  rw [hbo, hpo, Nat.cast_zero, sub_zero] at he'
  simpa using he'.add (tendsto_const_nhds (x := poleMass ρ))

end Goldbach.Quotient.Window

end

/-!
# 双尺度上只保留素数一次幂

复用受信 C3 的理想范数界。原作 Alpöge、匿名合作者与 Claude。
Copyright 2026 Levent Alpöge。可读版 Copyright 2026 Andrew V. Sutherland。
Apache-2.0。独立控制双尺度上第二次及以上的幂。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries IsDedekindDomain
open ArtinLSeries.GalIsDedekindDomainTheory
open Goldbach.Compositum.Continuation
open scoped Classical

/-- 倍尺度下第二幂已经足够支付 5/4 的理想质量。 -/
theorem double_weight {x : ℝ} (hx : 2 ≤ x) {j : ℕ} (hj : 1 ≤ j) :
    Real.exp (-(5/6) * ((j : ℝ)+1) * Real.log x) ≤
      x ^ (-(5/4) : ℝ) * Real.exp (-(5/12) * Real.log 2) ^ j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have h0 := Real.log_nonneg (show 1 ≤ x by linarith)
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') h0,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hlog)]

variable {M : Type} [Field M] [NumberField M]

/-- 只对高次幂计入高于一的指数权。 -/
def doubleWeight (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (i : PrimeIndex) : ℝ :=
  if i.2 = 0 then 0 else
    ‖idealAbsNorm_4 χ (2*(ρ+1)) i‖ * Real.exp (13/12 * (2 * length i))

/-- 剩余指数为 5/6。 -/
theorem double_mass (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    Summable (doubleWeight χ ρ) := by
  let r := Real.exp (-(5/12) * Real.log 2)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hv : Summable (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(5/4) : ℝ)) :=
    (ZeroFreeHalfPlane.summableGtIdeal ℚ (s := 5/4) (by norm_num)).comp_injective
      (i := fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 ℚ) // I ≠ ⊥}))
      (fun _ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hsum := hv.mul_of_nonneg (summable_geometric_of_lt_one hr hr1)
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun j => pow_nonneg hr j)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hsum.mul_left (∑ g, ‖χ g‖))
  · unfold doubleWeight
    split <;> positivity
  · unfold doubleWeight
    split
    next =>
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr _))
    next hj =>
      have hx : (2 : ℝ) ≤ Ideal.absNorm i.1.asIdeal := by
        exact_mod_cast EulerProduct.idealBound_36 i.1
      refine (mul_le_mul_of_nonneg_right (norm_local χ (2*(ρ+1)) i) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add, show -(length i * (2*(ρ+1)).re) + 13/12 * (2 * length i) =
        -(5/6) * ((i.2 : ℝ)+1) * Real.log (Ideal.absNorm i.1.asIdeal) by
          simp only [Complex.add_re, Complex.one_re, hρ, length, Complex.mul_re,
            Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; ring]
      exact mul_le_mul_of_nonneg_left (double_weight hx (by omega : 1 ≤ i.2)) (by positivity)

/-- 双倍长度窗口对应的有限指标集。 -/
def twiceIndices (n : ℕ) : Finset PrimeIndex :=
  ((finite_length (64 * ((n+1 : ℕ) : ℝ))).subset
    (show {i : PrimeIndex | inside (n+1) (2*length i)} ⊆ _ from by
      intro i hi
      exact le_trans (by linarith [length_nonneg i] : length i ≤ 2 * length i) hi.2)).toFinset

/-- 判定双倍窗口的端点。 -/
theorem mem_twice (i : PrimeIndex) (n : ℕ) :
    i ∈ twiceIndices n ↔ inside (n+1) (2*length i) := by
  simp only [twiceIndices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- 双倍窗口里的一次幂指标。 -/
def twiceFirstSet (n : ℕ) : Finset PrimeIndex := (twiceIndices n).filter (fun i => i.2 = 0)

/-- 一次幂对应的倍尺度窗口，仍按 n 的阶乘归一化。 -/
def twiceFirst (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ twiceFirstSet n, idealAbsNorm_4 χ (2*(ρ+1)) i *
    ((2 * length i : ℝ) : ℂ)^(n+1) / (n.factorial : ℂ)

/-- 双倍窗口中二次及以上项对总矩的贡献绝对可和。 -/
theorem double_error (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    Summable (fun n => (doubleData χ hρ).band n - twiceFirst χ ρ n) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)+1)*(12/13 : ℝ)^(n+1)) := by
    have h' := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (12/13 : ℝ)) (by norm_num)
    simpa using (summable_nat_add_iff 1).mpr h'
  have hp (i : PrimeIndex) : 0 ≤ doubleWeight χ ρ i := by
    unfold doubleWeight
    split <;> positivity
  refine Summable.of_norm_bounded (h.mul_right (∑' i, doubleWeight χ ρ i)) ?_
  intro n
  rw [Data.band_eq_sum _ n (twiceIndices n) (fun i hi => (mem_twice i n).mpr hi)]
  unfold twiceFirst twiceFirstSet
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((double_mass χ hρ).sum_le_tsum (twiceIndices n) (fun i _ => hp i)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw := (mem_twice _ _).mp hi
  by_cases hj : i.2 = 0
  · simp [Data.tail, Data.termMoment, doubleData, hj, hw, doubleWeight]
  · have ht := length_nonneg i
    have ht2 : 0 ≤ 2 * length i := by positivity
    simp only [Data.tail, Data.termMoment, doubleData, hw, ite_true, hj, ite_false, sub_zero,
      doubleWeight]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht2, Complex.norm_natCast, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (high_scale ht2 n) (norm_nonneg _)).trans_eq (by ring)

/-- 对置换特征标给出双倍一次幂的极限。 -/
theorem twice_permuted_limit (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    {F : Type} [Field F] [NumberField F] [Algebra F M] {A : ℂ → ℂ}
    (ha : Regularizes F A) {ρ : ℂ} (hρ : ρ.re = 1/2) (hn : A (2*ρ) ≠ 0) :
    Tendsto (twiceFirst (permuted F M) ρ) atTop (𝓝 (poleMass ρ)) := by
  simpa using (double_limit M ha hρ hn).sub
    (double_error (permuted F M) hρ).tendsto_atTop_zero

end Goldbach.Quotient.Window
end

/-!
# 平方窗极限的群平均常数

原作 Alpöge、匿名合作者与 Claude，Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
用受信 C3 的有限线性性和 gb2 的置换特征标求和结果。
对每一个中间域只需去极点的整延拓以及在指定的 2ρ 处不为零。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries IntermediateField
open ArtinLSeries.GalIsDedekindDomainTheory.NatCastLogHasDerivAtTsumOfIsTheory
open Goldbach.Compositum.Continuation
open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 群上的均匀平均。 -/
def mean {G : Type} [Group G] [Fintype G] (χ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, χ g

/-- 给定高度只用中间域的 ζ 在 2ρ 处不消失。 -/
def BoundaryData (M : Type) [Field M] [NumberField M] (ρ : ℂ) : Prop :=
  ∀ E : IntermediateField ℚ M, ∃ A, Regularizes E A ∧ A (2*ρ) ≠ 0

/-- ERH 的公开量词直接给出上面的边界数据。 -/
theorem boundary_of_location
    (h : ∀ (F : Type) [Field F] [NumberField F], ∃ Z : ℂ → ℂ,
      Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s-1) * dedekindZeta F s) ∧
      ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1/2)
    {ρ : ℂ} (hρ : ρ.re = 1/2) : BoundaryData M ρ := by
  intro E
  obtain ⟨A, hd, he, hloc⟩ := h E
  refine ⟨A, ⟨hd, he⟩, ?_⟩
  have h1 : (2*ρ).re = 1 := by norm_num [hρ]
  intro hz
  linarith [hloc (2*ρ) (by linarith) hz]

/-- 从 C3 的点态固定条件回到 Galois 对应。 -/
theorem subgroup_fixed (H : Subgroup Gal(M/ℚ)) : subgroupGal (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    exact h ⟨x,hx⟩
  · intro h x
    exact h x.val x.property

/-- 固定域在 C3 中采用的子群恰为原给定子群。 -/
theorem permuted_fixed (H : Subgroup Gal(M/ℚ)) :
    permuted (fixedField H) M = permChar H := by
  have he := subgroup_fixed H
  unfold permuted
  rw [he]
  funext g
  simp [subtypeToMonoidHom, permChar]

/-- 使用固定群元的基展开双倍窗口。 -/
theorem twice_expand (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) :
    twiceFirst χ ρ n = ∑ g, χ g * twiceFirst (point g) ρ n := by
  have he (i : PrimeIndex) : idealAbsNorm_4 χ (2*(ρ+1)) i =
      ∑ g, χ g * idealAbsNorm_4 (point g) (2*(ρ+1)) i := by
    have hd : (fun s => ∑ g, χ g * point g s) = χ := by
      funext s
      simp [point]
    simpa only [hd] using sumIdentity_848 Finset.univ χ point (2*(ρ+1)) i
  unfold twiceFirst
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := twiceFirstSet n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- 对任意置换特征标的有限线性组合，双倍一次幂窗收敛到中心极点的群平均。 -/
theorem calibrated {ρ : ℂ} (hρ : ρ.re = 1/2) (hd : BoundaryData M ρ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : χ ∈ permutationSpace Gal(M/ℚ)) :
    Tendsto (twiceFirst χ ρ) atTop (𝓝 (poleMass ρ * mean χ)) := by
  unfold permutationSpace at hχ
  induction hχ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨H,rfl⟩ := hf
    obtain ⟨A,ha,hn⟩ := hd (fixedField H)
    have hm : mean (permChar H) = 1 := by
      rw [mean, sum_permChar]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [hm, mul_one, ← permuted_fixed H]
    exact twice_permuted_limit M ha hρ hn
  | zero =>
    have hz : twiceFirst (M := M) 0 ρ = fun _ => 0 := by
      funext n
      rw [twice_expand]
      simp
    rw [hz]
    simpa [mean] using (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))
  | add f g _ _ hf hg =>
    have he : twiceFirst (f+g) ρ = fun n => twiceFirst f ρ n + twiceFirst g ρ n := by
      funext n
      rw [twice_expand, twice_expand f, twice_expand g]
      simp [add_mul, Finset.sum_add_distrib]
    rw [he, show mean (f+g) = mean f + mean g by
      simp [mean, Finset.sum_add_distrib, mul_add], mul_add]
    exact hf.add hg
  | smul c f _ hf =>
    have he : twiceFirst (c • f) ρ = fun n => c * twiceFirst f ρ n := by
      funext n
      rw [twice_expand, twice_expand f]
      simp [Finset.mul_sum, mul_assoc]
    rw [he, show poleMass ρ * mean (c • f) = c * (poleMass ρ * mean f) by
      simp only [mean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring]
    exact hf.const_mul c

/-- 对两项诱导差的平方拉回应用上面的容斥分解。 -/
theorem square_calibrated {ρ : ℂ} (hρ : ρ.re = 1/2) (hd : BoundaryData M ρ)
    (H J : Subgroup Gal(M/ℚ)) :
    Tendsto (twiceFirst (fun g => pair H J (g^2)) ρ) atTop
      (𝓝 (poleMass ρ * mean (fun g => pair H J (g^2)))) := by
  apply calibrated hρ hd
  have he : (fun g => pair H J (g^2)) =
      (fun g => permChar H (g^2)) - (fun g => permChar J (g^2)) := by
    funext g
    simp [pair, permChar, subtypeToMonoidHom]
  rw [he]
  exact (permutationSpace _).sub_mem (square_in_permutationSpace H)
    (square_in_permutationSpace J)

end Goldbach.Quotient.Window
end

/-!
# 把窗口降到未分歧素数的一次幂

在越过有限坏素位后，用倍尺度窗口计算平方项。中心点保留群平均的一半，
非中心点平方项消失。计算包含所有归一化常数和窗口端点。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField IsDedekindDomain ArtinLSeries
open Goldbach.Compositum.Continuation
open scoped Classical
variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 固定幂的窗口。r 为零基指标，实际幂为 r+1。 -/
def layer (r : ℕ) (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ (indices n).filter (fun i => i.2 = r),
    idealAbsNorm_4 χ (ρ+1) i * (length i : ℂ)^(n+1) / (n.factorial : ℂ)

/-- 仅有一次层与二次层。 -/
theorem split_two (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) :
    twoWindow χ ρ n = layer 0 χ ρ n + layer 1 χ ρ n := by
  unfold layer twoWindow
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.lt_or_ge i.2 2 with h | h
  · rcases (show i.2 = 0 ∨ i.2 = 1 by omega) with h' | h' <;> simp [h']
  · simp [not_lt.mpr h, show i.2 ≠ 0 by omega, show i.2 ≠ 1 by omega]

/-- 窗口左端点发散，任一固定幂层最终避开所有例外素位。 -/
theorem eventually_separates (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v, (v,r) ∈ indices n → separates M v := by
  obtain ⟨C, hC⟩ := ((finite_not_separates M).image (fun v => length (v,r))).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt (8*C)
  filter_upwards [eventually_ge_atTop N] with n hn v hv
  by_contra hb
  have hu : length (v,r) ≤ C := hC ⟨v, hb, rfl⟩
  have hl := ((mem_indices _ _).mp hv).1
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hl
  linarith

/-- 同一个素位，原尺度的平方长度等于倍尺度的一次长度。 -/
theorem length_square (v : HeightOneSpectrum (𝓞 ℚ)) :
    length (v,1) = 2 * length (v,0) := by
  norm_num [length]
  <;> ring

/-- 注意欧拉对数中的除数二。二次层的局部系数只有倍尺度一次层的一半。 -/
theorem local_square (χ : Gal(M/ℚ) → ℂ) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : separates M v) (ρ : ℂ) :
    idealAbsNorm_4 χ (ρ+1) (v,1) =
      (1/2 : ℂ) * idealAbsNorm_4 (fun g => χ (g^2)) (2*(ρ+1)) (v,0) := by
  unfold idealAbsNorm_4
  simp only [Nat.cast_one, Nat.cast_zero, zero_add, one_mul, div_one,
    show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℕ) + 1 = 2 by rfl,
    local_power χ hv 2]
  ring

/-- 整个平方层的换元。上下截点都严格对应，故无边界项。 -/
theorem layer_one_eventually (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) :
    layer 1 χ ρ =ᶠ[atTop] fun n => (1/2 : ℂ) * twiceFirst (fun g => χ (g^2)) ρ n := by
  filter_upwards [eventually_separates M 1] with n hn
  unfold layer twiceFirst twiceFirstSet
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun i _ => (i.1, (0 : ℕ))) ?_ ?_ ?_ ?_
  · rintro ⟨v,j⟩ hi
    obtain ⟨h, rfl⟩ := (show (v,j) ∈ indices n ∧ j = 1 from Finset.mem_filter.mp hi)
    rw [Finset.mem_filter, mem_twice]
    have he := (mem_indices _ _).mp h
    rw [length_square] at he
    exact ⟨he, rfl⟩
  · rintro ⟨v,j⟩ hi ⟨u,k⟩ hu he
    have hj : j = 1 := (Finset.mem_filter.mp hi).2
    have hk : k = 1 := (Finset.mem_filter.mp hu).2
    have hvu : v = u := congrArg Prod.fst he
    exact Prod.ext hvu (hj.trans hk.symm)
  · rintro ⟨v,j⟩ hi
    have hj : j = 0 := (Finset.mem_filter.mp hi).2
    subst j
    refine ⟨(v,1), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    rw [mem_indices, length_square]
    exact (mem_twice _ _).mp (Finset.mem_filter.mp hi).1
  · rintro ⟨v,j⟩ hi
    have hj : j = 1 := (Finset.mem_filter.mp hi).2
    subst j
    have hv := hn v (Finset.mem_filter.mp hi).1
    rw [local_square χ hv, length_square]
    ring

/-- 中心的显式有限群常数。 -/
def squareBias (H J : Subgroup Gal(M/ℚ)) (ρ : ℂ) : ℝ :=
  ((1/2 : ℂ) * (poleMass ρ * mean (fun g => pair H J (g^2)))).re

/-- 非中心高度上，二次层的极限严格为零。 -/
theorem squareBias_zero (H J : Subgroup Gal(M/ℚ)) {ρ : ℂ} (hn : 2*ρ ≠ 1) :
    squareBias H J ρ = 0 := by simp [squareBias, poleMass, hn]

/-- 平方部分的极限给定精确常数。 -/
theorem square_limit {ρ : ℂ} (hρ : ρ.re = 1/2) (hd : BoundaryData M ρ)
    (H J : Subgroup Gal(M/ℚ)) :
    Tendsto (fun n => (layer 1 (pair H J) ρ n).re) atTop (𝓝 (squareBias H J ρ)) := by
  have ht := (square_calibrated hρ hd H J).const_mul (1/2 : ℂ)
  have hu := ht.congr' (layer_one_eventually (pair H J) ρ).symm
  exact (Complex.continuous_re.tendsto _).comp hu

/-- 一次层加可计算的中心常数，直接给出底域减上域零阶的极限。 -/
theorem first_limit {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k M] [Algebra K M] {A B : ℂ → ℂ}
    (ha : Regularizes k A) (hb : Regularizes K B)
    (ha0 : ∀ s : ℂ, 1/2 < s.re → A s ≠ 0) (hb0 : ∀ s : ℂ, 1/2 < s.re → B s ≠ 0)
    {ρ : ℂ} (hρ : ρ.re = 1/2) (hd : BoundaryData M ρ) :
    Tendsto (fun n => (layer 0 (pair (subgroupGal K M) (subgroupGal k M)) ρ n).re +
      squareBias (subgroupGal K M) (subgroupGal k M) ρ) atTop
      (𝓝 ((analyticOrderNatAt A ρ : ℝ) - (analyticOrderNatAt B ρ : ℝ))) := by
  let H := subgroupGal K M
  let J := subgroupGal k M
  have he := (high_error (pair H J) hρ).tendsto_atTop_zero
  have ht : Tendsto (fun n => (twoWindow (pair H J) ρ n).re) atTop
      (𝓝 ((analyticOrderNatAt A ρ : ℝ) - (analyticOrderNatAt B ρ : ℝ))) := by
    simpa [Function.comp_def,H,J] using (prime_order_limit (M := M) ha hb ha0 hb0 hρ).sub
      ((Complex.continuous_re.tendsto _).comp he)
  have hu := (ht.sub (square_limit hρ hd H J)).add (tendsto_const_nhds (x := squareBias H J ρ))
  simpa [split_two, H, J] using hu

end Goldbach.Quotient.Window
end
end FileQWSubgroups

section FileQWFinal
/-!
# 一次素数层上的嵌套子群平均差

本文件接续原件 M29129.w991658 第 133–147 行的有符号重数接口。
原作 Alpöge、匿名合作者与 Claude，Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
以下用独立的系数提取法，只保留相邻子群的一次幂窗口。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries IntermediateField
open ArtinLSeries.GalIsDedekindDomainTheory.NatCastLogHasDerivAtTsumOfIsTheory
open Goldbach.Compositum.Continuation
open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

/-- 一次幂素数窗按群元的线性分解。 -/
theorem expand_first (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (n : ℕ) :
    layer 0 χ ρ n = ∑ g, χ g * layer 0 (point g) ρ n := by
  have he (i : PrimeIndex) : idealAbsNorm_4 χ (ρ+1) i =
      ∑ g, χ g * idealAbsNorm_4 (point g) (ρ+1) i := by
    have hd : (fun s => ∑ g, χ g * point g s) = χ := by
      funext s
      simp [point]
    simpa only [hd] using sumIdentity_848 Finset.univ χ point (ρ+1) i
  unfold layer
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := (indices n).filter (fun i => i.2 = 0))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- 每个群元的素数一次幂权。与子群无关。 -/
def firstBias (ρ : ℂ) (n : ℕ) (g : Gal(M/ℚ)) : ℝ := (layer 0 (point g) ρ n).re

/-- 先对这个权共轭求和，再取两个子群上的归一化平均。 -/
def primeGap (H J : Subgroup Gal(M/ℚ)) (ρ : ℂ) (n : ℕ) : ℝ :=
  subgroupMean (firstBias ρ n) H - subgroupMean (firstBias ρ n) J + squareBias H J ρ

theorem gap_eq {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J) (ρ : ℂ) (n : ℕ) :
    primeGap H J ρ n = (layer 0 (pair H J) ρ n).re + squareBias H J ρ := by
  unfold primeGap
  congr 1
  rw [expand_first, Complex.re_sum, ← correlation_is_difference _ h]
  symm
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [pair_eq_corr h]
  simp [firstBias, Complex.mul_re, mul_comm]

/-- 辅助记号，量词取自公开的正实部零点定位命题。 -/
def Location : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ Z : ℂ → ℂ,
    Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s-1) * dedekindZeta F s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1/2

theorem right_of_location {Z : ℂ → ℂ}
    (h : ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1/2) :
    ∀ s : ℂ, 1/2 < s.re → Z s ≠ 0 := by
  intro s hs hz
  linarith [h s (by linarith) hz]

/-- 只需要一个任意小的固定间隙，允许稀疏无界子列。 -/
def BelowOne (u : ℕ → ℝ) : Prop := ∃ b : ℝ, b < 1 ∧ ∃ᶠ n in atTop, u n ≤ b

theorem order_of_below {u : ℕ → ℝ} {a b : ℕ}
    (ht : Tendsto u atTop (𝓝 ((a : ℝ) - (b : ℝ)))) (hb : BelowOne u) : a ≤ b := by
  obtain ⟨c, hc, hu⟩ := hb
  have he := le_of_tendsto_of_frequently ht hu
  by_contra hn
  have h : b + 1 ≤ a := by omega
  have h' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h
  linarith

/-- 只对极大真子群要求算术估计。这里不出现任何 ζ、零点、表示或延拓。 -/
def PrimeEdges : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H J : Subgroup Gal(L/ℚ)), H ⋖ J → ∀ ρ : ℂ, ρ.re = 1/2 →
      BelowOne (primeGap H J ρ)

/-- 固定一个正规闭包和高度，临界窗同时提取固定域的自然数阶差。 -/
theorem fixed_orders (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (hl : Location) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ∃ d : Subgroup Gal(M/ℚ) → ℕ, ∀ H J, H ≤ J →
      Tendsto (primeGap H J ρ) atTop (𝓝 ((d J : ℝ) - (d H : ℝ))) := by
  have ex (H : Subgroup Gal(M/ℚ)) :
      ∃ Z, Regularizes (fixedField H) Z ∧ ∀ s : ℂ, 1/2 < s.re → Z s ≠ 0 := by
    obtain ⟨Z,hd,he,hz⟩ := hl (fixedField H)
    exact ⟨Z,⟨hd,he⟩,right_of_location hz⟩
  choose Z hZ hfree using ex
  refine ⟨fun H => analyticOrderNatAt (Z H) ρ, fun H J h => ?_⟩
  have ht := first_limit (M := M) (hZ J) (hZ H) (hfree J) (hfree H) hρ
    (boundary_of_location hl hρ)
  rw [subgroup_fixed, subgroup_fixed] at ht
  exact ht.congr' (Eventually.of_forall fun n => (gap_eq h ρ n).symm)

/-- 有限偏序上逐条比较极大真子群，得到任意嵌套子群的极限非正。
不同边的无界子列不必同步。 -/
theorem gap_nonpos (hl : Location) (hw : PrimeEdges)
    {H J : Subgroup Gal(M/ℚ)} (h : H ≤ J) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ∃ a : ℝ, a ≤ 0 ∧ Tendsto (primeGap H J ρ) atTop (𝓝 a) := by
  obtain ⟨d,hd⟩ := fixed_orders M hl hρ
  letI : Finite (Subgroup Gal(M/ℚ)) :=
    Finite.of_injective (fun U : Subgroup Gal(M/ℚ) => (U : Set Gal(M/ℚ))) SetLike.coe_injective
  letI : LocallyFiniteOrder (Subgroup Gal(M/ℚ)) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  have hanti : Antitone d := by
    rw [antitone_iff_forall_covBy]
    exact fun U V hUV => order_of_below (hd U V hUV.le) (hw M U V hUV ρ hρ)
  exact ⟨_, sub_nonpos.mpr (Nat.cast_le.mpr (hanti h)), hd H J h⟩

/-- 从两域完备化、公开零点定位和极大真子群的纯算术上界到指定商题。 -/
theorem quotient_of_prime_edges {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (hl : Location) (hw : PrimeEdges) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  obtain ⟨M, _, _, _, _, _, _⟩ := existsGaloisTower k K
  have hsub : subgroupGal K M ≤ subgroupGal k M := by
    intro g hg x
    rw [IsScalarTower.algebraMap_apply k K M]
    exact hg _
  obtain ⟨A, ha, he, hza⟩ := hl k
  obtain ⟨B, hb, hf, hzb⟩ := hl K
  have hA : Regularizes k A := ⟨ha,he⟩
  have hB : Regularizes K B := ⟨hb,hf⟩
  apply (quotient_iff_critical hx hy hA hB hza).mpr
  intro ρ hρ
  obtain ⟨a,ha0,ht⟩ := gap_nonpos hl hw hsub hρ
  have hu := first_limit (M := M) hA hB (right_of_location hza) (right_of_location hzb)
    hρ (boundary_of_location hl hρ)
  have heq := tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun n => gap_eq hsub ρ n)) hu
  rw [heq] at ha0
  exact Nat.cast_le.mp (sub_nonpos.mp ha0)

end Goldbach.Quotient.Window
end
end FileQWFinal

section FileQWQuadratic
/-!
# 正系数泊松窗的二次型

原件 M04716 的目标轮廓与 M45704 的对角误差提示使用慢衰减的非负权。
原作 Alpöge、匿名合作者与 Claude。Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
以下为独立推导。单边卷积的矩阵元满足两项递推。每行对绝对可和误差
都是压缩，常数列的对称化正好为一，故允许一阶质量的对角误差。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Finset

/-- 一次几何平均，记负一号位置为零。 -/
def smooth (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 0 / 2
  | n+1 => (v (n+1) + smooth v n) / 2

/-- 延迟相关的矩阵元。左、右两边用 m、n 阶的泊松单项。 -/
def response (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => smooth u
  | m+1 => smooth (response u m)

/-- 非负系数的质量。 -/
def mass (N : ℕ) (w : ℕ → ℝ) := ∑ m ∈ range N, w m

/-- 对相同的两条轮廓求二次型。 -/
def energy (N : ℕ) (w u : ℕ → ℝ) :=
  ∑ m ∈ range N, w m * ∑ n ∈ range N, w n * response u m n

theorem smooth_mono {v z : ℕ → ℝ} (h : ∀ n, v n ≤ z n) (n : ℕ) :
    smooth v n ≤ smooth z n := by
  induction n with
  | zero => rw [smooth, smooth]; exact div_le_div_of_nonneg_right (h 0) (by norm_num)
  | succ n ih => rw [smooth, smooth]; exact div_le_div_of_nonneg_right (add_le_add (h _) ih) (by norm_num)

theorem response_mono {u v : ℕ → ℝ} (h : ∀ n, u n ≤ v n) (m n : ℕ) :
    response u m n ≤ response v m n := by
  induction m generalizing n with
  | zero => exact smooth_mono h n
  | succ m ih => exact smooth_mono ih n

theorem smooth_zero : smooth (fun _ => 0) = fun _ => 0 := by
  funext n
  induction n with
  | zero => simp [smooth]
  | succ n ih => rw [smooth, ih]; norm_num

theorem response_zero (m : ℕ) : response (fun _ => 0) m = fun _ => 0 := by
  induction m with
  | zero => exact smooth_zero
  | succ m ih => rw [response, ih, smooth_zero]

theorem response_pos {u : ℕ → ℝ} (h : ∀ n, 0 ≤ u n) (m n : ℕ) :
    0 ≤ response u m n := by
  simpa only [response_zero] using response_mono (u := fun _ => 0) h m n

theorem smooth_add (v z : ℕ → ℝ) : smooth (v + z) = smooth v + smooth z := by
  funext n
  induction n with
  | zero => simp only [Pi.add_apply, smooth]; ring
  | succ n ih => simp only [Pi.add_apply, smooth] at *; rw [ih]; ring

theorem response_add (u v : ℕ → ℝ) (m : ℕ) :
    response (u + v) m = response u m + response v m := by
  induction m with
  | zero => exact smooth_add u v
  | succ m ih => rw [response, response, response, ih, smooth_add]

/-- 每次平滑在有限段内只留下一个右端点的缺额。 -/
theorem smooth_sum (v : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range (N+1), smooth v n) + smooth v N = ∑ n ∈ range (N+1), v n := by
  induction N with
  | zero => simp [smooth] <;> ring
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ v, show smooth v (N+1) = (v (N+1) + smooth v N)/2 by rfl]
    linarith

theorem smooth_le {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (N : ℕ) :
    ∑ n ∈ range N, smooth v n ≤ ∑ n ∈ range N, v n := by
  cases N with
  | zero => simp
  | succ N =>
    rw [← smooth_sum v N]
    exact le_add_of_nonneg_right (response_pos hv 0 N)

theorem response_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (m N : ℕ) :
    ∑ n ∈ range N, response u m n ≤ ∑ n ∈ range N, u n := by
  induction m with
  | zero => exact smooth_le hu N
  | succ m ih => exact (smooth_le (response_pos hu m) N).trans ih

/-- 两个单边相关覆盖整个象限，对角线已均分。 -/
theorem response_const (a : ℝ) (m n : ℕ) :
    response (fun _ => a) m n + response (fun _ => a) n m = a := by
  let u : ℕ → ℝ := fun _ => a
  have hz (j : ℕ) : response u 0 (j+1) = (a + response u 0 j)/2 := by rfl
  have hs (j : ℕ) : response u (j+1) 0 = response u j 0 /2 := by rfl
  have hh (i j : ℕ) : response u (i+1) (j+1) =
      (response u i (j+1) + response u (i+1) j) / 2 := by rfl
  change response u m n + response u n m = a
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => change a/2+a/2=a; ring
    | succ n ih => rw [hz n, hs n]; linarith
  | succ m hm =>
    induction n with
    | zero => rw [hs m, hz m]; linarith [hm 0]
    | succ n hn => rw [hh m n, hh n m]; linarith [hm (n+1)]

theorem energy_const (N : ℕ) (w : ℕ → ℝ) (a : ℝ) :
    energy N w (fun _ => a) = a / 2 * mass N w ^ 2 := by
  let u : ℕ → ℝ := fun _ => a
  have h : energy N w u + energy N w u = a * (mass N w * mass N w) := by
    let f (m n : ℕ) := w m * (w n * response u m n)
    have he : energy N w u = ∑ m ∈ range N, ∑ n ∈ range N, f m n := by
      simp only [energy, Finset.mul_sum, f]
    have he' : energy N w u = ∑ n ∈ range N, ∑ m ∈ range N, f m n :=
      he.trans Finset.sum_comm
    conv_lhs =>
      lhs
      rw [he]
    conv_lhs =>
      rhs
      rw [he']
    simp only [mass, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    unfold f u
    linear_combination w m * w n * response_const a m n
  dsimp [u] at h
  linarith

theorem energy_add (N : ℕ) (w u v : ℕ → ℝ) :
    energy N w (u+v) = energy N w u + energy N w v := by
  simp only [energy, response_add, Pi.add_apply, mul_add, sum_add_distrib]

theorem energy_mono {N : ℕ} {w u v : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, u i ≤ v i) : energy N w u ≤ energy N w v := by
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (response_mono h m n) (hw n)) (hw m)

/-- 绝对可和误差至多贡献一次质量。 -/
theorem energy_le {N : ℕ} {w u : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hs : Summable u) :
    energy N w u ≤ mass N w * ∑' i, u i := by
  unfold mass energy
  rw [sum_mul]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hw m)
  refine le_trans ?_ ((response_le hu m N).trans (hs.sum_le_tsum (range N) (fun i _ => hu i)))
  exact sum_le_sum fun n _ => mul_le_of_le_one_left (response_pos hu m n) (hw' n)

/-- 允许任意固定的一次误差，甚至允许小于半单位的二次误差。
每个精度只需一套系数，长度也可自由选择。 -/
def DiagonalBound (u : ℕ → ℝ) : Prop :=
  ∃ b C : ℝ, b < 1/2 ∧ ∀ R : ℝ, ∃ (N : ℕ) (w : ℕ → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ R < mass N w ∧
    energy N w u ≤ b * mass N w ^ 2 + C * mass N w

/-- 二次估计迫使整数阶差非正。 -/
theorem compare_of_diagonal {u : ℕ → ℝ} {a b : ℕ}
    (hs : Summable (fun i => u i - ((a : ℝ) - b))) (hd : DiagonalBound u) : a ≤ b := by
  by_contra hn
  have hab : b+1 ≤ a := by omega
  have hab' : (b : ℝ)+1 ≤ a := by exact_mod_cast hab
  let e := fun i => ‖u i - ((a : ℝ)-b)‖
  let E := ∑' i, e i
  obtain ⟨c,C,hc,hq⟩ := hd
  obtain ⟨N,w,hw,hw',hM,hupper⟩ := hq (max 0 ((E+C)/(1/2-c)))
  have hp : 0 < mass N w := (le_max_left _ _).trans_lt hM
  have hlarge := (div_lt_iff₀ (show 0 < 1/2-c by linarith)).mp ((le_max_right _ _).trans_lt hM)
  have hlo : energy N w (fun _ => (a : ℝ)-b) ≤ energy N w (u+e) := by
    apply energy_mono hw
    intro i
    dsimp [e]
    linarith [neg_le_abs (u i - ((a : ℝ)-b)), Real.norm_eq_abs (u i - ((a : ℝ)-b))]
  rw [energy_const, energy_add] at hlo
  have he : energy N w e ≤ mass N w * E := energy_le hw hw' (fun i => norm_nonneg _) hs.norm
  have hstrict := mul_lt_mul_of_pos_right hlarge hp
  have hgap := mul_le_mul_of_nonneg_right hab' (sq_nonneg (mass N w))
  linarith

/-- 与原卷缓慢衰减目标对应的一个具体系数选择。 -/
def taper (m : ℕ) := (1 / (m+1) : ℝ)

theorem taper_bounds (m : ℕ) : 0 ≤ taper m ∧ taper m ≤ 1 := by
  unfold taper
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    simp

theorem taper_mass : Tendsto (fun N => mass N taper) atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

end Goldbach.Quotient.Window
end

/-!
# 递推矩阵元的半轴相关公式

原作 Alpöge、匿名合作者与 Claude，Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland，Apache-2.0。
对照 M04716、M45704。取 x = u − j log p，延迟 d = j log p。
只对有限区间用微积分基本定理，再让端点趋于无穷。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology MeasureTheory Finset

/-- 非负半轴上的泊松单项。 -/
def pulse (n : ℕ) (x : ℝ) : ℝ := x^n * Real.exp (-x) / n.factorial

def lowerPulse : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => pulse n

theorem pulse_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (pulse n) (lowerPulse n x - pulse n x) x := by
  have h := ((hasDerivAt_pow n x).mul (hasDerivAt_id' x).neg.exp).div_const (n.factorial : ℝ)
  convert h using 1
  · rfl
  cases n with
  | zero => simp [lowerPulse, pulse]
  | succ n =>
    simp only [lowerPulse, pulse, Pi.neg_apply, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    have hp : (n.factorial : ℝ) ≠ 0 := by positivity
    have hq : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem pulse_cont (n : ℕ) : Continuous (pulse n) :=
  continuous_iff_continuousAt.mpr fun x => (pulse_deriv n x).continuousAt

theorem lower_cont (n : ℕ) : Continuous (lowerPulse n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact pulse_cont n

theorem pulse_decay (m : ℕ) : Tendsto (pulse m) atTop (𝓝 0) := by
  unfold pulse
  simpa only [zero_div] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).div_const (m.factorial : ℝ)

/-- 两单项之间的有限区间积分。 -/
def area (d : ℝ) (m n : ℕ) (T : ℝ) := ∫ x in (0 : ℝ)..T, pulse m x * pulse n (x+d)

def leftArea (d : ℝ) (m n : ℕ) (T : ℝ) :=
  (∫ x in (0 : ℝ)..T, lowerPulse m x * pulse n (x+d)) + pulse m 0 * pulse n d

def rightArea (d : ℝ) (m n : ℕ) (T : ℝ) :=
  ∫ x in (0 : ℝ)..T, pulse m x * lowerPulse n (x+d)

theorem area_step (d : ℝ) (m n : ℕ) (T : ℝ) :
    area d m n T =
      (leftArea d m n T + rightArea d m n T - pulse m T * pulse n (T+d))/2 := by
  let f := fun x => pulse m x * pulse n (x+d)
  let g := fun x => lowerPulse m x * pulse n (x+d)
  let h := fun x => pulse m x * lowerPulse n (x+d)
  have hc : Continuous (fun x : ℝ => x+d) := continuous_id.add continuous_const
  have cf : Continuous f := (pulse_cont m).mul ((pulse_cont n).comp hc)
  have cg : Continuous g := (lower_cont m).mul ((pulse_cont n).comp hc)
  have ch : Continuous h := (pulse_cont m).mul ((lower_cont n).comp hc)
  have c2 : Continuous (fun x => 2 * f x) := continuous_const.mul cf
  have hd (x : ℝ) : HasDerivAt f (g x + h x - 2*f x) x := by
    have he := (pulse_deriv n (x+d)).comp x ((hasDerivAt_id' x).add_const d)
    convert (pulse_deriv m x).mul he using 1
    · rfl
    dsimp [g,h,f]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (f := f) (f' := fun x => g x + h x - 2*f x)
    (fun x _ => hd x) (((cg.add ch).sub c2).intervalIntegrable _ _)
  have cgh : Continuous (fun x => g x + h x) := cg.add ch
  rw [intervalIntegral.integral_sub (cgh.intervalIntegrable _ _)
    (c2.intervalIntegrable _ _), intervalIntegral.integral_add (cg.intervalIntegrable _ _)
      (ch.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hi
  simp only [f,g,h,zero_add] at hi
  unfold area leftArea rightArea
  linarith

theorem area_limit (d : ℝ) (m n : ℕ) :
    Tendsto (area d m n) atTop (𝓝 (response (fun k => pulse k d) m n)) := by
  have step (i j : ℕ) {a b : ℝ} (ha : Tendsto (leftArea d i j) atTop (𝓝 a))
      (hb : Tendsto (rightArea d i j) atTop (𝓝 b)) :
      Tendsto (area d i j) atTop (𝓝 ((a+b)/2)) := by
    have hh : Tendsto (fun T => pulse j (T+d)) atTop (𝓝 0) :=
      (pulse_decay j).comp (tendsto_atTop_add_const_right _ d tendsto_id)
    have he := (((ha.add hb).sub ((pulse_decay i).mul hh)).div_const 2)
    simp only [mul_zero, sub_zero] at he
    exact he.congr' (Eventually.of_forall fun T => (area_step d i j T).symm)
  have lz (j : ℕ) : Tendsto (leftArea d 0 j) atTop (𝓝 (pulse j d)) := by
    have he : leftArea d 0 j = fun _ => pulse j d := by
      funext T
      simp [leftArea, lowerPulse, pulse]
    rw [he]
    exact tendsto_const_nhds
  have rz (i : ℕ) : Tendsto (rightArea d i 0) atTop (𝓝 0) := by
    have he : rightArea d i 0 = fun _ => 0 := by
      funext T
      simp [rightArea, lowerPulse]
    rw [he]
    exact tendsto_const_nhds
  have ls (i j : ℕ) : leftArea d (i+1) j = area d i j := by
    funext T
    simp [leftArea, lowerPulse, pulse, area]
  have rs (i j : ℕ) : rightArea d i (j+1) = area d i j := rfl
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simpa [response, smooth] using step 0 0 (lz 0) (rz 0)
    | succ n ih =>
      have hj := ih
      rw [← rs 0 n] at hj
      exact step 0 (n+1) (lz _) hj
  | succ m hm =>
    induction n with
    | zero =>
      have hj := hm 0
      rw [← ls m 0] at hj
      have he := step (m+1) 0 hj (rz _)
      simpa [response, smooth] using he
    | succ n ih =>
      refine step (m+1) (n+1) (a := response (fun k => pulse k d) m (n+1))
        (b := response (fun k => pulse k d) (m+1) n) ?_ ?_
      · rw [ls]; exact hm _
      · rw [rs]; exact ih

/-- 一条非负轮廓，支撑于半轴上时使用其在 x ≥ 0 的限制。 -/
def profile (N : ℕ) (w : ℕ → ℝ) (x : ℝ) := ∑ m ∈ range N, w m * pulse m x

theorem profile_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ profile N w x := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (by unfold pulse; positivity)

theorem profile_area (N : ℕ) (w : ℕ → ℝ) (d T : ℝ) :
    (∫ x in (0 : ℝ)..T, profile N w x * profile N w (x+d)) =
      ∑ m ∈ range N, w m * ∑ n ∈ range N, w n * area d m n T := by
  have hc (m n : ℕ) : Continuous (fun x => pulse m x * pulse n (x+d)) :=
    (pulse_cont m).mul ((pulse_cont n).comp (continuous_id.add continuous_const))
  have hc' (m n : ℕ) : Continuous (fun x => w n * (pulse m x * pulse n (x+d))) :=
    continuous_const.mul (hc m n)
  have h1 (m : ℕ) : Continuous (fun x => w m * (∑ n ∈ range N,
      w n * (pulse m x * pulse n (x+d)))) :=
    continuous_const.mul (continuous_finsetSum (range N) fun n _ => hc' m n)
  have he (x : ℝ) : profile N w x * profile N w (x+d) =
      ∑ m ∈ range N, w m * ∑ n ∈ range N, w n * (pulse m x * pulse n (x+d)) := by
    unfold profile
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun m _ => (h1 m).intervalIntegrable _ _)]
  refine sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun n _ =>
      (hc' m n).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, area]

/-- 递推二次型恰为这条轮廓在给定延迟的单边自相关。 -/
theorem profile_limit (N : ℕ) (w : ℕ → ℝ) (d : ℝ) :
    Tendsto (fun T => ∫ x in (0 : ℝ)..T, profile N w x * profile N w (x+d))
      atTop (𝓝 (energy N w (fun k => pulse k d))) := by
  simp_rw [profile_area]
  exact tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun n _ => tendsto_const_nhds.mul (area_limit d m n))

end Goldbach.Quotient.Window
end

/-!
# 从算术移位二次估计到有符号零阶

对照 M04716、M45704、M71019 和 M29129。原作 Alpöge、匿名合作者与 Claude。
Copyright 2026 Levent Alpöge。可读版 Copyright 2026 Andrew V. Sutherland。
Apache-2.0。这里的二次型是配定一个子群平均差之后的一条算术和。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open Filter Topology NumberField ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory
open Goldbach.Compositum.Continuation

section Matrix
variable {ι : Type} {f : ι → ℕ → ℝ} {u : ℕ → ℝ}

theorem smooth_sum_interchange (h : ∀ n, HasSum (fun i => f i n) (u n)) (n : ℕ) :
    HasSum (fun i => smooth (f i) n) (smooth u n) := by
  induction n with
  | zero => exact (h 0).div_const 2
  | succ n ih => exact ((h (n+1)).add ih).div_const 2

theorem response_sum_interchange (h : ∀ n, HasSum (fun i => f i n) (u n)) (m n : ℕ) :
    HasSum (fun i => response (f i) m n) (response u m n) := by
  induction m generalizing n with
  | zero => exact smooth_sum_interchange h n
  | succ m ih => exact smooth_sum_interchange (f := fun i => response (f i) m) ih n

theorem energy_sum_interchange (h : ∀ n, HasSum (fun i => f i n) (u n))
    (N : ℕ) (w : ℕ → ℝ) :
    HasSum (fun i => energy N w (f i)) (energy N w u) := by
  unfold energy
  exact hasSum_sum fun m _ => (hasSum_sum fun n _ =>
    (response_sum_interchange h m n).mul_left (w n)).mul_left (w m)

theorem smooth_scale (a : ℝ) (v : ℕ → ℝ) :
    smooth (fun k => a * v k) = fun n => a * smooth v n := by
  funext n
  induction n with
  | zero => simp only [smooth]; ring
  | succ n ih => simp only [smooth] at *; rw [ih]; ring

theorem response_scale (a : ℝ) (v : ℕ → ℝ) (m : ℕ) :
    response (fun k => a * v k) m = fun n => a * response v m n := by
  induction m with
  | zero => exact smooth_scale a v
  | succ m ih =>
    rw [response, ih, smooth_scale]
    rfl

theorem energy_scale (N : ℕ) (w v : ℕ → ℝ) (a : ℝ) :
    energy N w (fun k => a * v k) = a * energy N w v := by
  simp only [energy, response_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

end Matrix

variable {M : Type} [Field M] [NumberField M]

/-- 每一素数幂的对数导数项，暂不对素数求和。 -/
def localWeight (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (i : PrimeIndex) : ℝ :=
  (idealAbsNorm_4 χ ρ i * (length i : ℂ)).re

/-- 对数导数中的 j 消去，留下 log Nv。 -/
theorem localWeight_eq (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (i : PrimeIndex) :
    localWeight χ ρ i = Real.log (Ideal.absNorm i.1.asIdeal) *
      (idealGalNcard χ i.1 (i.2+1) * Complex.exp (-ρ * (length i : ℂ))).re := by
  have hn := EulerProduct.idealBound_36 i.1
  have hN : (Ideal.absNorm i.1.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : Ideal.absNorm i.1.asIdeal ≠ 0)
  have hj : ((i.2 : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero i.2)
  have he : idealAbsNorm_4 χ ρ i * (length i : ℂ) =
      (Real.log (Ideal.absNorm i.1.asIdeal) : ℂ) *
        (idealGalNcard χ i.1 (i.2+1) * Complex.exp (-ρ * (length i : ℂ))) := by
    unfold idealAbsNorm_4 length
    rw [Complex.cpow_def_of_ne_zero hN, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.natCast_log]
    rw [show Complex.log (Ideal.absNorm i.1.asIdeal : ℂ) * -(((i.2 : ℂ)+1)*ρ) =
        -ρ * (((i.2 : ℂ)+1) * Complex.log (Ideal.absNorm i.1.asIdeal : ℂ)) by ring]
    field_simp <;> ring
  unfold localWeight
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- 所有衰减及阶乘都进入泊松轮廓。 -/
theorem term_eq_local (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2) (n : ℕ)
    (i : PrimeIndex) :
    ((primeData χ hρ).termMoment n i).re = localWeight χ ρ i * pulse n (length i) := by
  have he := prime_shift χ (ρ-1) (-1) i
  rw [sub_add_cancel, show ray (ρ-1) (-1) = ρ+1 by unfold ray; ring,
    neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at he
  have hc : (primeData χ hρ).termMoment n i =
      (idealAbsNorm_4 χ ρ i * (length i : ℂ)) * (pulse n (length i) : ℂ) := by
    simp only [Data.termMoment, primeData, he, pulse, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  rw [hc, Complex.mul_re]
  simp [localWeight]

/-- 与 profile_limit 中半轴相关完全相同的核。 -/
def lag (N : ℕ) (w : ℕ → ℝ) (d : ℝ) :=
  energy N w (fun k => pulse k d)

/-- 无需截断的绝对收敛算术式。 -/
def primeForm (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑' i, localWeight χ ρ i * lag N w (length i)

/-- 绝对收敛和二次型之间可以逐项换序。 -/
theorem primeForm_hasSum (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : ρ.re = 1/2)
    (N : ℕ) (w : ℕ → ℝ) :
    HasSum (fun i => localWeight χ ρ i * lag N w (length i))
      (energy N w (fun k => ((primeData χ hρ).moment k).re)) := by
  have h (n : ℕ) : HasSum (fun i => localWeight χ ρ i * pulse n (length i))
      (((primeData χ hρ).moment n).re) := by
    simpa only [term_eq_local, Data.moment] using
      Complex.hasSum_re (((primeData χ hρ).summable_moment n).hasSum)
  simpa only [energy_scale, lag] using
    energy_sum_interchange (f := fun i n => localWeight χ ρ i * pulse n (length i)) h N w

/-- 仅一组三角平移权的对角上界。 -/
def LagBound (χ : Gal(M/ℚ) → ℂ) (ρ : ℂ) : Prop :=
  ∃ b C : ℝ, b < 1/2 ∧ ∀ R : ℝ, ∃ (N : ℕ) (w : ℕ → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ R < mass N w ∧
    primeForm χ ρ N w ≤ b * mass N w ^ 2 + C * mass N w

theorem diagonal_of_lag {χ : Gal(M/ℚ) → ℂ} {ρ : ℂ} (hρ : ρ.re = 1/2)
    (h : LagBound χ ρ) : DiagonalBound (fun k => ((primeData χ hρ).moment k).re) := by
  obtain ⟨b,C,hb,h⟩ := h
  refine ⟨b,C,hb,fun R => ?_⟩
  obtain ⟨N,w,h0,h1,hM,hF⟩ := h R
  refine ⟨N,w,h0,h1,hM,?_⟩
  rwa [← (primeForm_hasSum χ hρ N w).tsum_eq]

variable [IsGalois ℚ M]

/-- 由两域的右侧无零与 Euler 恒等式，直接得到可和矩误差。 -/
theorem moment_error {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k M] [Algebra K M] {A B : ℂ → ℂ}
    (ha : Regularizes k A) (hb : Regularizes K B)
    (ha0 : ∀ s : ℂ, 1/2 < s.re → A s ≠ 0) (hb0 : ∀ s : ℂ, 1/2 < s.re → B s ≠ 0)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    Summable (fun n => ((primeData (pair (subgroupGal K M) (subgroupGal k M)) hρ).moment n).re -
      ((analyticOrderNatAt A ρ : ℝ) - (analyticOrderNatAt B ρ : ℝ))) := by
  let D := primeData (pair (subgroupGal K M) (subgroupGal k M)) hρ
  have hs := signed_error D ha.1 hb.1 (ha.ne_zero (by norm_num)) (hb.ne_zero (by norm_num))
    (fun s h => ha0 s (hρ ▸ h)) (fun s h => hb0 s (hρ ▸ h))
    (pair_identity (M := M) ha hb hρ)
  have hr := (Complex.hasSum_re (D.band_error.add hs).hasSum).summable
  simpa only [D, sub_add_sub_cancel, Complex.sub_re, Complex.natCast_re] using hr

/-- 极大真子群版本。每个高度只需要特定的嵌套差。 -/
def LagEdges : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (H J : Subgroup Gal(L/ℚ)), H ⋖ J → ∀ ρ : ℂ, ρ.re = 1/2 → LagBound (pair H J) ρ

theorem edges_of_lag (hl : Location) (hq : LagEdges) : PrimeEdges := by
  intro L _ _ _ H J h ρ hρ
  obtain ⟨A,ha,he,hza⟩ := hl (IntermediateField.fixedField J)
  obtain ⟨B,hb,hf,hzb⟩ := hl (IntermediateField.fixedField H)
  have hA : Regularizes (IntermediateField.fixedField J) A := ⟨ha,he⟩
  have hB : Regularizes (IntermediateField.fixedField H) B := ⟨hb,hf⟩
  have hs := moment_error (M := L) hA hB (right_of_location hza) (right_of_location hzb) hρ
  rw [subgroup_fixed, subgroup_fixed] at hs
  have hc := compare_of_diagonal hs (diagonal_of_lag hρ (hq L H J h ρ hρ))
  have ht := first_limit (M := L) hA hB (right_of_location hza) (right_of_location hzb)
    hρ (boundary_of_location hl hρ)
  rw [subgroup_fixed, subgroup_fixed] at ht
  have hd := ht.congr' (Eventually.of_forall fun n => (gap_eq h.le ρ n).symm)
  refine ⟨1/2,by norm_num,?_⟩
  have hc' : (analyticOrderNatAt A ρ : ℝ) ≤ (analyticOrderNatAt B ρ : ℝ) := by exact_mod_cast hc
  exact (hd.eventually (gt_mem_nhds (show (analyticOrderNatAt A ρ : ℝ) -
    (analyticOrderNatAt B ρ : ℝ) < 1/2 by linarith))).frequently.mono fun _ hu => le_of_lt hu

theorem quotient_of_lags {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {X Y : ℂ → ℂ}
    (hx : Completes k X) (hy : Completes K Y) (hl : Location) (hq : LagEdges) :
    EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  quotient_of_prime_edges hx hy hl (edges_of_lag hl hq)

end Goldbach.Quotient.Window
end
end FileQWQuadratic

section FileQWRational
/-!
# 常数背景的实中心没有零点

来源为原卷 P.M47825 第 9–189 行和 P.M88604 第 13–51、65–88 行。
原作 Alpöge、匿名合作者与 Claude。Copyright 2026 Levent Alpöge。
可读版 Copyright 2026 Andrew V. Sutherland。许可 Apache-2.0。
本次移植重命名声明与局部量，缩小依赖并把最后的全群 Artin 表达替为
Regularizes ℚ 接口。许可和上游 NOTICE 见本工位 zeros 许可记录。
-/

noncomputable section
namespace Goldbach.Quotient.Window.Rational
open Goldbach.Compositum.Continuation
open Real MeasureTheory Filter Topology Set

/-- 只从一开始计算小数部分。 -/
def fractionalPart (x : ℝ) : ℝ := (Ici (1 : ℝ)).indicator Int.fract x

/-- 小数部分的 Mellin 变换。 -/
def mellinFraction (s : ℂ) : ℂ := mellin (fun x : ℝ => (fractionalPart x : ℂ)) (-s)

lemma fractionalPart_nonneg (x : ℝ) : 0 ≤ fractionalPart x :=
  Set.indicator_nonneg (fun y _ => Int.fract_nonneg y) x

lemma fractionalPart_le (x : ℝ) : fractionalPart x ≤ 1 := by
  unfold fractionalPart
  by_cases hx : x ∈ Ici (1 : ℝ)
  · rw [Set.indicator_of_mem hx]; exact (Int.fract_lt_one x).le
  · rw [Set.indicator_of_notMem hx]; norm_num

lemma measurable_fractionalPart : Measurable fractionalPart :=
  (measurable_fract (R := ℝ)).indicator measurableSet_Ici

lemma fractionalPart_zero {x : ℝ} (hx : x < 1) : fractionalPart x = 0 :=
  Set.indicator_of_notMem (by simpa using hx) _

theorem mellinFraction_differentiable {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ mellinFraction s := by
  have hloc : LocallyIntegrableOn (fun x : ℝ => (fractionalPart x : ℂ)) (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine locallyIntegrable_iff.2 fun K hK => ?_
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const hK.measure_lt_top.ne)
      (Complex.measurable_ofReal.comp measurable_fractionalPart).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fractionalPart_nonneg x)]
    exact fractionalPart_le x
  have htop : (fun x : ℝ => (fractionalPart x : ℂ)) =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [neg_zero, Real.rpow_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (fractionalPart_nonneg x), norm_one, one_mul]
    exact fractionalPart_le x
  have hbot : (fun x : ℝ => (fractionalPart x : ℂ)) =O[𝓝[>] 0] (· ^ (-((-s).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [fractionalPart_zero hx.2]
    simp
  have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by rw [Complex.neg_re]; linarith) hbot (by linarith)
  exact h.comp s differentiableAt_id.neg

lemma mellinFraction_real (σ : ℝ) :
    mellinFraction σ = ((∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * fractionalPart t : ℝ) : ℂ) := by
  rw [mellinFraction, mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
  push_cast
  ring_nf

lemma mellinFraction_nonneg (σ : ℝ) :
    0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * fractionalPart t :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (fractionalPart_nonneg t)

lemma integral_eq_termTSum {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * fractionalPart t = ZetaAsymptotics.termTSum σ := by
  have h1 : ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * fractionalPart t =
      ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) * fractionalPart t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) fun x hx => ?_
    have hx1 : x ≤ 1 := not_lt.1 hx.2
    rcases hx1.lt_or_eq with hlt | heq
    · rw [fractionalPart_zero hlt, mul_zero]
    · rw [heq, fractionalPart, Set.indicator_of_mem (mem_Ici.2 le_rfl), Int.fract_one, mul_zero]
  have hU : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      have hc : (1 : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hx (Nat.le_ceil x)
      have h2 : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hc
      have h3 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      refine ⟨⌈x⌉₊ - 2, ?_, ?_⟩
      · rw [Nat.cast_sub h2]; push_cast; linarith
      · rw [Nat.cast_sub h2]; push_cast; linarith [Nat.le_ceil x]
    · rintro ⟨n, hn, -⟩
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ => Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1)) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x hxm hxn => hmn ?_
    have h1 : (m : ℝ) < n + 1 := by linarith [hxm.1, hxn.2]
    have h2 : (n : ℝ) < m + 1 := by linarith [hxn.1, hxm.2]
    have hmn : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  have hint : IntegrableOn (fun t : ℝ => t ^ (-σ - 1) * fractionalPart t) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) one_pos)
      ((measurable_id.pow_const _).mul measurable_fractionalPart).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hpow : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow, abs_of_nonneg (fractionalPart_nonneg t)]
    exact mul_le_of_le_one_right hpow (fractionalPart_le t)
  rw [h1, hU] at *
  have hs := hasSum_integral_iUnion (fun n => measurableSet_Ioc) hd hint
  rw [ZetaAsymptotics.termTSum, ← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [ZetaAsymptotics.term, intervalIntegral.integral_of_le (by push_cast; linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  push_cast
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := by linarith [hx.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hfr : fractionalPart x = x - (n + 1) := by
    rw [fractionalPart, Set.indicator_of_mem (mem_Ici.2 (by linarith [hx.1,
      (n.cast_nonneg : (0 : ℝ) ≤ n)]))]
    exact Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2], ⟨n + 1, by push_cast; ring⟩⟩
  rw [hfr, show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hx0.le, div_eq_mul_inv, mul_comm]

lemma regularized_formula_real {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta₁ σ = σ - σ * (σ - 1) * mellinFraction σ := by
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have h1 : riemannZeta₁ σ = (σ - 1) * riemannZeta σ := by
    rw [riemannZeta_eq_inv_sub_mul hne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hne), one_mul]
  have h2 : riemannZeta σ = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h3 := ZetaAsymptotics.zeta_limit_aux1 hσ
  rw [h1, h2, mellinFraction_real, integral_eq_termTSum (by linarith)]
  have h4 : (σ - 1) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) =
      σ - σ * (σ - 1) * ZetaAsymptotics.termTSum σ := by
    have hs1 : σ - 1 ≠ 0 := by linarith
    have h5 : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) =
        1 / (σ - 1) + (1 - σ * ZetaAsymptotics.termTSum σ) := by linarith
    rw [h5]
    field_simp
    ring
  exact_mod_cast h4

/-- 由实轴等式和恒等原理延拓至整个右半平面。 -/
lemma regularized_formula {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * mellinFraction s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₁ {s : ℂ | 0 < s.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s => s - s * (s - 1) * mellinFraction s) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    exact (differentiableAt_id.sub ((differentiableAt_id.mul
      (differentiableAt_id.sub_const 1)).mul (mellinFraction_differentiable hz))).differentiableWithinAt
  have ht : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
      have h5 := (Complex.continuous_ofReal.tendsto 2).comp h0
      rw [Complex.ofReal_ofNat] at h5
      exact h5
    · refine Eventually.of_forall fun n => ?_
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have hcancel : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by exact_mod_cast h
      have h7 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₁ z = z - z * (z - 1) * mellinFraction z := by
    refine ht.frequently (Frequently.of_forall fun n => regularized_formula_real ?_)
    have h7 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt (r := 0)).isPreconnected
    (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) hfreq hs

/-- 实带内的积分非负，故实 ζ 没有零。 -/
theorem real_strip_nonzero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hzeta : riemannZeta₁ σ = 0 := by
    have h2 := riemannZeta_eq_inv_sub_mul hne
    rw [hz] at h2
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h (inv_ne_zero (sub_ne_zero.2 hne))
    · exact h
  rw [regularized_formula (by simpa using h0), mellinFraction_real] at hzeta
  have hI := mellinFraction_nonneg σ
  set I := ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * fractionalPart t
  have h3 : σ - σ * (σ - 1) * I = 0 := by exact_mod_cast hzeta
  have h4 : 0 ≤ σ * (1 - σ) * I := mul_nonneg (mul_nonneg h0.le (by linarith)) hI
  nlinarith


open NumberField

theorem absNorm_span_rat (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    have h := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a)
    rw [Int.cast_id, RingEquiv.symm_apply_apply] at h
    exact h.symm
  calc Algebra.norm ℤ a
      = Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a)) := by simp [ha]
    _ = Rat.ringOfIntegersEquiv a ^ Module.finrank ℤ (𝓞 ℚ) := Algebra.norm_algebraMap _
    _ = Rat.ringOfIntegersEquiv a := by
        rw [NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- 每个正范数在有理数域中恰对应一个整理想。 -/
theorem ideals_of_norm_rat {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  haveI : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩⟩⟩
  · obtain ⟨I, hI⟩ := I
    obtain ⟨J, hJ⟩ := J
    simp only
    rw [← Submodule.IsPrincipal.span_singleton_generator I,
      ← Submodule.IsPrincipal.span_singleton_generator J] at *
    rw [absNorm_span_rat] at hI hJ
    rcases Int.natAbs_eq_natAbs_iff.mp (hI.trans hJ.symm) with h | h
    · rw [Rat.ringOfIntegersEquiv.injective h]
    · have h' : Submodule.IsPrincipal.generator I = -Submodule.IsPrincipal.generator J :=
        Rat.ringOfIntegersEquiv.injective (by rw [h, map_neg])
      rw [h']
      exact Ideal.span_singleton_neg _
  · rw [absNorm_span_rat, map_natCast, Int.natAbs_natCast]

theorem rat_zeta_eq {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp only [ideals_of_norm_rat hn, Nat.cast_one, Pi.one_apply]


/-- 有理数域的一次极点正规化在实中心非零。 -/
theorem regularized_half {F : ℂ → ℂ} (hr : Regularizes ℚ F) :
    F (1 / 2) ≠ 0 := by
  have hF := hr.1
  have hG : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * riemannZeta s := by
    intro s hs
    rw [hr.2 s hs, rat_zeta_eq hs]
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp) 1).isPreconnected
  have hFa : AnalyticOnNhd ℂ F ({1}ᶜ : Set ℂ) :=
    hF.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hg : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs))).differentiableWithinAt)
      isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have hevent : F =ᶠ[nhds (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    have hu : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hu.mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hG s hs
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq hg hU h2U hevent
  have hh : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  rw [heq hh]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    real_strip_nonzero (by norm_num) (by norm_num)
  refine mul_ne_zero (by norm_num) ?_
  simpa using hz

end Goldbach.Quotient.Window.Rational
end

/-!
# 常数群函数的全部主项

在圆心 3/2 处单独剥离 ζ 的极点。得到序列 2^(n+1)，
余项由有理数域实中心非零定理控制，在全部阶数上绝对可和。
-/

noncomputable section
namespace Goldbach.Quotient.Window
open NumberField ArtinLSeries Filter Topology
open ArtinLSeries.RestrictMapQTheory
open Goldbach.Compositum.Continuation

/-- 来自实极点的显式主项。 -/
def peak (n : ℕ) : ℝ := 2^(n+1)

theorem coeff_half_pole (n : ℕ) :
    coeff (traceAt (fun z : ℂ => z-1) (1/2)) n = (peak n : ℂ) := by
  have he : traceAt (fun z : ℂ => z-1) (1/2) = fun w => 1 / (1/2-w) := by
    funext w
    unfold traceAt ray
    rw [logDeriv_apply, ((hasDerivAt_id' _).sub_const 1).deriv]
    congr 1
    ring
  have hv := iteratedDerivWithin_one_div (𝕜 := ℂ) n isOpen_univ (Set.mem_univ (1/2 : ℂ))
  rw [iteratedDerivWithin_univ] at hv
  change iteratedDeriv n (fun y : ℂ => 1/y) (1/2) = _ at hv
  have hz : (-1 - (n : ℤ)) = -((n+1 : ℕ) : ℤ) := by omega
  unfold coeff peak
  rw [he, iteratedDeriv_comp_const_sub n (fun y : ℂ => 1/y) (1/2 : ℂ)]
  simp only [sub_zero, smul_eq_mul, hv]
  simp only [hz, zpow_neg, zpow_natCast, one_div, inv_pow,
    inv_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp only [← mul_assoc]
  rw [← mul_pow]
  simp [Nat.factorial_ne_zero] <;> field_simp

theorem trivial_induced (M : Type) [Field M] [NumberField M] :
    permuted ℚ M = fun _ => 1 := by
  have h : subgroupGal ℚ M = ⊤ := by
    exact top_unique (fun g _ x => g.commutes x)
  funext g
  unfold permuted
  rw [h, induced_eq_uniform]
  have he (x : Gal(M/ℚ)) : uniform ⊤ (x⁻¹*g*x) = uniform ⊤ x := by simp [uniform]
  simp_rw [he]
  rw [uniform_sum, Complex.ofReal_one]

/-- 两个非负轮廓的常数背景误差只需一个 ℓ¹ 界。 -/
theorem peak_error (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (hl : Location) :
    Summable (fun n => peak n - ((primeData (fun _ : Gal(M/ℚ) => 1)
      (ρ := 1/2) (by norm_num)).moment n).re) := by
  obtain ⟨Z,hd,he,hloc⟩ := hl ℚ
  have hZ : Regularizes ℚ Z := ⟨hd,he⟩
  have hρ : (1/2 : ℂ).re = 1/2 := by norm_num
  let D := primeData (fun _ : Gal(M/ℚ) => 1) hρ
  let P := fun z : ℂ => z-1
  have hp : Differentiable ℂ P := by unfold P; fun_prop
  have hpr : P (ray (1/2) 0) ≠ 0 := by norm_num [P, ray]
  have heuler : ∀ᶠ w in 𝓝 (0 : ℂ),
      Complex.exp (D.series 0 w) * P (ray (1/2) w) = Z (ray (1/2) w) := by
    have hc : Continuous (ray (1/2)) := continuous_const.sub continuous_id
    have hr : ∀ᶠ w in 𝓝 (0 : ℂ), 1 < (ray (1/2) w).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp hc)).mem_nhds
        (show 1 < (ray (1/2) 0).re by norm_num [ray])
    filter_upwards [hr] with w hw
    unfold D P
    rw [series_zero, he _ hw, dedekindZetaEqExp_2 (K := ℚ) (M := M) hw,
        mul_comm, ← trivial_induced M]
    rfl
  have hi := log_identity D hp hd hpr heuler
  have atZero (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hn : F (ray (1/2) 0) ≠ 0) :
      AnalyticAt ℂ (traceAt F (1/2)) 0 :=
    ((hF.analyticAt _).deriv.div (hF.analyticAt _) hn).comp
      (show AnalyticAt ℂ (ray (1/2)) 0 from analyticAt_const.sub analyticAt_id)
  have hz : Z (ray (1/2) 0) ≠ 0 := hZ.ne_zero (by norm_num [ray])
  have ho : analyticOrderNatAt Z (1/2) = 0 := by
    by_contra hn
    exact Rational.regularized_half hZ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
  have hs := order_error_summable hd (hZ.ne_zero (by norm_num))
    (ρ := 1/2) (fun s h => right_of_location hloc s (hρ ▸ h))
  rw [ho] at hs
  refine (Complex.hasSum_re hs.hasSum).summable.congr fun n => ?_
  have hc : D.moment n = (peak n : ℂ) - coeff (traceAt Z (1/2)) n := by
    rw [← D.coeff_series, ← coeff_half_pole]
    unfold coeff
    rw [hi.iteratedDeriv_eq n, iteratedDeriv_sub (atZero P hp hpr).contDiffAt
      (atZero Z hd hz).contDiffAt, sub_div]
  change _ = peak n - (D.moment n).re
  rw [hc]
  simp

/-- 原卷 w417772 中的常数群分量可换为完全显式的几何序列。
误差系数 E 与窗长和轮廓无关。 -/
theorem background (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (hl : Location) :
    ∃ E : ℝ, ∀ (N : ℕ) (w : ℕ → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      energy N w peak ≤ primeForm (fun _ : Gal(M/ℚ) => 1) (1/2) N w + mass N w * E := by
  have hρ : (1/2 : ℂ).re = 1/2 := by norm_num
  let u := fun k => ((primeData (fun _ : Gal(M/ℚ) => 1) hρ).moment k).re
  let e := fun k => ‖peak k - u k‖
  refine ⟨∑' i, e i, fun N w hw hw' => ?_⟩
  have hm : energy N w peak ≤ energy N w (u + e) := by
    apply energy_mono hw
    intro i
    simp only [Pi.add_apply, e, Real.norm_eq_abs]
    linarith [le_abs_self (peak i - u i)]
  rw [energy_add] at hm
  have he : energy N w e ≤ mass N w * ∑' i, e i :=
    energy_le hw hw' (fun i => norm_nonneg _) (peak_error M hl).norm
  unfold primeForm
  rw [(primeForm_hasSum _ hρ N w).tsum_eq]
  exact hm.trans (add_le_add le_rfl he)

end Goldbach.Quotient.Window
end
end FileQWRational
