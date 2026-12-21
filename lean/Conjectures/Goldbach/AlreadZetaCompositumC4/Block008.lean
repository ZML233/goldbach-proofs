import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block004
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block005
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.Trace
import Conjectures.Goldbach.AlreadZetaCompositumC2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RepresentationTheory.Character
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

section FileTriangleRound
/-!
# 一个给定长度只需一个整数网格

每个端点向上舍入，所有非负价格的接触量只能增加。两项质量的增加量
分别用对数在一以上的斜率及实轴上的区间长度估计。分母取二的四倍
块数次幂后，增加的质量乘积至多为块数的两倍。
-/

noncomputable section
namespace Goldbach.Triangle.Phase.Contact
open Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {ι : Type} {m b : ℕ} {z y : ℕ → ℝ}

def Valid (m : ℕ) (z : ℕ → ℝ) :=
  ∀ b < m, z b ∈ Icc (Real.exp (-spanEnd (b+1))) (Real.exp (-spanEnd b))

def upper (m : ℕ) (z : ℕ → ℝ) (b : ℕ) : ℕ :=
  ⌈z b * (2:ℝ)^(4*m)⌉₊

theorem upper_mesh (h : Valid m z) : Mesh m (4*m) (upper m z) := by
  intro j hj
  have hg := h j hj
  have hp : 0 ≤ (2:ℝ)^(4*m) := by positivity
  have hl := Nat.ceil_mono (mul_le_mul_of_nonneg_right hg.1 hp)
  have hu := Nat.ceil_mono (mul_le_mul_of_nonneg_right hg.2 hp)
  rw [span_count (show j+1 ≤ 4*m by omega),Nat.ceil_natCast] at hl
  rw [span_count (show j ≤ 4*m by omega),Nat.ceil_natCast] at hu
  exact ⟨hl,hu⟩

theorem upper_valid (h : Valid m z) : Valid m (grid (4*m) (upper m z)) :=
  fun _ hb => grid_box (by omega) (upper_mesh h) hb

theorem upper_close (h : Valid m z) (hb : b < m) :
    z b ≤ grid (4*m) (upper m z) b ∧
    grid (4*m) (upper m z) b - z b ≤ 1/((2:ℝ)^m)^4 := by
  have hz := (Real.exp_pos _).le.trans (h b hb).1
  have hp : 0 < (2:ℝ)^(4*m) := by positivity
  rw [grid,upper,le_div_iff₀ hp]
  refine ⟨Nat.le_ceil _,?_⟩
  rw [← pow_mul,mul_comm m 4,sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',add_comm (1:ℝ)]
  exact (Nat.ceil_lt_add_one (mul_nonneg hz hp.le)).le

theorem size_le (hb : b < m) :
    height b ≤ 2^m ∧ (2:ℝ)^(b+1) ≤ 2^m := by
  exact ⟨pow_le_pow_right₀ (by norm_num) (show b/2+1 ≤ m by omega),
    pow_le_pow_right₀ (by norm_num) hb⟩

theorem coord (h : Valid m z) (hb : b < m) :
    1 ≤ (2:ℝ)^(b+1)*z b ∧ (2:ℝ)^(b+1)*z b ≤ 2 ∧
    0 ≤ z b - ((2:ℝ)^(b+1))⁻¹ ∧ z b - ((2:ℝ)^(b+1))⁻¹ ≤ 1 := by
  have hz := h b hb
  simp only [mem_Icc,exp_span] at hz
  have hp : 0 < (2:ℝ)^(b+1) := by positivity
  have hl := mul_le_mul_of_nonneg_left hz.1 hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hl
  have hu := mul_le_mul_of_nonneg_left hz.2 hp.le
  have cap : (2:ℝ)^(b+1) * ((2:ℝ)^b)⁻¹ = 2 := by
    rw [pow_succ,mul_right_comm,mul_inv_cancel₀ (by positivity : (2:ℝ)^b ≠ 0),one_mul]
  rw [cap] at hu
  refine ⟨hl,hu,sub_nonneg.mpr hz.1,?_⟩
  have h0 : ((2:ℝ)^b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact (sub_le_self _ (by positivity)).trans (hz.2.trans h0)

theorem log_step {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    Real.log b - Real.log a ≤ b-a := by
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hq := hp.trans_le hb
  rw [← Real.log_div hq.ne' hp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans
  rw [show b/a-1 = (b-a)/a by rw [sub_div,div_self hp.ne']]
  exact div_le_self (sub_nonneg.mpr hb) ha

theorem bounded_sum {f : ℕ → ℝ} (h : ∀ b < m, 0 ≤ f b ∧ f b ≤ 1) :
    0 ≤ (∑ b ∈ Finset.range m, height b * f b) ∧
      (∑ b ∈ Finset.range m, height b * f b) ≤ m * (2:ℝ)^m := by
  have hp (b : ℕ) : 0 ≤ height b := by unfold height; positivity
  refine ⟨Finset.sum_nonneg (fun b hb => mul_nonneg (hp b) (h _ (Finset.mem_range.mp hb)).1),?_⟩
  calc
    _ ≤ ∑ _b ∈ Finset.range m, (2:ℝ)^m := by
      refine Finset.sum_le_sum fun b hb => ?_
      have he := Finset.mem_range.mp hb
      exact (mul_le_of_le_one_right (hp b) (h _ he).2).trans (size_le he).1
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem bounds (h : Valid m z) :
    (0 ≤ zMass0 m z ∧ zMass0 m z ≤ m * (2:ℝ)^m) ∧
      (0 ≤ zMass1 m z ∧ zMass1 m z ≤ m * (2:ℝ)^m) := by
  refine ⟨bounded_sum (f := fun b => Real.log (2^(b+1)*z b)) ?_,
    bounded_sum (f := fun b => z b-((2:ℝ)^(b+1))⁻¹) (fun _ hb => (coord h hb).2.2)⟩
  intro b hb
  obtain ⟨hl,hu,_⟩ := coord h hb
  exact ⟨Real.log_nonneg hl,(Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hl)).trans
    (by linarith only [hu])⟩

theorem growth_sum {f g : ℕ → ℝ}
    (h : ∀ b < m, f b-g b ≤ (2:ℝ)^m*(1/((2:ℝ)^m)^4)) :
    (∑ b ∈ Finset.range m, height b * f b) - (∑ b ∈ Finset.range m, height b * g b) ≤
      (m:ℝ)/((2:ℝ)^m)^2 := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _b ∈ Finset.range m, 1/((2:ℝ)^m)^2 := by
      refine Finset.sum_le_sum fun b hb => ?_
      have he := Finset.mem_range.mp hb
      rw [← mul_sub]
      have hp : 0 ≤ height b := by unfold height; positivity
      calc
        _ ≤ (2:ℝ)^m*((2:ℝ)^m*(1/((2:ℝ)^m)^4)) :=
          (mul_le_mul_of_nonneg_left (h b he) hp).trans
            (mul_le_mul_of_nonneg_right (size_le he).1 (by positivity))
        _ = _ := by field_simp
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div]

theorem growth (hz : Valid m z) (_hy : Valid m y)
    (h : ∀ b < m, z b ≤ y b ∧ y b-z b ≤ 1/((2:ℝ)^m)^4) :
    zMass0 m y - zMass0 m z ≤ (m:ℝ)/((2:ℝ)^m)^2 ∧
    zMass1 m y - zMass1 m z ≤ (m:ℝ)/((2:ℝ)^m)^2 := by
  constructor
  · unfold zMass0
    apply growth_sum
    intro b hb
    have ha := (coord hz hb).1
    have hh := h b hb
    apply (log_step ha (mul_le_mul_of_nonneg_left hh.1 (by positivity))).trans
    rw [← mul_sub]
    exact mul_le_mul (size_le hb).2 hh.2 (sub_nonneg.mpr hh.1) (by positivity)
  · unfold zMass1
    apply growth_sum
    intro b hb
    rw [sub_sub_sub_cancel_right]
    exact (h b hb).2.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem self_le (m : ℕ) : (m:ℝ) ≤ (2:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,one_le_pow₀ (n := n) (show (1:ℝ) ≤ 2 by norm_num)]

theorem cross_growth (hz : Valid m z) (hy : Valid m y)
    (h : ∀ b < m, z b ≤ y b ∧ y b-z b ≤ 1/((2:ℝ)^m)^4) :
    zMass0 m y * zMass1 m y - zMass0 m z * zMass1 m z ≤ 2*m := by
  have h₀ := (bounds hz).1
  have h₁ := (bounds hy).2
  have inc := growth hz hy h
  have small : (m:ℝ)/((2:ℝ)^m)^2 * (m*2^m) ≤ m := by
    have hp : 0 < (2:ℝ)^m := by positivity
    rw [show (m:ℝ)/((2:ℝ)^m)^2 * (m*2^m) = m / (2:ℝ)^m * m by field_simp]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one hp).mpr (self_le m))
  have aux (p q : ℝ) (hp : p ≤ (m:ℝ)/((2:ℝ)^m)^2)
      (hq : 0 ≤ q ∧ q ≤ m * (2:ℝ)^m) : p*q ≤ m :=
    (mul_le_mul hp hq.2 hq.1 (by positivity)).trans small
  linarith only [aux _ _ inc.1 h₁,aux _ _ inc.2 h₀]

omit [Fintype G] in
theorem zValue_mono (h : ∀ b < m, z b ≤ y b) (g : G) (t : ℕ → G) (v : ℝ) :
    zValue m t z g v ≤ zValue m t y g v := by
  refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun b hb => ?_
  split
  · apply mul_le_mul_of_nonneg_left _ (by unfold height; positivity)
    exact max_le_max (sub_le_sub
      (min_le_min (h _ (Finset.mem_range.mp hb))
        (div_le_div_of_nonneg_right (h _ (Finset.mem_range.mp hd)) (Real.exp_pos _).le))
      le_rfl) le_rfl
  · exact le_rfl

def OneGrid (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) (m : ℕ) (C : ℝ) : Prop :=
  ∀ t k, Mesh m (4*m) k → zObjective s w x σ m t (grid (4*m) k) ≤ C*m

theorem of_one_grid {s : Finset ι} {w x : ι → ℝ} {σ : ι → G} {C : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : OneGrid s w x σ m C) :
    Bound s w x σ m (C+2) := by
  intro t r hr
  let z (b : ℕ) := Real.exp (-r b)
  have hz : Valid m z := by
    intro b hb
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (hr b hb).2),
      Real.exp_le_exp.mpr (neg_le_neg (hr b hb).1)⟩
  let y := grid (4*m) (upper m z)
  have h (b : ℕ) (hb : b < m) : z b ≤ y b ∧ y b-z b ≤ 1/((2:ℝ)^m)^4 := upper_close hz hb
  have hy : Valid m y := upper_valid hz
  have hinc := cross_growth hz hy h
  have hs : (∑ i ∈ s, w i * zValue m t z (σ i) (x i)) ≤
      ∑ i ∈ s, w i * zValue m t y (σ i) (x i) := by
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (zValue_mono (fun _ hb => (h _ hb).1) _ _ _) (hw i hi)
  have hn : 1 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have hu := div_le_div_of_nonneg_right hinc (zero_le_one.trans hn)
  rw [sub_div] at hu
  have ha := hu.trans (div_le_self (by positivity) hn)
  have hb : zObjective s w x σ m t y ≤ C*m := hg t _ (upper_mesh hz)
  rw [objective_z s w x σ t (z := z) (fun _ _ => rfl)]
  unfold zObjective at hb ⊢
  linarith only [hs,ha,hb]

end Goldbach.Triangle.Phase.Contact
end
end FileTriangleRound

section FileTriangleTransform
/-!
# 有符号三角权的 Laplace 恒等式

动机来自 Wenxuan Chen 的谱高度论文第 2 节。以下从实积分直接证明，
只在绝对收敛的实射线上积分。频率已经吸收到实系数里。
-/

noncomputable section

namespace Goldbach.Triangle

open Filter Topology MeasureTheory Set

/-- 从 u 处开始，以斜率一增长的折线。 -/
def ramp (u T : ℝ) : ℝ := max (T-u) 0

/-- 指数衰减的折线。 -/
def kernel (s u T : ℝ) : ℝ := Real.exp (-s*T) * ramp u T

theorem kernel_nonneg (s u T : ℝ) : 0 ≤ kernel s u T :=
  mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

private theorem primitive_limit {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Tendsto (fun x : ℝ => (x*s+(1-u*s)) * Real.exp (-s*x) / (-(s^2)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-s*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have h0 : Tendsto (fun x : ℝ => Real.exp (-s*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 s hs
  have h := ((h1.mul_const s).add (h0.const_mul (1-u*s))).div_const (-(s^2))
  simp only [zero_mul, mul_zero, zero_add, zero_div] at h
  exact h.congr' (Eventually.of_forall fun x => by dsimp; ring)

/-- 在非负半轴的单个折线积分，无需引入复对数的分支。 -/
theorem kernel_eval {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    IntegrableOn (kernel s u) (Ici 0) ∧
      (∫ T in Ici (0:ℝ), kernel s u T) = Real.exp (-s*u) / s^2 := by
  let g := fun x : ℝ => (x*s+(1-u*s)) * Real.exp (-s*x) / (-(s^2))
  let f := fun x : ℝ => Real.exp (-s*x) * (x-u)
  have der : ∀ x ∈ Ici u, HasDerivAt g (f x) x := by
    intro x _
    have a := ((hasDerivAt_id' x).mul_const s).add_const (1-u*s)
    have b := ((hasDerivAt_id' x).const_mul (-s)).exp
    convert (a.mul b).div_const (-(s^2)) using 1
    unfold f
    field_simp
    ring
  have pos : ∀ x ∈ Ioi u, 0 ≤ f x := fun x hx =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (le_of_lt hx))
  have limit : Tendsto g atTop (𝓝 0) := primitive_limit hs u
  have hg := integrableOn_Ioi_deriv_of_nonneg' der pos limit
  have val := integral_Ioi_of_hasDerivAt_of_nonneg' der pos limit
  have e : kernel s u = (Ioi u).indicator f := by
    funext T
    by_cases h : u < T
    · rw [indicator_of_mem (mem_Ioi.mpr h)]
      simp [kernel, ramp, f, max_eq_left (sub_nonneg.mpr h.le)]
    · rw [indicator_of_notMem (mt mem_Ioi.mp h)]
      simp [kernel, ramp, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have sub : Ioi u ⊆ Ici (0:ℝ) := fun _ h => hu.trans (le_of_lt h)
  rw [e, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr sub, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr sub]
  refine ⟨hg, val.trans ?_⟩
  dsimp [g]
  ring

variable {ι : Type*}

/-- 三角窗，只要长度在有界区间内局部有限就是有限和。 -/
def window (u b : ι → ℝ) (T : ℝ) : ℝ := ∑' i, b i * ramp (u i) T

theorem window_finite (u b : ι → ℝ) (T : ℝ) (h : {i | u i ≤ T}.Finite) :
    window u b T = ∑ i ∈ h.toFinset, b i * (T-u i) := by
  classical
  unfold window
  rw [tsum_eq_sum (s := h.toFinset)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hu : u i ≤ T := h.mem_toFinset.mp hi
    rw [ramp, max_eq_left (sub_nonneg.mpr hu)]
  · intro i hi
    have hn : ¬ u i ≤ T := fun he => hi (h.mem_toFinset.mpr he)
    simp [ramp, max_eq_right (sub_nonpos.mpr (lt_of_not_ge hn).le)]

private theorem term_estimate (s a u T b : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    ‖b * kernel s u T‖ ≤ |b| * Real.exp (-a*u) * kernel (s-a) 0 T := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernel_nonneg s u T)]
  by_cases h : u ≤ T
  · have ht : 0 ≤ T := hu.trans h
    simp only [kernel, ramp, sub_zero, max_eq_left ht, max_eq_left (sub_nonneg.mpr h)]
    calc
      _ ≤ |b| * ((Real.exp (-a*u) * Real.exp (-(s-a)*T)) * T) := by
        gcongr
        · rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
        · exact sub_le_self _ hu
      _ = _ := by ring
  · rw [show kernel s u T = 0 by
          simp [kernel, ramp, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))], mul_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (kernel_nonneg _ _ _)

variable [Countable ι]

private theorem discounted (u b : ι → ℝ) (hu : ∀ i, 0 ≤ u i) {a s : ℝ}
    (ha : 0 ≤ a) (hs : a < s)
    (h : Summable (fun i => |b i| * Real.exp (-a*u i))) :
    IntegrableOn (fun T => ∑' i, b i * kernel s (u i) T) (Ici 0) := by
  have m : Measurable (fun T => ∑' i, b i * kernel s (u i) T) := by
    refine Measurable.tsum (f := fun i T => b i * kernel s (u i) T) ?_
    intro i
    unfold kernel ramp
    fun_prop
  have k := (kernel_eval (sub_pos.mpr hs) (le_refl (0:ℝ))).1
  apply Integrable.mono' (k.const_mul (∑' i, |b i| * Real.exp (-a*u i))) m.aestronglyMeasurable
  exact Eventually.of_forall fun T =>
    tsum_of_norm_bounded (h.hasSum.mul_right (kernel (s-a) 0 T))
      (fun i => term_estimate s a (u i) T (b i) ha (hu i))

/-- 有符号三角和的实变换公式。大参数上的两个绝对可和界即可。 -/
theorem window_transform (u b : ι → ℝ) (hu : ∀ i, 0 ≤ u i) {a s : ℝ}
    (ha : 0 ≤ a) (hs : a < s)
    (h : Summable (fun i => |b i| * Real.exp (-a*u i)))
    (hsum : Summable (fun i => |b i| * Real.exp (-s*u i))) :
    IntegrableOn (fun T => Real.exp (-s*T) * window u b T) (Ici 0) ∧
    (∫ T in Ici (0:ℝ), Real.exp (-s*T) * window u b T) =
      (∑' i, b i * Real.exp (-s*u i)) / s^2 := by
  have hs0 := ha.trans_lt hs
  have eq : (fun T => Real.exp (-s*T) * window u b T) =
      (fun T => ∑' i, b i * kernel s (u i) T) := by
    funext T
    unfold window
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by unfold kernel; ring
  rw [eq]
  refine ⟨discounted u b hu ha hs h, ?_⟩
  let F := fun i T => b i * kernel s (u i) T
  let μ := volume.restrict (Ici (0:ℝ))
  have hf : ∀ i, Integrable (F i) μ := fun i => (kernel_eval hs0 (hu i)).1.const_mul (b i)
  have hnorm : Summable fun i => ∫ T, ‖F i T‖ ∂μ := by
    refine (hsum.mul_right (s^2)⁻¹).congr ?_
    intro i
    have he : (fun T => ‖F i T‖) = (fun T => |b i| * kernel s (u i) T) := by
      funext T
      change ‖b i * kernel s (u i) T‖ = _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernel_nonneg s (u i) T)]
    rw [he, integral_const_mul]
    unfold μ
    rw [(kernel_eval hs0 (hu i)).2]
    ring
  rw [← integral_tsum_of_summable_integral_norm hf hnorm, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  dsimp [F, μ]
  rw [integral_const_mul, (kernel_eval hs0 (hu i)).2]
  ring

/-- 线性上界产生的非负余量具有可直接用于零阶比较的变换。 -/
theorem slack_transform (u b : ι → ℝ) (hu : ∀ i, 0 ≤ u i) {a s : ℝ}
    (ha : 0 ≤ a) (hs : a < s)
    (h : Summable (fun i => |b i| * Real.exp (-a*u i)))
    (hsum : Summable (fun i => |b i| * Real.exp (-s*u i))) (C : ℝ) :
    IntegrableOn (fun T => Real.exp (-s*T) * (C*T - window u b T)) (Ici 0) ∧
    (∫ T in Ici (0:ℝ), Real.exp (-s*T) * (C*T - window u b T)) =
      (C - ∑' i, b i * Real.exp (-s*u i)) / s^2 := by
  obtain ⟨hwin, he⟩ := window_transform u b hu ha hs h hsum
  obtain ⟨hker, hr⟩ := kernel_eval (ha.trans_lt hs) (le_refl (0:ℝ))
  have eq : EqOn (fun T => Real.exp (-s*T) * (C*T - window u b T))
      (fun T => C * kernel s 0 T - Real.exp (-s*T) * window u b T) (Ici 0) := by
    intro T hT
    have ht : 0 ≤ T := hT
    simp only [kernel, ramp, sub_zero, max_eq_left ht]
    ring
  rw [integrableOn_congr_fun eq measurableSet_Ici, setIntegral_congr_fun measurableSet_Ici eq]
  refine ⟨(hker.const_mul C).sub hwin, ?_⟩
  rw [integral_sub (hker.const_mul C) hwin, integral_const_mul, hr, he, mul_zero, Real.exp_zero]
  ring

/-- 只需一个绝对收敛的起始点。 -/
theorem slack_from_one (u b : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (h : Summable (fun i => |b i| * Real.exp (-u i))) (C s : ℝ) (hs : 1 < s) :
    IntegrableOn (fun T => Real.exp (-s*T) * (C*T - window u b T)) (Ici 0) ∧
    (∫ T in Ici (0:ℝ), Real.exp (-s*T) * (C*T - window u b T)) =
      (C - ∑' i, b i * Real.exp (-s*u i)) / s^2 := by
  have hi : Summable (fun i => |b i| * Real.exp (-1*u i)) := by simpa only [neg_one_mul] using h
  refine slack_transform u b hu zero_le_one hs hi ?_ C
  refine Summable.of_nonneg_of_le ?_ ?_ h
  · exact fun i => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  intro i
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (hu i)])

end Goldbach.Triangle
end
end FileTriangleTransform

section FileLiuLaplace
/-!
# 非负密度的 Laplace 变换在全纯延拓之后仍有非负实部

只在实际收敛的实射线上取积分。令 w = −s，对 w 作向后差分，
密度只会乘上一个取值在 [0,1] 的函数。在圆心反复应用差分，
便可确定任意阶导数的实部符号，无需在积分号下求导。
-/

noncomputable section
namespace Goldbach.Liu

open Filter Topology MeasureTheory

/-- 在实轴 s > a 处，H 的实部是 G 的 Laplace 积分。 -/
def OnRay (a : ℝ) (G : ℝ → ℝ) (H : ℂ → ℂ) : Prop :=
  ∀ s : ℝ, a < s →
    IntegrableOn (fun x => Real.exp (-s * x) * G x) (Set.Ici 0) ∧
    (H s).re = ∫ x in Set.Ici (0 : ℝ), Real.exp (-s * x) * G x

private def LeftData (b : ℝ) (G : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ x, 0 ≤ x → 0 ≤ G x) ∧ ∀ t : ℝ, t < b →
    IntegrableOn (fun x => Real.exp (t*x) * G x) (Set.Ici 0) ∧
    (f t).re = ∫ x in Set.Ici (0 : ℝ), Real.exp (t*x) * G x

private theorem backward {b : ℝ} {G : ℝ → ℝ} {f : ℂ → ℂ} (h : LeftData b G f)
    {u : ℝ} (hu : u < 0) :
    LeftData b (fun x => (1-Real.exp (u*x))*G x) (f - fun w => f (w+u)) := by
  constructor
  · intro x hx
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hu.le hx))) (h.1 x hx)
  intro t ht
  obtain ⟨hi,he⟩ := h.2 t ht
  obtain ⟨hj,hj'⟩ := h.2 (t+u) (by linarith)
  have e : (fun x => Real.exp (t*x) * ((1-Real.exp (u*x))*G x)) =
      (fun x => Real.exp (t*x) * G x) - (fun x => Real.exp ((t+u)*x) * G x) := by
    funext x
    rw [Pi.sub_apply, add_mul t u, Real.exp_add]
    ring
  rw [e, Pi.sub_apply, Complex.sub_re, ← Complex.ofReal_add, he, hj']
  exact ⟨hi.sub hj, (integral_sub hi hj).symm⟩

private theorem analytic_iterate {f : ℂ → ℂ} {w : ℂ} (h : AnalyticAt ℂ f w) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) w := by
  induction n with
  | zero => rwa [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- 左差商实部非负，故复导数实部非负。 -/
private theorem left_slope {f : ℂ → ℂ} {w : ℂ} (hd : DifferentiableAt ℂ f w)
    (h : ∀ u : ℝ, u < 0 → 0 ≤ (f w - f (w+u)).re) : 0 ≤ (deriv f w).re := by
  have hr : Tendsto (fun u : ℝ => u) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.ofReal, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact show (u : ℂ) ≠ 0 by exact_mod_cast (show u < 0 from hu).ne
  have hs := Complex.continuous_re.continuousAt.tendsto.comp
    (hd.hasDerivAt.tendsto_slope_zero.comp hc)
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u < 0 := hu
  have hx := h u hu'
  change 0 ≤ ((u : ℂ)⁻¹ • (f (w+u) - f w)).re
  rw [smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [Complex.sub_re] at hx ⊢
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu'.le)
    (sub_nonpos.mpr (sub_nonneg.mp hx))

private theorem all_orders {b : ℝ} {G : ℝ → ℝ} {f : ℂ → ℂ} {t : ℝ}
    (ht : t < b) (ht0 : t < 0)
    (ha : AnalyticOnNhd ℂ f {w | w.re < 0}) (h : LeftData b G f) (n : ℕ) :
    0 ≤ (iteratedDeriv n f t).re := by
  induction n generalizing f G with
  | zero =>
    rw [iteratedDeriv_zero, (h.2 t ht).2]
    exact setIntegral_nonneg measurableSet_Ici
      (fun x hx => mul_nonneg (Real.exp_pos _).le (h.1 x hx))
  | succ n ih =>
    have hf : AnalyticAt ℂ f (t : ℂ) := ha _ (by simpa using ht0)
    rw [iteratedDeriv_succ]
    apply left_slope (analytic_iterate hf n).differentiableAt
    intro u hu
    have hd : AnalyticOnNhd ℂ (fun w => f (w+u)) {w | w.re < 0} := by
      intro w hw
      have hw' : w.re < 0 := hw
      have ha' : AnalyticAt ℂ f (w+u) := by
        apply ha
        change (w+(u:ℂ)).re < 0
        rw [Complex.add_re, Complex.ofReal_re]
        linarith
      exact ha'.comp (f := fun z : ℂ => z+u) (x := w) (analyticAt_id.add analyticAt_const)
    have key := ih (ha.sub hd) (backward h hu)
    have hshift := hd (t : ℂ) (by simpa using ht0)
    rw [iteratedDeriv_sub hf.contDiffAt hshift.contDiffAt, iteratedDeriv_comp_add_const] at key
    exact key

/-- 不假设小正参数的 Laplace 积分存在，也不用正实轴以外的积分公式。
适用于有虚部的延拓，只匹配实部即可。 -/
theorem laplace_nonneg {a : ℝ} {G : ℝ → ℝ} {H : ℂ → ℂ}
    (hG : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hH : DifferentiableOn ℂ H {z | 0 < z.re}) (he : OnRay a G H)
    (s : ℝ) (hs : 0 < s) : 0 ≤ (H s).re := by
  let c := max a s + 1
  have hca : a < c := by unfold c; linarith [le_max_left a s]
  have hcs : s < c := by unfold c; linarith [le_max_right a s]
  let f := fun w : ℂ => H (-w)
  have ha : AnalyticOnNhd ℂ f {w | w.re < 0} := by
    intro w hw
    have hh := hH.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    have hw' : w.re < 0 := hw
    exact (hh (-w) (by simpa using hw')).comp analyticAt_id.neg
  have hd : LeftData (-a) G f := by
    refine ⟨hG, fun t ht => ?_⟩
    simpa only [f, Complex.ofReal_neg, neg_neg] using he (-t) (by linarith)
  have hcoeff (n : ℕ) : 0 ≤ (iteratedDeriv n f (-c : ℝ)).re :=
    all_orders (by linarith : -c < -a) (by linarith) ha hd n
  have hball : DifferentiableOn ℂ f (Metric.ball ((-c : ℝ) : ℂ) c) := by
    intro w hw
    have hd' : ‖w - ((-c : ℝ) : ℂ)‖ < c := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hlt := (Complex.re_le_norm _).trans_lt hd'
    rw [Complex.sub_re, Complex.ofReal_re] at hlt
    exact (ha w (by change w.re < 0; linarith)).differentiableAt.differentiableWithinAt
  have hmem : ((-s : ℝ) : ℂ) ∈ Metric.ball ((-c : ℝ) : ℂ) c := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : 0 < -s - -c)]
    linarith
  have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hball hmem)
  have hpos : 0 ≤ (f ((-s : ℝ) : ℂ)).re := by
    apply hasSum_le _ hasSum_zero ht
    intro n
    rw [smul_eq_mul, smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      show (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) by simp,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (by linarith) _) (hcoeff n))
  simpa only [f, Complex.ofReal_neg, neg_neg] using hpos

end Goldbach.Liu
end
end FileLiuLaplace

section FileC4Abel
/-!
# 从单个对数导数的系数上界排除负阶

把收敛域中的展开点移至 0，待测点移至 1。
只对分子、分母各自要求整性。先交叉相乘做解析延拓，再从左逼近 1。
实部上界中的 1/2 利用阶数的整数性，几何误差允许任意有限个初始项。
-/

noncomputable section
namespace Goldbach.C4.Abel

open Complex Filter Topology

/-- 普通幂级数系数。 -/
def coeff (H : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0

/-- 不要求负方向的小量界。系数有界，且实部最终小于等于半个单位即足够。 -/
def Control (H : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coeff H n‖ ≤ C ∧
    (coeff H n).re ≤ 1/2 + C * (1/2)^n

theorem Control.congr {H J : ℂ → ℂ} (h : Control H) (e : H =ᶠ[𝓝 0] J) :
    Control J := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun n => ?_⟩
  have he : coeff H n = coeff J n := by rw [coeff, coeff, e.iteratedDeriv_eq n]
  rw [← he]
  exact hb n

private def series (H : ℂ → ℂ) (w : ℂ) := ∑' n : ℕ, coeff H n * w^n

private theorem series_local {H : ℂ → ℂ} (h : AnalyticAt ℂ H 0) :
    series H =ᶠ[𝓝 0] H := by
  obtain ⟨r, hr, hd⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  have ht : DifferentiableOn ℂ H (Metric.ball 0 r) :=
    fun w hw => (hd hw).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  have he := (Complex.hasSum_taylorSeries_on_ball ht hw).tsum_eq
  unfold series
  refine Eq.trans (tsum_congr ?_) he
  intro n
  simp only [coeff, smul_eq_mul, sub_zero]
  ring

private theorem series_analytic {H : ℂ → ℂ} (h : Control H) :
    AnalyticOnNhd ℂ (series H) (Metric.ball 0 1) := by
  obtain ⟨C,hC,hb⟩ := h
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
  obtain ⟨r,hr,hr'⟩ := exists_between hw'
  have hsum := (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) hr').mul_left C
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ => coeff H n * t^n) (Metric.ball 0 r) := by
    intro n
    fun_prop
  have ha := Complex.differentiableOn_tsum_of_summable_norm hsum hd Metric.isOpen_ball (by
    intro n t ht
    have ht' : ‖t‖ < r := by simpa [Metric.mem_ball] using ht
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hb n).1 (pow_le_pow_left₀ (norm_nonneg _) ht'.le n) (by positivity) hC)
  exact ha.analyticOnNhd Metric.isOpen_ball w (by simpa [Metric.mem_ball] using hr)

private theorem series_upper {H : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖coeff H n‖ ≤ C ∧ (coeff H n).re ≤ 1/2 + C * (1/2)^n)
    {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    (1-t) * (series H t).re ≤ 1/2 + (1-t) * (2*C) := by
  have hs : Summable (fun n : ℕ => coeff H n * (t : ℂ)^n) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one ht hu).mul_left C)
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hb n).1 (pow_nonneg ht _)
  have hh := ((hasSum_geometric_of_lt_one ht hu).mul_left (1/2 : ℝ)).add
    ((hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left C)
  have hle : (series H t).re ≤ (1/2) * (1-t)⁻¹ + C * (1-1/2)⁻¹ := by
    apply hasSum_le _ (Complex.hasSum_re hs.hasSum) hh
    intro n
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    calc
      _ ≤ (1/2 + C * (1/2)^n) * t^n :=
        mul_le_mul_of_nonneg_right (hb n).2 (pow_nonneg ht n)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht hu.le))
  have hp := sub_pos.mpr hu
  apply (mul_le_mul_of_nonneg_left hle hp.le).trans
  rw [mul_add, mul_left_comm (1-t), mul_inv_cancel₀ hp.ne']
  norm_num
  linarith

/-- 在零点的去心邻域中，对数导数乘以局部参数趋于重数。 -/
theorem residue {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hfin : analyticOrderAt f x ≠ ⊤) :
    (∀ᶠ w in 𝓝[≠] x, f w ≠ 0) ∧
    Tendsto (fun w => (w-x) * logDeriv f w) (𝓝[≠] x) (𝓝 (analyticOrderNatAt f x : ℂ)) := by
  obtain ⟨g,hg,hg0,e⟩ := hf.analyticOrderAt_ne_top.mp hfin
  let n := analyticOrderNatAt f x
  have ee : f =ᶠ[𝓝 x] ((fun w => (w-x)^n) * g) := by
    simpa only [n, Pi.mul_def, smul_eq_mul] using e
  have hne := hg.continuousAt.eventually_ne hg0
  constructor
  · filter_upwards [self_mem_nhdsWithin, ee.filter_mono nhdsWithin_le_nhds,
      hne.filter_mono nhdsWithin_le_nhds] with w hw h hwg
    rw [h, Pi.mul_apply]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hw)) hwg
  have hcont : ContinuousAt (logDeriv g) x := hg.deriv.continuousAt.div hg.continuousAt hg0
  have haux : Tendsto (fun w => (n : ℂ) + (w-x) * logDeriv g w) (𝓝[≠] x) (𝓝 (n : ℂ)) := by
    have h : ContinuousAt (fun w => (n : ℂ) + (w-x) * logDeriv g w) x :=
      (continuousAt_const (y := (n : ℂ))).add
        ((continuousAt_id.sub (continuousAt_const (y := x))).mul hcont)
    have hc : ContinuousWithinAt (fun w => (n : ℂ) + (w-x) * logDeriv g w) {x}ᶜ x :=
      h.continuousWithinAt
    simpa using hc.tendsto
  apply haux.congr'
  filter_upwards [self_mem_nhdsWithin, (logDeriv_congr_nhds ee).filter_mono nhdsWithin_le_nhds,
    hne.filter_mono nhdsWithin_le_nhds, hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with w hw h hwg hga
  have hn : w-x ≠ 0 := sub_ne_zero.mpr hw
  have hd : HasDerivAt (fun y : ℂ => y-x) 1 w := (hasDerivAt_id' w).sub_const x
  rw [h, logDeriv_mul (f := fun y : ℂ => (y-x)^n) (g := g) w
      (pow_ne_zero n hn) hwg (hd.differentiableAt.pow n) hga.differentiableAt,
    logDeriv_fun_pow (f := fun y : ℂ => y-x) hd.differentiableAt,
    logDeriv_apply (fun y => y-x), hd.deriv, mul_add, mul_left_comm (w-x) (n : ℂ),
    div_eq_mul_inv, one_mul, mul_inv_cancel₀ hn, mul_one]

private theorem agree {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (h : Control (logDeriv f - logDeriv g))
    {w : ℂ} (hw : ‖w‖ < 1) (hfw : f w ≠ 0) (hgw : g w ≠ 0) :
    series (logDeriv f - logDeriv g) w = logDeriv f w - logDeriv g w := by
  let H := logDeriv f - logDeriv g
  have hH : AnalyticAt ℂ H 0 :=
    ((hf.analyticAt 0).deriv.div (hf.analyticAt 0) hf0).sub
      ((hg.analyticAt 0).deriv.div (hg.analyticAt 0) hg0)
  have h₁ : AnalyticOnNhd ℂ (series H * (f * g)) (Metric.ball 0 1) :=
    (series_analytic h).mul (fun t _ => (hf.analyticAt t).mul (hg.analyticAt t))
  have h₂ : AnalyticOnNhd ℂ (deriv f * g - deriv g * f) (Metric.ball 0 1) :=
    fun t _ => ((hf.analyticAt t).deriv.mul (hg.analyticAt t)).sub
      ((hg.analyticAt t).deriv.mul (hf.analyticAt t))
  have hloc : series H * (f*g) =ᶠ[𝓝 0] deriv f * g - deriv g * f := by
    filter_upwards [series_local hH, (hf 0).continuousAt.eventually_ne hf0,
      (hg 0).continuousAt.eventually_ne hg0] with t ht hft hgt
    simp only [Pi.mul_apply, Pi.sub_apply, ht, H, logDeriv_apply]
    field_simp
  have eq := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self zero_lt_one) hloc (show w ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball] using hw)
  apply mul_right_cancel₀ (mul_ne_zero hfw hgw)
  change series H w * _ = _
  rw [show series H w * (f w * g w) = deriv f w * g w - deriv g w * f w from eq,
    logDeriv_apply, logDeriv_apply]
  field_simp

private theorem finite_at_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : f 0 ≠ 0) :
    analyticOrderAt f 1 ≠ ⊤ := by
  intro htop
  have hA : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  exact hn (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 1) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 0))

/-- 若分母的阶更高，沿半径的 Abel 均值至少趋于一，与半单位上界矛盾。 -/
theorem order_of_control {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (h : Control (logDeriv f - logDeriv g)) :
    analyticOrderNatAt g 1 ≤ analyticOrderNatAt f 1 := by
  obtain ⟨fnz,fr⟩ := residue (hf.analyticAt 1) (finite_at_one hf hf0)
  obtain ⟨gnz,gr⟩ := residue (hg.analyticAt 1) (finite_at_one hg hg0)
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.ofReal, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact show (x : ℂ) ≠ 1 by exact_mod_cast hx.2.ne
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp ((gr.sub fr).comp hc)
  obtain ⟨C,hC,hb⟩ := h
  have hup : Tendsto (fun x : ℝ => 1/2 + (1-x)*(2*C)) (𝓝[<] (1 : ℝ)) (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul (tendsto_const_nhds (x := 2*C)))
  have key : ((analyticOrderNatAt g 1 : ℂ) - (analyticOrderNatAt f 1 : ℂ)).re ≤ 1/2 := by
    apply le_of_tendsto_of_tendsto hlim hup
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
      hc.eventually fnz, hc.eventually gnz] with x hx hx₁ hx₂
    have hx' : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    have hu := series_upper hC hb hx.1.le hx.2
    rw [agree hf hg hf0 hg0 ⟨C,hC,hb⟩ hx' hx₁ hx₂] at hu
    change (((x : ℂ)-1)*logDeriv g x - ((x : ℂ)-1)*logDeriv f x).re ≤ _
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.one_re,
      Complex.sub_im, Complex.ofReal_im, Complex.one_im] at hu ⊢
    linarith
  rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re] at key
  by_contra! hlt
  have hl : (analyticOrderNatAt f 1 : ℝ) + 1 ≤ (analyticOrderNatAt g 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  linarith

end Goldbach.C4.Abel
end
end FileC4Abel

section FileTriangleSign
/-!
# 三角权对离散谱的零阶判据

只沿大于一的实轴匹配级数。每个边界点、每个固定的虚部可有自己的常数。
在小正实数处只用全纯延拓后的不等式，无需在那里对素数级数换序。
-/

noncomputable section
namespace Goldbach.Triangle

open Filter Topology MeasureTheory

variable {ι : Type*}

/-- 离散实系数只需一个绝对收敛点和有界区间局部有限性。 -/
structure Spectrum (ι : Type*) where
  u : ι → ℝ
  b : ι → ℝ
  pos : ∀ i, 0 ≤ u i
  finite : ∀ T : ℝ, {i | u i ≤ T}.Finite
  mass : Summable fun i => |b i| * Real.exp (-u i)

/-- 这条输入只涉及有限和。 -/
def LinearBound (S : Spectrum ι) : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T →
    (∑ i ∈ (S.finite T).toFinset, S.b i * (T-S.u i)) ≤ C*T

/-- 在绝对收敛的开射线上与负的对数导数匹配。 -/
def Matches (S : Spectrum ι) (Q : ℂ → ℂ) : Prop :=
  ∀ s : ℝ, 1 < s →
    (Q s).re = ∑' i, S.b i * Real.exp (-s*S.u i)

/-- 局部有限性本身已经保证指标集可数。 -/
theorem countable_index (S : Spectrum ι) : Countable ι := by
  have h : (Set.univ : Set ι) = ⋃ n : ℕ, {i | S.u i ≤ (n : ℝ)} := by
    ext i
    obtain ⟨n,hn⟩ := exists_nat_gt (S.u i)
    exact iff_of_true (Set.mem_univ _) (Set.mem_iUnion.mpr ⟨n,hn.le⟩)
  apply Set.countable_univ_iff.mp
  rw [h]
  exact Set.countable_iUnion fun n => (S.finite n).countable

/-- 大实部的有限三角和上界传到每一个正实点。 -/
theorem right_bound (S : Spectrum ι) {Q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ Q {w | 0 < w.re})
    (hid : Matches S Q) (hb : LinearBound S) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → (Q s).re ≤ C := by
  let := countable_index S
  obtain ⟨C,hC⟩ := hb
  let H : ℂ → ℂ := fun w => ((C : ℂ) - Q w) / w^2
  let G : ℝ → ℝ := fun T => C*T - window S.u S.b T
  have pos : ∀ T : ℝ, 0 ≤ T → 0 ≤ G T := by
    intro T hT
    apply sub_nonneg.mpr
    rw [window_finite _ _ _ (S.finite T)]
    exact hC T hT
  have hd : DifferentiableOn ℂ H {w | 0 < w.re} := by
    refine ((differentiableOn_const (C : ℂ)).sub hq).div (differentiableOn_id.pow 2) ?_
    intro w hw
    exact pow_ne_zero _ (show w ≠ 0 by rintro rfl; simp at hw)
  have realpart (x : ℝ) : (H x).re = (C - (Q x).re) / x^2 := by
    unfold H
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
  have ray : Liu.OnRay 1 G H := by
    intro x hx
    obtain ⟨hi,he⟩ := slack_from_one S.u S.b S.pos S.mass C x hx
    refine ⟨hi, ?_⟩
    unfold G
    rw [realpart, hid x hx, he]
  refine ⟨C, fun s hs => ?_⟩
  have h := Liu.laplace_nonneg pos hd ray s hs
  rw [realpart] at h
  have h' := (le_div_iff₀ (pow_pos hs 2)).mp h
  rw [zero_mul] at h'
  exact sub_nonneg.mp h'

/-- 分子为 N，分母为 D。差的顺序来自负的对数导数。 -/
def signal (N D : ℂ → ℂ) (z w : ℂ) : ℂ :=
  logDeriv D (z+w) - logDeriv N (z+w)

def Clear (f : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, 1/2 < w.re → f w ≠ 0

private theorem right_log {z : ℂ} (hz : z.re = 1/2) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : Clear f) :
    DifferentiableOn ℂ (fun w => logDeriv f (z+w)) {w | 0 < w.re} := by
  intro w hw
  have ne := hn (z+w) (by
    rw [Complex.add_re, hz]
    exact lt_add_of_pos_right _ (show 0 < w.re from hw))
  have h : AnalyticAt ℂ (logDeriv f) (z+w) :=
    (hf.analyticAt _).deriv.div (hf.analyticAt _) ne
  have hd : DifferentiableAt ℂ (fun v : ℂ => z+v) w :=
    (differentiableAt_const z).add differentiableAt_id
  exact (h.differentiableAt.comp (f := fun v : ℂ => z+v) w hd).differentiableWithinAt

private theorem radial {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : Clear f) (z : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ) * logDeriv f (z+t)) (𝓝[>] (0:ℝ))
      (𝓝 (analyticOrderNatAt f z : ℂ)) := by
  have hfin := Quotient.finite_order hf (hn 2 (by norm_num)) z
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => z+(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_const_nhds (x := z)).add ht.ofReal, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have he : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht').ne'
    exact show z + (t:ℂ) ≠ z by simpa using he
  simpa only [Function.comp_def, add_sub_cancel_left] using
    (C4.Abel.residue (hf.analyticAt z) hfin).2.comp hc

/-- 在目标点排除分母有更高的零阶。无需先验证零点简单性。 -/
theorem order_of_linear_bound (S : Spectrum ι) {z : ℂ} (hz : z.re = 1/2)
    {N D : ℂ → ℂ} (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (nN : Clear N) (nD : Clear D) (hm : Matches S (signal N D z)) (hb : LinearBound S) :
    analyticOrderNatAt D z ≤ analyticOrderNatAt N z := by
  have hd : DifferentiableOn ℂ (signal N D z) {w | 0 < w.re} :=
    (right_log hz hD nD).sub (right_log hz hN nN)
  obtain ⟨C,hC⟩ := right_bound S hd hm hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (radial hD nD z).sub (radial hN nN z)
  have h : ((analyticOrderNatAt D z : ℂ) - (analyticOrderNatAt N z : ℂ)).re ≤ 0 * C := by
    refine le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp lim)
      (ht.mul_const C) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hp : 0 < t := ht'
    change ((t : ℂ) * logDeriv D (z+t) - (t : ℂ) * logDeriv N (z+t)).re ≤ t*C
    rw [← mul_sub, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hC t hp) hp.le
  rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re, zero_mul] at h
  exact_mod_cast sub_nonpos.mp h

end Goldbach.Triangle
end
end FileTriangleSign

section FileTriangleEuler
/-!
# 三角权的算术系数

在有理数的素理想及其正整数幂上使用已经核对的 C3 局部平均。
对每个大参数分别取泰勒中心。只在绝对收敛域微分，
临界线上的系数仅出现在有限窗口中。
-/

noncomputable section
namespace Goldbach.Triangle

open NumberField Filter Topology ArtinLSeries
open Goldbach.Quotient.Window
open ArtinLSeries.GalIsDedekindDomainTheory

variable {M : Type} [Field M] [NumberField M]

/-- 编号从零起，权重中的对数长度抵消欧拉对数的幂次分母。 -/
def weight (χ : Gal(M/ℚ) → ℂ) (z : ℂ) (i : PrimeIndex) : ℝ :=
  (idealAbsNorm_4 χ z i * (length i : ℂ)).re

/-- 允许把原素理想矩的中心向右移。 -/
def wide (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) : Data PrimeIndex where
  a := idealAbsNorm_4 χ (ρ+1)
  t := length
  pos := length_nonneg
  mass := by
    have hr : 1 < (ray ρ (1/4)).re := by
      norm_num [ray]
      linarith
    refine (summableInProof χ hr).norm.congr ?_
    intro i
    have hw : ((1/4 : ℂ) * (length i : ℂ)).re = length i / 4 := by
      simp
      <;> ring
    rw [prime_shift, norm_mul, Complex.norm_exp, hw]

private theorem exponent (χ : Gal(M/ℚ) → ℂ) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (w : ℂ) :
    (wide χ hρ).series 0 w = artinLSeries_6 χ (ray ρ w) := by
  unfold Data.series artinLSeries_6
  refine tsum_congr fun i => ?_
  rw [prime_shift]
  simp [Data.term, wide]

private theorem move (χ : Gal(M/ℚ) → ℂ) (z : ℂ) (s : ℝ)
    (h : 1/2 ≤ (z+(s:ℂ)-1).re) (i : PrimeIndex) :
    ((wide χ h).term 1 i 0).re = weight χ z i * Real.exp (-s*length i) := by
  have e := prime_shift χ (z-1) (-(s:ℂ)) i
  rw [ray, sub_add_cancel, sub_neg_eq_add] at e
  have r : idealAbsNorm_4 χ (z+s) i * (length i : ℂ) =
      idealAbsNorm_4 χ z i * (length i : ℂ) * (Real.exp (-s*length i) : ℂ) := by
    rw [e, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  simp only [Data.term, wide, pow_one, zero_mul, Complex.exp_zero, mul_one, sub_add_cancel,
    r, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, weight]

/-- 真实离散谱。衰减一单位后的总质量绝对收敛。 -/
def primes (χ : Gal(M/ℚ) → ℂ) {z : ℂ} (hz : z.re = 1/2) : Spectrum PrimeIndex where
  u := length
  b := weight χ z
  pos := length_nonneg
  finite := finite_length
  mass := by
    have h : 1/2 ≤ (z+((1:ℝ):ℂ)-1).re := by simp [hz]
    have h' := (Complex.hasSum_re ((wide χ h).summable_zero 1).hasSum).summable.abs
    refine h'.congr ?_
    intro i
    rw [move χ z 1 h i, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]

/-- 无须假定临界线上的级数有意义。右侧欧拉积等式已经足够。 -/
theorem matches_of_euler (χ : Gal(M/ℚ) → ℂ) {z : ℂ} (hz : z.re = 1/2)
    {N D : ℂ → ℂ} (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) (nD : Clear D)
    (he : ∀ v : ℂ, 1 < v.re → Complex.exp (artinLSeries_6 χ v) * D v = N v) :
    Matches (primes χ hz) (signal N D z) := by
  intro s hs
  let ρ := z + (s:ℂ) - 1
  have hp : 1/2 ≤ ρ.re := by
    simp only [ρ, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re]
    linarith
  have hc : Continuous (fun w => (ray ρ w).re) :=
    Complex.continuous_re.comp (show Continuous (ray ρ) from continuous_const.sub continuous_id)
  have h0 : 1 < (ray ρ 0).re := by
    simp only [ray, sub_zero, Complex.add_re, Complex.one_re]
    linarith
  have loc : ∀ᶠ w in 𝓝 (0:ℂ), 1 < (ray ρ w).re :=
    hc.continuousAt.eventually (lt_mem_nhds h0)
  have ident : ∀ᶠ w in 𝓝 (0:ℂ), Complex.exp ((wide χ hp).series 0 w) * D (ray ρ w) =
      N (ray ρ w) := by
    filter_upwards [loc] with w hw
    rw [exponent]
    exact he _ hw
  have hval := (log_identity (wide χ hp) hD hN (nD _ (by linarith : 1/2 < (ray ρ 0).re))
    ident).eq_of_nhds
  have eq : (wide χ hp).series 1 0 = signal N D z s := by
    simpa only [Pi.sub_apply, traceAt, ray, ρ, sub_zero, sub_add_cancel, signal] using hval
  rw [← eq, Data.series, Complex.re_tsum ((wide χ hp).summable_zero 1)]
  exact tsum_congr fun i => move χ z s hp i

/-- 一条局部平均三角和估计排除临界线上的阶亏损。 -/
theorem order_of_euler (χ : Gal(M/ℚ) → ℂ) {z : ℂ} (hz : z.re = 1/2)
    {N D : ℂ → ℂ} (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (nN : Clear N) (nD : Clear D)
    (he : ∀ v : ℂ, 1 < v.re → Complex.exp (artinLSeries_6 χ v) * D v = N v)
    (hbound : LinearBound (primes χ hz)) :
    analyticOrderNatAt D z ≤ analyticOrderNatAt N z :=
  order_of_linear_bound _ hz hN hD nN nD (matches_of_euler χ hz hN hD nD he) hbound

end Goldbach.Triangle
end
end FileTriangleEuler

section FileC4Transfer
/-!
# 把有限群上的线性恒等式传到正则化 ζ 的整数阶

本文件为独立辅助证明。使用 C3 的置换特征标公式和 QuotientOrders 的整函数恒等定理。
只在收敛域使用指数级数。即使零点落在两项的公共零集上，也无需在该点作除法。
-/

noncomputable section

namespace Goldbach.C4

open NumberField ArtinLSeries ArtinLSeries.RestrictMapQTheory
open Goldbach.Quotient Goldbach.Compositum.Continuation

/-- 分子和分母均整，右半平面的商由有限群上的函数指定。 -/
structure Ratio (L : Type) [Field L] [NumberField L] where
  num : ℂ → ℂ
  den : ℂ → ℂ
  trace : Gal(L/ℚ) → ℂ
  num_entire : Differentiable ℂ num
  den_entire : Differentiable ℂ den
  nz : ∀ s : ℂ, 1 < s.re → num s ≠ 0 ∧ den s ≠ 0
  compare : ∀ s : ℂ, 1 < s.re →
    num s = Complex.exp (artinLSeries_6 trace s) * den s

namespace Ratio

variable {L : Type} [Field L] [NumberField L]

/-- 保留符号，公共零点处只取重数差。 -/
def ord (p : Ratio L) (z : ℂ) : ℤ :=
  (analyticOrderNatAt p.num z : ℤ) - (analyticOrderNatAt p.den z : ℤ)

/-- 每个整商的阶非负。 -/
theorem nonneg {p : Ratio L} (h : EntireDivides p.den p.num) (z : ℂ) : 0 ≤ p.ord z := by
  have e := (entireDivides_iff_orders p.den_entire p.num_entire
    (fun s hs => (p.nz s hs).symm)).mp h z
  unfold ord
  omega

/-- 相乘对应点态加法。 -/
def times (p q : Ratio L) : Ratio L where
  num := p.num * q.num
  den := p.den * q.den
  trace := fun σ => p.trace σ + q.trace σ
  num_entire := p.num_entire.mul q.num_entire
  den_entire := p.den_entire.mul q.den_entire
  nz := fun s hs => ⟨mul_ne_zero (p.nz s hs).1 (q.nz s hs).1,
    mul_ne_zero (p.nz s hs).2 (q.nz s hs).2⟩
  compare := by
    intro s hs
    rw [Pi.mul_apply, Pi.mul_apply, p.compare s hs, q.compare s hs,
      addIdentity_984 _ _ hs, Complex.exp_add]
    ring

private theorem order_product {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf2 : f 2 ≠ 0) (hg2 : g 2 ≠ 0) (z : ℂ) :
    analyticOrderNatAt (f * g) z = analyticOrderNatAt f z + analyticOrderNatAt g z :=
  analyticOrderNatAt_mul (hf.analyticAt z) (hg.analyticAt z)
    (finite_order hf hf2 z) (finite_order hg hg2 z)

/-- 乘积的阶为各阶之和。 -/
theorem ord_times (p q : Ratio L) (z : ℂ) : (p.times q).ord z = p.ord z + q.ord z := by
  obtain ⟨a,b⟩ := p.nz 2 (by norm_num)
  obtain ⟨c,d⟩ := q.nz 2 (by norm_num)
  simp only [ord, times, order_product p.num_entire q.num_entire a c,
    order_product p.den_entire q.den_entire b d]
  omega

/-- 在收敛域交叉相乘，再以恒等定理传到全平面，故特征标决定每一点的阶。 -/
theorem ord_eq (p q : Ratio L) (h : ∀ σ, p.trace σ = q.trace σ) (z : ℂ) :
    p.ord z = q.ord z := by
  have e : p.num * q.den = q.num * p.den := by
    apply entire_ext (p.num_entire.mul q.den_entire) (q.num_entire.mul p.den_entire)
    intro s hs
    rw [Pi.mul_apply, Pi.mul_apply, p.compare s hs, q.compare s hs, funext h, mul_right_comm]
  obtain ⟨a,b⟩ := p.nz 2 (by norm_num)
  obtain ⟨c,d⟩ := q.nz 2 (by norm_num)
  have t := congrArg (fun f : ℂ → ℂ => analyticOrderNatAt f z) e
  change analyticOrderNatAt (p.num * q.den) z = analyticOrderNatAt (q.num * p.den) z at t
  rw [order_product p.num_entire q.den_entire a d,
    order_product q.num_entire p.den_entire c b] at t
  unfold ord
  omega

variable [IsGalois ℚ L]

/-- 从同一正规扩张内的两个域构造数据。无需假设其 ζ 商全纯。 -/
def fields {F K : IntermediateField ℚ L} {A B : ℂ → ℂ}
    (ha : Regularizes F A) (hb : Regularizes K B) : Ratio L where
  num := A
  den := B
  trace := fun σ => subtypeToMonoidHom F.fixingSubgroup (fun _ => 1) σ -
    subtypeToMonoidHom K.fixingSubgroup (fun _ => 1) σ
  num_entire := ha.1
  den_entire := hb.1
  nz := fun _ hs => ⟨ha.ne_zero hs, hb.ne_zero hs⟩
  compare := by
    intro s hs
    rw [ha.2 s hs, hb.2 s hs, dedekindZetaEqExp_3 (M := L) F hs,
      dedekindZetaEqExp_3 (M := L) K hs, subgroupGalSelf, subgroupGalSelf,
      subIdentity_204 _ _ hs, mul_left_comm (Complex.exp _), ← Complex.exp_add,
      sub_add_cancel]

/-- 两个变量按 (并 / M) 和 (K / 交) 排列时，阶的单调性直接给出合成域等式。 -/
theorem compositum {K M : IntermediateField ℚ L} {A B C D : ℂ → ℂ}
    (ha : Regularizes ↥(K ⊔ M) A) (hb : Regularizes ↥(K ⊓ M) B)
    (hc : Regularizes K C) (hd : Regularizes M D)
    (h : ∀ z, (fields hc hb).ord z ≤ (fields ha hd).ord z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  have horder : ∀ z, analyticOrderNatAt C z + analyticOrderNatAt D z ≤
      analyticOrderNatAt A z + analyticOrderNatAt B z := by
    intro z
    have hz := h z
    simp only [ord, fields] at hz
    omega
  obtain ⟨g,hg,he⟩ := entireFourFactorQuotient A B C D ha.1 hb.1 hc.1 hd.1
    (fun _ hs => ⟨ha.ne_zero hs, hb.ne_zero hs, hc.ne_zero hs, hd.ne_zero hs⟩) horder
  refine ⟨g,hg,fun s hs => ?_⟩
  have e := he s hs
  rw [ha.2 s hs, hb.2 s hs, hc.2 s hs, hd.2 s hs] at e
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination e

end Ratio
end Goldbach.C4
end
end FileC4Transfer

section FileC4Five
/-!
# 五点标准表示的二次扭曲：负阶迫使多个二次商同时有零

C4 的一个困难特例来自五次域和与其正规闭包线性无交的二次域。
a 和 p 分别是二次域对有理域、合成域对五次域的 ζ 商，待控阶为 p 减 a。
下面把输入限制为独立可核的置换标取值表与四个二次商的单点非负性。
不假设目标商已有延拓。七列的陪集计数和子群说明见 SECOND.md。
-/

noncomputable section

namespace Goldbach.C4.Five

open NumberField Goldbach.Compositum.Continuation Goldbach.Quotient

/-- 依次为 1、换位、双换位、三循环、三循环乘换位、四循环、五循环。 -/
inductive Kind
  | unit | swap | two | three | mixed | four | five

/-- 每行按 P（点）、B（配对）、b（符号）、E（定向边）、
D（五边形）、R（定向五边形之差）、C（循环次序）排列。w 是外部二次特征的值。 -/
def row (w : ℂ) : Kind → ℂ × ℂ × ℂ × ℂ × ℂ × ℂ × ℂ
  | .unit  => (5*w, 15*w, w, 10*w, 12*w, 12*w, 24*w)
  | .swap  => (3*w, 3*w, -w, 2*w, 0, 0, 0)
  | .two   => (w, 3*w, w, -2*w, 4*w, -4*w, 0)
  | .three => (2*w, 0, w, w, 0, 0, 0)
  | .mixed => (0, 0, -w, -w, 0, 0, 0)
  | .four  => (w, w, -w, 0, 0, 0, 0)
  | .five  => (0, 0, w, 0, 2*w, 2*w, 4*w)

private theorem row_relations {w p b s e d r c : ℂ} {i : Kind}
    (h : (p,b,s,e,d,r,c) = row w i) :
    p + d = w + b + s ∧ (p + p) + r = (w + w) + (e + e) ∧ d + r = c := by
  cases i <;> simp only [row, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

variable {L : Type} [Field L] [NumberField L]

/-- 逐元素的有限表检验。没有关于 ζ 零点的条件。 -/
def Profile (a p b s e d r c : Ratio L) : Prop :=
  ∀ σ, ∃ i, (p.trace σ, b.trace σ, s.trace σ, e.trace σ, d.trace σ,
    r.trace σ, c.trace σ) = row (a.trace σ) i

variable {a p b s e d r c : Ratio L}

/-- 三个特征标恒等式产生的三个整数等式，含全部分歧位。 -/
theorem Profile.relations (h : Profile a p b s e d r c) (z : ℂ) :
    p.ord z + d.ord z = a.ord z + b.ord z + s.ord z ∧
    (p.ord z + p.ord z) + r.ord z = (a.ord z + a.ord z) + (e.ord z + e.ord z) ∧
    d.ord z + r.ord z = c.ord z := by
  have key (σ : Gal(L/ℚ)) :
      p.trace σ + d.trace σ = a.trace σ + b.trace σ + s.trace σ ∧
      p.trace σ + p.trace σ + r.trace σ =
        a.trace σ + a.trace σ + (e.trace σ + e.trace σ) ∧
      d.trace σ + r.trace σ = c.trace σ := by
    obtain ⟨i,hi⟩ := h σ
    exact row_relations hi
  have h₁ := (p.times d).ord_eq ((a.times b).times s) (fun σ => (key σ).1) z
  have h₂ := ((p.times p).times r).ord_eq ((a.times a).times (e.times e))
    (fun σ => (key σ).2.1) z
  have h₃ := (d.times r).ord_eq c (fun σ => (key σ).2.2) z
  simp only [Ratio.ord_times] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

/-- 在 z 处算出的四个强迫界。无需在其余点作任何假设。 -/
theorem Profile.forced (h : Profile a p b s e d r c) {z : ℂ}
    (hp : 0 ≤ p.ord z) (hb : 0 ≤ b.ord z) (hs : 0 ≤ s.ord z) (he : 0 ≤ e.ord z)
    {k : ℤ} (hk : k ≤ a.ord z - p.ord z) :
    k ≤ a.ord z ∧ k ≤ d.ord z ∧ 2*k ≤ r.ord z ∧ 3*k ≤ c.ord z := by
  obtain ⟨h₁,h₂,h₃⟩ := h.relations z
  omega

/-- 仅当第一个二次商有正阶才需看其他域。上域的绝对重数界可替代相对重数界。 -/
theorem Profile.exclude (h : Profile a p b s e d r c) {z : ℂ}
    (hp : 0 ≤ p.ord z) (hb : 0 ≤ b.ord z) (hs : 0 ≤ s.ord z) (he : 0 ≤ e.ord z)
    (thin : 0 < a.ord z → d.ord z ≤ 0 ∨ r.ord z ≤ 1 ∨ c.ord z ≤ 2) :
    a.ord z ≤ p.ord z := by
  by_contra hlt
  obtain ⟨ha,hd,hr,hc⟩ := h.forced hp hb hs he (k := 1) (by omega)
  have t := thin (by omega)
  omega

/-- 同一反例还迫使三个上域的正则化 ζ 具有指定的绝对重数下界。 -/
theorem Profile.multiplicity (h : Profile a p b s e d r c) {z : ℂ}
    (hp : 0 ≤ p.ord z) (hb : 0 ≤ b.ord z) (hs : 0 ≤ s.ord z) (he : 0 ≤ e.ord z)
    (bad : p.ord z < a.ord z) :
    a.num z = 0 ∧ d.num z = 0 ∧ 2 ≤ analyticOrderNatAt r.num z ∧
      3 ≤ analyticOrderNatAt c.num z := by
  obtain ⟨ha,hd,hr,hc⟩ := h.forced hp hb hs he (k := 1) (by omega)
  unfold Ratio.ord at ha hd hr hc
  exact ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega),
    apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega), by omega, by omega⟩

/-- 直接对接四份正则化数据。这里的 noCommon 只约束辅助域的零点，
不要求合成域已有足够多的零点。 -/
theorem compositum_of_noCommon [IsGalois ℚ L] {K M : IntermediateField ℚ L}
    {X Y Z W : ℂ → ℂ}
    (hx : Regularizes ↥(K ⊔ M) X) (hy : Regularizes ↥(K ⊓ M) Y)
    (hz : Regularizes K Z) (hw : Regularizes M W)
    (h : Profile (Ratio.fields hz hy) (Ratio.fields hx hw) b s e d r c)
    (hp : EntireDivides W X) (hb : EntireDivides b.den b.num)
    (hs : EntireDivides s.den s.num) (he : EntireDivides e.den e.num)
    (noCommon : ∀ z : ℂ, Z z = 0 → d.num z = 0 →
      2 ≤ analyticOrderNatAt r.num z → analyticOrderNatAt c.num z < 3) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t : ℂ, 1 < t.re →
      g t * (dedekindZeta K t * dedekindZeta M t) =
        dedekindZeta ↥(K ⊔ M) t * dedekindZeta ↥(K ⊓ M) t := by
  apply Ratio.compositum hx hy hz hw
  intro z
  by_contra! hlt
  obtain ⟨ha,hd,hr,hc⟩ := h.multiplicity
    (Ratio.nonneg (p := Ratio.fields hx hw) hp z)
    (Ratio.nonneg (p := b) hb z) (Ratio.nonneg (p := s) hs z)
    (Ratio.nonneg (p := e) he z) hlt
  exact (noCommon z ha hd hr).not_ge hc

end Goldbach.C4.Five
end
end FileC4Five

section FileC4Strip
/-!
# 扭曲情形只检验半条临界带

对任意与二次域线性无交的次数至少为二的数域，无穷位的两项指数差都非负。
利用这点，把四项判据中的重数限制从平凡零点移走。这里沿用 QuotientCritical
的完备化接口，不预设任何临界线定位。
-/

noncomputable section
namespace Goldbach.C4

open NumberField NumberField.InfinitePlace Complex Module
open Goldbach.Compositum.Continuation Goldbach.Quotient

/-- 一个实位给一个 Γℝ(s)，一个复位再多给一个 Γℝ(s+1)。 -/
def places (F : Type) [Field F] [NumberField F] :=
  nrRealPlaces F + nrComplexPlaces F

/-- 两个 Gamma 指数作相同方向的四项比较。 -/
def Balance (A B K M : Type) [Field A] [Field B] [Field K] [Field M]
    [NumberField A] [NumberField B] [NumberField K] [NumberField M] : Prop :=
  places K + places M ≤ places A + places B ∧
  nrComplexPlaces K + nrComplexPlaces M ≤ nrComplexPlaces A + nrComplexPlaces B

/-- 一个二次域和一个无交的非平凡数域自动满足两条签名不等式。
实二次域一侧只需单调性和两个全实域的合成仍全实。 -/
theorem quadratic_balance {L : Type} [Field L] [NumberField L]
    (K M : IntermediateField ℚ L)
    (hk : finrank ℚ K = 2) (hm : 2 ≤ finrank ℚ M)
    (ha : finrank ℚ ↥(K ⊔ M) = 2 * finrank ℚ M)
    (hb : finrank ℚ ↥(K ⊓ M) = 1) : Balance ↥(K ⊔ M) ↥(K ⊓ M) K M := by
  let algM : Algebra M ↥(K ⊔ M) :=
    (IntermediateField.inclusion (show M ≤ K ⊔ M from le_sup_right)).toAlgebra
  have hmono := (signature_mono M ↥(K ⊔ M)).2
  have ka := card_add_two_mul_card_eq_rank ↥(K ⊔ M)
  have kk := card_add_two_mul_card_eq_rank K
  have km := card_add_two_mul_card_eq_rank M
  have kb := card_add_two_mul_card_eq_rank ↥(K ⊓ M)
  unfold Balance places
  by_cases he : nrComplexPlaces K = 0
  · by_cases hf : nrComplexPlaces M = 0
    · have realK : IsTotallyReal K.toSubfield := nrComplexPlaces_eq_zero_iff.mp he
      have realM : IsTotallyReal M.toSubfield := nrComplexPlaces_eq_zero_iff.mp hf
      have hs : IsTotallyReal (K ⊔ M).toSubfield := by
        rw [IntermediateField.sup_toSubfield]
        infer_instance
      have : nrComplexPlaces ↥(K ⊔ M) = 0 := nrComplexPlaces_eq_zero_iff.mpr hs
      omega
    · omega
  · let algK : Algebra K ↥(K ⊔ M) :=
      (IntermediateField.inclusion (show K ≤ K ⊔ M from le_sup_left)).toAlgebra
    have complexK : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp (by omega)
    have ht : nrRealPlaces ↥(K ⊔ M) = 0 :=
      nrRealPlaces_eq_zero_iff.mpr (isTotallyComplex_of_algebra K ↥(K ⊔ M))
    omega

section Four
variable {A B K M : Type} [Field A] [Field B] [Field K] [Field M]
  [NumberField A] [NumberField B] [NumberField K] [NumberField M]

private theorem pow_balance {m n a b : ℕ} (h : m + n ≤ a + b) (x : ℂ) :
    x ^ (a + b - (m + n)) * (x ^ m * x ^ n) = x ^ a * x ^ b := by
  rw [← pow_add, ← pow_add, Nat.sub_add_cancel h, pow_add]

/-- 显式的无穷位乘子。只除以判别式的复幂。 -/
theorem Balance.multiplier (h : Balance A B K M) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ s,
      q s * (inverseCompletionFactor K s * inverseCompletionFactor M s) =
        inverseCompletionFactor A s * inverseCompletionFactor B s := by
  let u := places A + places B - (places K + places M)
  let v := nrComplexPlaces A + nrComplexPlaces B - (nrComplexPlaces K + nrComplexPlaces M)
  let t := fun s => (discrPower K s * discrPower M s) *
    ((discrPower A s)⁻¹ * (discrPower B s)⁻¹)
  have hd (F : Type) [Field F] [NumberField F] : Differentiable ℂ (discrPower F) :=
    fun _ => (differentiableAt_id.div_const 2).const_cpow (Or.inl (absDiscr_ne_zero F))
  have ht : Differentiable ℂ t := ((hd K).mul (hd M)).mul
    (((hd A).inv (discrPower_ne_zero A)).mul ((hd B).inv (discrPower_ne_zero B)))
  have hs : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))
  refine ⟨fun s => t s * (Gammaℝ s)⁻¹ ^ u * (Gammaℝ (s + 1))⁻¹ ^ v,
    (ht.mul (differentiable_Gammaℝ_inv.pow u)).mul (hs.pow v), ?_⟩
  intro s
  have hdisc : t s * ((discrPower K s)⁻¹ * (discrPower M s)⁻¹) =
      (discrPower A s)⁻¹ * (discrPower B s)⁻¹ := by
    have hk := discrPower_ne_zero K s
    have hm := discrPower_ne_zero M s
    unfold t
    field_simp
  have hu := pow_balance h.1 (Gammaℝ s)⁻¹
  have hv := pow_balance h.2 (Gammaℝ (s + 1))⁻¹
  simp only [inverseCompletionFactor_split]
  unfold places at hu
  unfold u v places
  have regroup (a b c d e f : ℂ) :
      a*b*c*(d*e*f) = a*d*(b*e)*(c*f) := by ring
  rw [regroup (discrPower A s)⁻¹, ← hdisc, ← hu, ← hv]
  ring

/-- 四份完备化、签名比较和半条临界带内的零阶比较给出全平面整商。 -/
theorem Balance.strip (h : Balance A B K M) {X Y Z W : ℂ → ℂ}
    (hx : Completes A X) (hy : Completes B Y) (hz : Completes K Z) (hw : Completes M W)
    (localOrder : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 →
      analyticOrderNatAt Z z + analyticOrderNatAt W z ≤
        analyticOrderNatAt X z + analyticOrderNatAt Y z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta A s * dedekindZeta B s := by
  have right (z : ℂ) (hle : 1 / 2 ≤ z.re) :
      analyticOrderNatAt Z z + analyticOrderNatAt W z ≤
        analyticOrderNatAt X z + analyticOrderNatAt Y z := by
    rcases le_or_gt z.re 1 with h₁ | h₁
    · exact localOrder z hle h₁
    have aux {f : ℂ → ℂ} (hn : f z ≠ 0) : analyticOrderNatAt f z = 0 :=
      Classical.byContradiction fun hh => hn (apply_eq_zero_of_analyticOrderNatAt_ne_zero hh)
    rw [aux (hz.nonzero h₁), aux (hw.nonzero h₁)]
    exact Nat.zero_le _
  have full (z : ℂ) : analyticOrderNatAt Z z + analyticOrderNatAt W z ≤
      analyticOrderNatAt X z + analyticOrderNatAt Y z := by
    rcases le_or_gt (1 / 2) z.re with hl | hl
    · exact right z hl
    rw [hz.order_reflect z, hw.order_reflect z, hx.order_reflect z, hy.order_reflect z]
    exact right _ (by rw [sub_re, one_re]; linarith)
  obtain ⟨g,hg,eg⟩ := entireFourFactorQuotient X Y Z W hx.entire hy.entire hz.entire hw.entire
    (fun _ hs => ⟨hx.nonzero hs, hy.nonzero hs, hz.nonzero hs, hw.nonzero hs⟩) full
  obtain ⟨q,hq,eq⟩ := h.multiplier
  refine ⟨g*q, hg.mul hq, fun s hs => ?_⟩
  have step : (g s * q s) * ((Z s * inverseCompletionFactor K s) *
        (W s * inverseCompletionFactor M s)) =
      (X s * inverseCompletionFactor A s) * (Y s * inverseCompletionFactor B s) := by
    calc
      _ = (g s * (Z s * W s)) * (q s *
          (inverseCompletionFactor K s * inverseCompletionFactor M s)) := by ring
      _ = _ := by rw [eg s hs, eq s]; ring
  rw [hz.clear hs, hw.clear hs, hx.clear hs, hy.clear hs] at step
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  rw [Pi.mul_apply]
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h0 h1))
  linear_combination step

end Four

/-- 在指定二次商的非平凡零点上，只需排除三种辅助重数同时超标。
不要求临界线定位，也不限制任何负整数处的自动零点。 -/
theorem Five.compositum_on_strip {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {K M : IntermediateField ℚ L} {b s e d r c : Ratio L}
    {A B C D X Y Z W : ℂ → ℂ}
    (bal : Balance ↥(K ⊔ M) ↥(K ⊓ M) K M)
    (hx : Completes ↥(K ⊔ M) X) (hy : Completes ↥(K ⊓ M) Y)
    (hz : Completes K Z) (hw : Completes M W)
    (ha : Regularizes ↥(K ⊔ M) A) (hb : Regularizes ↥(K ⊓ M) B)
    (hc : Regularizes K C) (hd : Regularizes M D)
    (tab : Five.Profile (Ratio.fields hc hb) (Ratio.fields ha hd) b s e d r c)
    (pos : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 →
      0 ≤ (Ratio.fields ha hd).ord z ∧ 0 ≤ b.ord z ∧ 0 ≤ s.ord z ∧ 0 ≤ e.ord z)
    (thin : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → 0 < (Ratio.fields hc hb).ord z →
      d.ord z ≤ 0 ∨ r.ord z ≤ 1 ∨ c.ord z ≤ 2) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t : ℂ, 1 < t.re →
      g t * (dedekindZeta K t * dedekindZeta M t) =
        dedekindZeta ↥(K ⊔ M) t * dedekindZeta ↥(K ⊓ M) t := by
  apply bal.strip hx hy hz hw
  intro z hl hr
  obtain ⟨hp, h₁, h₂, h₃⟩ := pos z hl hr
  have key := tab.exclude hp h₁ h₂ h₃ (thin z hl hr)
  have hpos : 0 < z.re := by linarith
  rw [hx.positive_order ha hpos, hy.positive_order hb hpos,
    hz.positive_order hc hpos, hw.positive_order hd hpos]
  simp only [Ratio.ord, Ratio.fields] at key
  omega

end Goldbach.C4
end
end FileC4Strip

section FileC4Moments
/-!
# 只用四个原始 ζ 函数在绝对收敛域内的单变量系数

将半条临界带的点 z 映到单位圆的 1。相应的圆心在实部至少 2 处。
只在分母的一个完备函数为零时要求系数估计。
-/

noncomputable section
namespace Goldbach.C4.Abel

open Complex Filter Topology NumberField
open Goldbach.Compositum.Continuation Goldbach.Quotient

def shift (z w : ℂ) : ℂ := z + 3/2 * (1-w)

private theorem slope (z w : ℂ) : HasDerivAt (shift z) (-(3/2)) w := by
  simpa only [shift, neg_mul, mul_neg, mul_one] using!
    (((hasDerivAt_id' w).const_sub (1 : ℂ)).const_mul (3/2 : ℂ)).const_add z

private theorem center {z : ℂ} (hz : 1 / 2 ≤ z.re) : 1 < (shift z 0).re := by
  norm_num [shift]
  linarith

private theorem shift_order (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderNatAt (f ∘ shift z) 1 = analyticOrderNatAt f z := by
  have hd : Differentiable ℂ (shift z) := fun w => (slope z w).differentiableAt
  have hn : deriv (shift z) 1 ≠ 0 := by rw [(slope z 1).deriv]; norm_num
  unfold analyticOrderNatAt
  rw [analyticOrderAt_comp_of_deriv_ne_zero (hd.analyticAt 1) hn]
  simp [shift]

/-- 这里的正则化只在圆心附近使用，因而只涉及原始 Dirichlet 级数。 -/
def input (F : Type) [Field F] [NumberField F] (z w : ℂ) : ℂ :=
  (shift z w - 1) * dedekindZeta F (shift z w)

private theorem near_center {F : Type} [Field F] [NumberField F] {f : ℂ → ℂ}
    (hf : Regularizes F f) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    input F z =ᶠ[𝓝 0] f ∘ shift z := by
  have ho : ∀ᶠ w in 𝓝 (0 : ℂ), 1 < (shift z w).re :=
    (((slope z 0).continuousAt).tendsto.eventually
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (center hz)))
  filter_upwards [ho] with w hw
  exact (hf.2 _ hw).symm

variable {A B K M : Type} [Field A] [Field B] [Field K] [Field M]
  [NumberField A] [NumberField B] [NumberField K] [NumberField M]

/-- 给出单一有符号矩序列。每个 (s−1) 的对数导数在四项差中消掉。 -/
def scalar (A B K M : Type) [Field A] [Field B] [Field K] [Field M]
    [NumberField A] [NumberField B] [NumberField K] [NumberField M] (z : ℂ) : ℂ → ℂ :=
  logDeriv (input A z * input B z) - logDeriv (input K z * input M z)

/-- 只用关于圆心处四项矩的上界，直接排除指定点的阶亏损。 -/
theorem four_at {a b k m : ℂ → ℂ}
    (ha : Regularizes A a) (hb : Regularizes B b) (hk : Regularizes K k) (hm : Regularizes M m)
    {z : ℂ} (hz : 1 / 2 ≤ z.re) (bound : Control (scalar A B K M z)) :
    analyticOrderNatAt k z + analyticOrderNatAt m z ≤
      analyticOrderNatAt a z + analyticOrderNatAt b z := by
  have hd : Differentiable ℂ (shift z) := fun w => (slope z w).differentiableAt
  have hc := center hz
  have key : Control (logDeriv ((a*b) ∘ shift z) - logDeriv ((k*m) ∘ shift z)) :=
    bound.congr ((logDeriv_congr_nhds ((near_center ha hz).mul (near_center hb hz))).sub
      (logDeriv_congr_nhds ((near_center hk hz).mul (near_center hm hz))))
  have h := order_of_control ((ha.1.mul hb.1).comp hd) ((hk.1.mul hm.1).comp hd)
    (mul_ne_zero (ha.ne_zero hc) (hb.ne_zero hc))
    (mul_ne_zero (hk.ne_zero hc) (hm.ne_zero hc)) key
  have two : 1 < (2 : ℂ).re := by norm_num
  rw [shift_order, shift_order,
    analyticOrderNatAt_mul (hk.1.analyticAt z) (hm.1.analyticAt z)
      (finite_order hk.1 (hk.ne_zero two) z) (finite_order hm.1 (hm.ne_zero two) z),
    analyticOrderNatAt_mul (ha.1.analyticAt z) (hb.1.analyticAt z)
      (finite_order ha.1 (ha.ne_zero two) z) (finite_order hb.1 (hb.ne_zero two) z)] at h
  exact h

/-- 无需所有数域的无零区或全体 Artin 表示的正性。
只有 K 或 M 的完备函数在待测点为零时才需调用标量估计。 -/
theorem four_of_moments {X Y Z W : ℂ → ℂ} (bal : Balance A B K M)
    (hx : Completes A X) (hy : Completes B Y) (hz : Completes K Z) (hw : Completes M W)
    (bound : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → Z z = 0 ∨ W z = 0 →
      Control (scalar A B K M z)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta A s * dedekindZeta B s := by
  obtain ⟨a,ha⟩ := hx.regularizes
  obtain ⟨b,hb⟩ := hy.regularizes
  obtain ⟨k,hk⟩ := hz.regularizes
  obtain ⟨m,hm⟩ := hw.regularizes
  apply bal.strip hx hy hz hw
  intro z hl hr
  by_cases h : Z z = 0 ∨ W z = 0
  · have hp : 0 < z.re := by linarith
    rw [hx.positive_order ha hp, hy.positive_order hb hp,
      hz.positive_order hk hp, hw.positive_order hm hp]
    exact four_at ha hb hk hm hl (bound z hl hr h)
  · have h₁ : analyticOrderNatAt Z z = 0 := Classical.byContradiction
      fun hn => h (Or.inl (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn))
    have h₂ : analyticOrderNatAt W z = 0 := Classical.byContradiction
      fun hn => h (Or.inr (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn))
    rw [h₁,h₂]
    exact Nat.zero_le _

end Goldbach.C4.Abel
end

/-!
# 任意两子域的四项无穷位不等式

把 C2 的实际表示限制到复共轭生成的子群。
两个投影的非负迹恰给出完备化需要的两个指数比较。
-/

noncomputable section
namespace Goldbach.C4

open NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
open Goldbach.Quotient Module
open scoped Classical

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private def restrictEmb (φ : L →+* ℂ) (K : IntermediateField ℚ L) (g : Gal(L/ℚ)) :
    K →+* ℂ := (φ.comp g).comp (algebraMap K L)

omit [IsGalois ℚ L] in
private theorem fiber (φ : L →+* ℂ) (K : IntermediateField ℚ L) (g h : Gal(L/ℚ)) :
    restrictEmb φ K g = restrictEmb φ K h ↔ g⁻¹ * h ∈ K.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro he x hx
    have he' : φ (g x) = φ (h x) :=
      DFunLike.congr_fun he (⟨x,hx⟩ : K)
    change g.symm (h x) = x
    rw [← φ.injective he', g.symm_apply_apply]
  · intro he
    ext1 x
    have h₁ : g.symm (h (x : L)) = x := he x x.property
    change φ (g (x : L)) = φ (h (x : L))
    exact congrArg φ ((g.symm_apply_eq.mp h₁).symm)

/-- 每个复嵌入的纤维都由同一个固定子群自由传递作用。 -/
private theorem splitFibers (φ : L →+* ℂ) (K : IntermediateField ℚ L) :
    ∃ e : ((K →+* ℂ) × K.fixingSubgroup) ≃ Gal(L/ℚ),
      ∀ x, restrictEmb φ K (e x) = x.1 := by
  have hs : Function.Surjective (restrictEmb φ K) := by
    intro ψ
    obtain ⟨σ,hσ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
      (ComplexEmbedding.lift L ψ) (Subsingleton.elim _ _)
    exact ⟨σ.symm, by rw [restrictEmb, hσ, lift_comp_algebraMap]⟩
  choose f hf using hs
  let p := fun x : (K →+* ℂ) × K.fixingSubgroup => f x.1 * x.2.val
  have he (x) : restrictEmb φ K (p x) = x.1 := by
    refine Eq.trans (Eq.symm ((fiber φ K (f x.1) (p x)).mpr ?_)) (hf _)
    change (f x.1)⁻¹ * (f x.1 * x.2.val) ∈ K.fixingSubgroup
    rw [inv_mul_cancel_left]
    exact x.2.property
  have hp : Function.Bijective p := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ h
      have hxy : x = y := (he (x,i)).symm.trans
        ((congrArg (restrictEmb φ K) h).trans (he (y,j)))
      subst y
      have hij : i = j := Subtype.ext (mul_left_cancel (show f x * i.val = f x * j.val from h))
      rw [hij]
    · intro g
      have hg : (f (restrictEmb φ K g))⁻¹ * g ∈ K.fixingSubgroup :=
        (fiber φ K _ _).mp (hf _)
      exact ⟨(restrictEmb φ K g, ⟨_,hg⟩), mul_inv_cancel_left _ _⟩
  exact ⟨Equiv.ofBijective p hp, he⟩

private theorem count_fixed (φ : L →+* ℂ) (K : IntermediateField ℚ L)
    (σ : Gal(L/ℚ)) (P : (K →+* ℂ) → Prop) [DecidablePred P]
    (h : ∀ g, g⁻¹ * σ * g ∈ K.fixingSubgroup ↔ P (restrictEmb φ K g)) :
    permChar K.fixingSubgroup σ = (Fintype.card {ψ // P ψ} : ℂ) := by
  obtain ⟨e,he⟩ := splitFibers φ K
  have hn : (Fintype.card K.fixingSubgroup : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold permChar
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [h, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_boole, ← Fintype.card_subtype P,
    Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hn]

private theorem one_value (φ : L →+* ℂ) (K : IntermediateField ℚ L) :
    permChar K.fixingSubgroup 1 = (finrank ℚ K : ℂ) := by
  rw [count_fixed φ K 1 (fun _ => True) (by simp), Fintype.card_subtype_true,
    Embeddings.card]

private theorem conj_value (φ : L →+* ℂ) {σ : Gal(L/ℚ)}
    (hσ : ComplexEmbedding.IsConj φ σ) (K : IntermediateField ℚ L) :
    permChar K.fixingSubgroup σ = (nrRealPlaces K : ℂ) := by
  rw [← card_real_embeddings]
  apply count_fixed φ K σ ComplexEmbedding.IsReal
  intro g
  rw [IntermediateField.mem_fixingSubgroup_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext1 x
    change star (φ (g (x : L))) = φ (g (x : L))
    rw [← hσ.eq]
    have e : g.symm (σ (g (x : L))) = x := h x x.property
    exact congrArg φ (g.symm_apply_eq.mp e)
  · intro h x hx
    have e : star (φ (g x)) = φ (g x) := DFunLike.congr_fun h (⟨x,hx⟩ : K)
    change g.symm (σ (g x)) = x
    exact g.symm_apply_eq.mpr (φ.injective ((hσ.eq _).trans e))

private theorem trace_plus {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (h : T*T = 1) :
    0 ≤ (LinearMap.trace ℂ V (1+T)).re := by
  let P := (2 : ℂ)⁻¹ • (1+T)
  have hp : IsIdempotentElem P := by
    change P * P = P
    have eq : (1+T)*(1+T) = (2 : ℂ) • (1+T) := by
      rw [add_mul, one_mul, mul_add, mul_one, h, two_smul, add_comm T (1 : Module.End ℂ V)]
    unfold P
    rw [smul_mul_assoc, mul_smul_comm, eq, smul_smul (2:ℂ)⁻¹ (2:ℂ),
      inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
      one_smul]
  have eq : LinearMap.trace ℂ V (1+T) =
      2 * (finrank ℂ (LinearMap.range P) : ℂ) := by
    have proj : LinearMap.IsProj (LinearMap.range P) P :=
      (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hp
    rw [← LinearMap.IsProj.trace proj]
    unfold P
    rw [map_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0), one_mul]
  have ec : LinearMap.trace ℂ V (1+T) =
      ((2 * finrank ℂ (LinearMap.range P) : ℕ) : ℂ) := by
    push_cast
    exact eq
  rw [ec, Complex.natCast_re]
  exact Nat.cast_nonneg _

/-- 无需次数、正规子域或线性无交条件。 -/
theorem compositum_balance (K M : IntermediateField ℚ L) :
    Balance ↥(K ⊔ M) ↥(K ⊓ M) K M := by
  let φ : L →+* ℂ := ComplexEmbedding.lift L (algebraMap ℚ ℂ)
  obtain ⟨τ,hτ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  let σ := τ.symm
  have hσ : ComplexEmbedding.IsConj φ σ := hτ.symm
  have h2 : σ * σ = 1 := by
    ext x
    exact isConj_apply_apply hσ x
  obtain ⟨V,addV,modV,fdV,ρ,hρ,_⟩ :=
    Goldbach.Compositum.compositumCharacterDifference K.fixingSubgroup M.fixingSubgroup
  have hi : (K ⊓ M).fixingSubgroup = K.fixingSubgroup ⊔ M.fixingSubgroup :=
    congrArg OrderDual.ofDual
      ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)).map_inf K M)
  have formula (g : Gal(L/ℚ)) : ρ.character g =
      (permChar (K ⊔ M).fixingSubgroup g + permChar (K ⊓ M).fixingSubgroup g) -
      (permChar K.fixingSubgroup g + permChar M.fixingSubgroup g) := by
    rw [IntermediateField.fixingSubgroup_sup, hi]
    simpa only [permChar, dite_eq_ite] using hρ g
  have ht : ρ σ * ρ σ = 1 := by rw [← map_mul, h2, map_one]
  have plus := trace_plus (ρ σ) ht
  have minus := trace_plus (-(ρ σ)) (by rw [neg_mul_neg, ht])
  have htrace : LinearMap.trace ℂ V 1 = ρ.character 1 := by
    rw [Representation.character, map_one ρ]
  rw [map_add, htrace] at plus
  rw [map_add, map_neg, htrace] at minus
  change 0 ≤ (ρ.character 1 + ρ.character σ).re at plus
  change 0 ≤ (ρ.character 1 + -ρ.character σ).re at minus
  simp only [formula, one_value φ, conj_value φ hσ, Complex.add_re,
    Complex.neg_re, Complex.sub_re, Complex.natCast_re] at plus minus
  have rank (F : IntermediateField ℚ L) :
      (nrRealPlaces F : ℝ) + 2*(nrComplexPlaces F : ℝ) = (finrank ℚ F : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank F
  unfold Balance places
  constructor
  · suffices (nrRealPlaces K : ℝ) + nrComplexPlaces K + (nrRealPlaces M + (nrComplexPlaces M : ℝ)) ≤
        nrRealPlaces ↥(K ⊔ M) + (nrComplexPlaces ↥(K ⊔ M) : ℝ) +
        (nrRealPlaces ↥(K ⊓ M) + (nrComplexPlaces ↥(K ⊓ M) : ℝ)) by exact_mod_cast this
    linarith only [plus, rank K, rank M, rank (K ⊔ M), rank (K ⊓ M)]
  · suffices (nrComplexPlaces K : ℝ) + nrComplexPlaces M ≤
        nrComplexPlaces ↥(K ⊔ M) + (nrComplexPlaces ↥(K ⊓ M) : ℝ) by exact_mod_cast this
    linarith only [minus, rank K, rank M, rank (K ⊔ M), rank (K ⊓ M)]


open Goldbach.Compositum.Continuation Conjectures.Goldbach

/-- 分母某个完备化在指定点为零。 -/
def AtZero (F : Type) [Field F] [NumberField F] (z : ℂ) :=
  ∃ X : ℂ → ℂ, Completes F X ∧ X z = 0

/-- 只在分母可能贡献阶的高度和实部检验一个复数列。 -/
def ScalarEstimate : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (K M : IntermediateField ℚ E) (z : ℂ), 1 / 2 ≤ z.re → z.re ≤ 1 →
    AtZero K z ∨ AtZero M z →
      Abel.Control (Abel.scalar ↥(K ⊔ M) ↥(K ⊓ M) K M z)

/-- C4 的条件性充分判据。两个外部输入分别是完备化与算术系数界。
不使用待证的 Artin 整性或任何循环的四域结论。 -/
theorem continuation_of_scalar
    (completion : ∀ (F : Type) [Field F] [NumberField F], ∃ X, Completes F X)
    (estimate : ScalarEstimate) : continuationStatement := by
  classical
  unfold continuationStatement
  intro E V _ _ _ _ _ _ K M ρ π euler hχ _
  obtain ⟨X,hx⟩ := completion ↥(K ⊔ M)
  obtain ⟨Y,hy⟩ := completion ↥(K ⊓ M)
  obtain ⟨Z,hz⟩ := completion K
  obtain ⟨W,hw⟩ := completion M
  have bound (z : ℂ) (hl : 1 / 2 ≤ z.re) (hr : z.re ≤ 1) (he : Z z = 0 ∨ W z = 0) :
      Abel.Control (Abel.scalar ↥(K ⊔ M) ↥(K ⊓ M) K M z) :=
    estimate K M z hl hr (he.imp (fun h => ⟨Z,hz,h⟩) (fun h => ⟨W,hw,h⟩))
  obtain ⟨g,hg,hgval⟩ := Abel.four_of_moments (compositum_balance K M) hx hy hz hw bound
  obtain ⟨P,hP,hprod⟩ := (product_iff_agrees ρ (eulerValue ρ)).2 (fun _ _ => rfl)
  have he := AlreadZetaCompositumC3 K M ρ hχ P (eulerValue ρ) hP hprod
  refine ⟨P,g,hg,hP,fun s hs => ?_⟩
  have hval : eulerValue ρ s = g s :=
    mul_right_cancel₀ (mul_ne_zero (zeta_ne_zero_of_subfield K hs)
      (zeta_ne_zero_of_subfield M hs)) ((he s hs).trans (hgval s hs).symm)
  rw [← hval]
  exact hprod s hs

end Goldbach.C4
end
end FileC4Moments

section FileTriangleFields
/-!
# 同一个有限和估计在整商和四域整延拓中的用途

这里没有把任一整除结论当前提。解析输入只涉及每个数域自己的完备化和临界线
右侧无零。算术输入只涉及有理数上素理想的有限和，保留幂次和分歧素位。
-/

noncomputable section
namespace Goldbach.Triangle
open NumberField ArtinLSeries ArtinLSeries.RestrictMapQTheory
open Goldbach.Compositum.Continuation Goldbach.Quotient Goldbach.Quotient.Window
open Conjectures.Goldbach

/-- 同一数域的三个单域性质。 -/
def Supply : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ X Z : ℂ → ℂ,
    Completes F X ∧ Regularizes F Z ∧ Clear Z

variable {L : Type} [Field L] [NumberField L]

def Estimate (χ : Gal(L/ℚ) → ℂ) : Prop :=
  ∀ (z : ℂ) (hz : z.re = 1/2), LinearBound (primes χ hz)

/-- 只有临界线上的分母零点需要用到有限和估计。 -/
theorem compare {χ : Gal(L/ℚ) → ℂ} {N D : ℂ → ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) (nN : Clear N) (nD : Clear D)
    (he : ∀ v : ℂ, 1 < v.re → Complex.exp (artinLSeries_6 χ v) * D v = N v)
    (z : ℂ) (hl : 1/2 ≤ z.re)
    (hb : ∀ hz : z.re = 1/2, D z = 0 → LinearBound (primes χ hz)) :
    analyticOrderNatAt D z ≤ analyticOrderNatAt N z := by
  by_cases h : D z = 0
  · have hz : z.re = 1/2 := le_antisymm (le_of_not_gt fun gt => nD z gt h) hl
    exact order_of_euler χ hz hN hD nN nD he (hb hz h)
  · have hzero : analyticOrderNatAt D z = 0 :=
      Classical.byContradiction fun hn => h (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
    rw [hzero]
    exact Nat.zero_le _

/-- 两个嵌套子群的输入。 -/
def PairEstimate : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (H J : Subgroup Gal(E/ℚ)), H ≤ J → Estimate (pair H J)

/-- 嵌套差的右半平面恒等式。 -/
theorem two_euler {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k L] [Algebra K L] [IsGalois ℚ L] {A B : ℂ → ℂ}
    (ha : Regularizes k A) (hb : Regularizes K B) (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (artinLSeries_6 (pair (subgroupGal K L) (subgroupGal k L)) s) *
      A s = B s := by
  have : IsGalois k L := IsGalois.tower_top_of_isGalois ℚ k L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  unfold pair
  rw [ha.2 _ hs, hb.2 _ hs, dedekindZetaEqExp_2 (K := k) (M := L) hs,
    dedekindZetaEqExp_2 (K := K) (M := L) hs, subIdentity_204 _ _ hs,
    mul_left_comm, ← Complex.exp_add, sub_add_cancel]

/-- 不用假定任一 Artin 整性命题。 -/
theorem divide (supply : Supply) (test : PairEstimate)
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] :
    EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  obtain ⟨X,A,hx,ha,na⟩ := supply k
  obtain ⟨Y,B,hy,hb,nb⟩ := supply K
  obtain ⟨E, _, _, _, _, _, _⟩ := existsGaloisTower k K
  have sub : subgroupGal K E ≤ subgroupGal k E := by
    intro g hg x
    rw [IsScalarTower.algebraMap_apply k K E]
    exact hg _
  apply (quotient_iff_half_strip hx hy).mpr
  intro z hl _
  have pos : 0 < z.re := by linarith
  rw [hx.positive_order ha pos, hy.positive_order hb pos]
  exact compare hb.1 ha.1 nb na (two_euler (L := E) ha hb) z hl
    (fun hz _ => test E _ _ sub z hz)

/-- 四项差按 C3 记录，不用选择实现表示。 -/
def four (H J : Subgroup Gal(L/ℚ)) (g : Gal(L/ℚ)) : ℂ :=
  (subtypeToMonoidHom (H ⊓ J) (fun _ => 1) g +
   subtypeToMonoidHom (H ⊔ J) (fun _ => 1) g) -
  (subtypeToMonoidHom H (fun _ => 1) g + subtypeToMonoidHom J (fun _ => 1) g)

def FourEstimate : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (H J : Subgroup Gal(E/ℚ)), Estimate (four H J)

variable [IsGalois ℚ L]

/-- 合成域和交域各自的正则因子在两侧各出现两次。 -/
theorem four_euler (K M : IntermediateField ℚ L) {A B Z W : ℂ → ℂ}
    (ha : Regularizes ↥(K ⊔ M) A) (hb : Regularizes ↥(K ⊓ M) B)
    (hk : Regularizes K Z) (hm : Regularizes M W) (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (artinLSeries_6 (four K.fixingSubgroup M.fixingSubgroup) s) *
      (Z*W) s = (A*B) s := by
  unfold four
  rw [Pi.mul_apply, Pi.mul_apply, hk.2 _ hs, hm.2 _ hs, ha.2 _ hs, hb.2 _ hs,
    dedekindZetaEqExp_3 (M := L) (K ⊔ M) hs, dedekindZetaEqExp_3 (M := L) (K ⊓ M) hs,
    dedekindZetaEqExp_3 (M := L) K hs, dedekindZetaEqExp_3 (M := L) M hs,
    subgroupGalIdentity_3, subgroupGalIdentity_2, subgroupGalSelf, subgroupGalSelf,
    subIdentity_204 _ _ hs, addIdentity_984 _ _ hs, addIdentity_984 _ _ hs]
  have alg (a b c d r : ℂ) :
      Complex.exp (a+b-(c+d)) * (r*Complex.exp c * (r*Complex.exp d)) =
        r*Complex.exp a * (r*Complex.exp b) := by
    rw [mul_mul_mul_comm r (Complex.exp c) r, mul_mul_mul_comm r (Complex.exp a) r,
      ← Complex.exp_add, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add, sub_add_cancel]
  exact alg _ _ _ _ _

/-- 先独立验证零阶，再接无穷位的两条签名不等式。 -/
theorem entire_four (supply : Supply) (test : FourEstimate)
    (K M : IntermediateField ℚ L) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  obtain ⟨X,A,hx,ha,na⟩ := supply ↥(K ⊔ M)
  obtain ⟨Y,B,hy,hb,nb⟩ := supply ↥(K ⊓ M)
  obtain ⟨U,Z,hu,hk,nk⟩ := supply K
  obtain ⟨V,W,hv,hm,nm⟩ := supply M
  apply (C4.compositum_balance K M).strip hx hy hu hv
  intro z hl _
  have pos : 0 < z.re := by linarith
  have two : 1/2 < (2 : ℂ).re := by norm_num
  rw [hx.positive_order ha pos, hy.positive_order hb pos,
    hu.positive_order hk pos, hv.positive_order hm pos,
    ← analyticOrderNatAt_mul (hk.1.analyticAt z) (hm.1.analyticAt z)
      (finite_order hk.1 (nk 2 two) z) (finite_order hm.1 (nm 2 two) z),
    ← analyticOrderNatAt_mul (ha.1.analyticAt z) (hb.1.analyticAt z)
      (finite_order ha.1 (na 2 two) z) (finite_order hb.1 (nb 2 two) z)]
  exact compare (ha.1.mul hb.1) (hk.1.mul hm.1)
    (fun v h => mul_ne_zero (na v h) (nb v h)) (fun v h => mul_ne_zero (nk v h) (nm v h))
    (four_euler K M ha hb hk hm) z hl (fun hz _ => test L _ _ z hz)

/-- 以官方 C3 在绝对收敛域内辨认要求的欧拉乘积。 -/
theorem continuation (supply : Supply) (test : FourEstimate) : continuationStatement := by
  classical
  unfold continuationStatement
  intro E V _ _ _ _ _ _ K M ρ π euler hχ _
  obtain ⟨g,hg,hgval⟩ := entire_four supply test K M
  obtain ⟨P,hP,hprod⟩ := (product_iff_agrees ρ (eulerValue ρ)).2 (fun _ _ => rfl)
  have he := AlreadZetaCompositumC3 K M ρ hχ P (eulerValue ρ) hP hprod
  refine ⟨P,g,hg,hP,fun s hs => ?_⟩
  have hval : eulerValue ρ s = g s :=
    mul_right_cancel₀ (mul_ne_zero (zeta_ne_zero_of_subfield K hs)
      (zeta_ne_zero_of_subfield M hs)) ((he s hs).trans (hgval s hs).symm)
  rw [← hval]
  exact hprod s hs

theorem compositum (supply : Supply) (test : FourEstimate) : compositumStatement :=
  compositum_iff_continuation.mpr (continuation supply test)

end Goldbach.Triangle
end
end FileTriangleFields

section FileGBReal
/-!
# 四项置换特征标差的实相关分解

矩阵段改自 project-zeros 的 P.M33210.w081724，截取迹恒等式，
将复数坐标拆成实数，并用总质量为零逐个消去均值。
原证明 Copyright 2026 Levent Alpöge，匿名合作者与 Claude。
可读版 Copyright 2026 Andrew V. Sutherland。SPDX-License-Identifier: Apache-2.0
嵌套段按 gb1 的 QWSubgroups 中归一化子群指标的计算改写。
-/

noncomputable section
namespace Goldbach.Arithmetic

open scoped Classical ComplexOrder
open Module Matrix

variable {G : Type} [Group G] [Fintype G]

/-- 高端标签为 σg，低端为 g。此处没有除以群阶。 -/
def realCorr (a : G → ℝ) (σ : G) : ℝ := ∑ g, a (σ * g) * a g

/-- 对式 (4.1) 只需有限多个平衡实向量，各自可有自己的常数。 -/
def RealExpansion (χ : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → G → ℝ),
    (∀ i, ∑ g, a i g = 0) ∧ ∀ σ, χ σ = ↑(∑ i, realCorr (a i) σ)

/-- 与 C2 和冻结命题相同的置换特征标。 -/
def permChar (H : Subgroup G) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0

def four (H J : Subgroup G) (g : G) : ℂ :=
  (permChar (H ⊓ J) g + permChar (H ⊔ J) g) - (permChar H g + permChar J g)

def nested (H J : Subgroup G) (g : G) : ℂ := permChar H g - permChar J g

private theorem trace_outer {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) :
    (A * vecMulVec x (star x)).trace = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.star_apply]
  ring

private theorem sum_row {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    ∑ j, (star v ᵥ* (A * B)) j * starRingEnd ℂ ((star v ᵥ* B) j) =
      star v ⬝ᵥ ((A * (B * Bᴴ)) *ᵥ v) := by
  have h1 : (fun j => starRingEnd ℂ ((star v ᵥ* B) j)) = Bᴴ *ᵥ v := by
    have := star_vecMul B (star v)
    rw [star_star] at this
    rw [← this]
    rfl
  have h2 : ∑ j, (star v ᵥ* (A * B)) j * starRingEnd ℂ ((star v ᵥ* B) j) =
      (star v ᵥ* (A * B)) ⬝ᵥ (fun j => starRingEnd ℂ ((star v ᵥ* B) j)) := rfl
  rw [h2, h1, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]

/-- 平均 Gram 矩阵的逆给出若干测试向量。不用不可约分解。 -/
theorem character_real_corr {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → G → ℝ),
      ∀ σ, (ρ.character σ).re = ∑ i, realCorr (a i) σ := by
  let b := Module.finBasis ℂ V
  let M : G → Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    fun g => LinearMap.toMatrix b b (ρ g)
  have hM : ∀ g h, M (g * h) = M g * M h := by
    intro g h
    simp only [M, map_mul, Module.End.mul_eq_comp]
    exact LinearMap.toMatrix_comp b b b _ _
  have hM1 : M 1 = 1 := by simp only [M, map_one, LinearMap.toMatrix_one]
  have hχ : ∀ g, ρ.character g = (M g).trace := fun g => LinearMap.trace_eq_matrix_trace ℂ b (ρ g)
  let P : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ := ∑ τ, M τ * (M τ)ᴴ
  have hP : P.PosDef := by
    refine Matrix.posDef_sum Finset.univ_nonempty fun τ _ => ?_
    have hinj : Function.Injective (M τ).vecMul := by
      intro x y hxy
      change x ᵥ* M τ = y ᵥ* M τ at hxy
      have hx : x ᵥ* M τ ᵥ* M τ⁻¹ = y ᵥ* M τ ᵥ* M τ⁻¹ := by rw [hxy]
      simpa only [vecMul_vecMul, ← hM, mul_inv_cancel, hM1, vecMul_one] using hx
    simpa only [Matrix.mul_one] using PosDef.one.mul_mul_conjTranspose_same hinj
  obtain ⟨m, v, hp⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP.inv.posSemidef
  have hi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  let φ : Fin m → Fin (finrank ℂ V) → G → ℂ := fun k j τ => (star (v k) ᵥ* M τ) j
  have key : ∀ σ, ∑ k, ∑ j, ∑ τ, φ k j (σ * τ) * starRingEnd ℂ (φ k j τ) = (M σ).trace := by
    intro σ
    have e : (M σ).trace = (M σ * P * P⁻¹).trace := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    rw [e, hp, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_outer, Finset.sum_comm]
    simp only [φ, hM, sum_row]
    rw [← dotProduct_sum]
    congr 1
    rw [← Matrix.sum_mulVec]
    congr 1
    simp only [P, Matrix.mul_sum]
  let a : (Fin m × Fin (finrank ℂ V) × Bool) → G → ℝ :=
    fun i g => if i.2.2 then (φ i.1 i.2.1 g).re else (φ i.1 i.2.1 g).im
  refine ⟨_, inferInstance, a, fun σ => ?_⟩
  rw [hχ, ← key]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, a, realCorr, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Finset.sum_add_distrib, if_true, Bool.false_eq_true, if_false]

/-- 相关函数的群和是原向量群和的平方。 -/
theorem sum_realCorr (a : G → ℝ) : ∑ σ, realCorr a σ = (∑ g, a g) ^ 2 := by
  unfold realCorr
  rw [Finset.sum_comm, sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

/-- 逐向量的平衡从总质量为零推出，不随素位或频率改变。 -/
theorem expansion_of_character {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hzero : Module.finrank ℂ ρ.invariants = 0) (hr : ∀ g, (ρ.character g).im = 0) :
    RealExpansion ρ.character := by
  have hp : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  letI := invertibleOfNonzero hp
  have hs := Representation.card_inv_mul_sum_char_eq_finrank ρ
  rw [hzero, Nat.cast_zero] at hs
  have hz := (mul_eq_zero.mp hs).resolve_left (inv_ne_zero hp)
  obtain ⟨ι, fi, a, ha⟩ := character_real_corr ρ
  have h : (∑ i, (∑ g, a i g) ^ 2) = 0 := by
    have u := congrArg Complex.re hz
    simp only [Complex.re_sum, ha, Complex.zero_re] at u
    rw [Finset.sum_comm] at u
    simpa only [sum_realCorr] using u
  refine ⟨ι, fi, a, fun i => ?_, fun σ => Complex.ext ?_ ?_⟩
  · have hi := Finset.single_le_sum (f := fun j => (∑ g, a j g)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [h] at hi
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  · exact ha σ
  · exact hr σ

def uniform (H : Subgroup G) (s : G) : ℝ := if s ∈ H then (Nat.card H : ℝ)⁻¹ else 0

theorem permChar_eq (H : Subgroup G) (g : G) :
    permChar H g = ↑(∑ x : G, uniform H (x⁻¹ * g * x)) := by
  rw [permChar, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x⁻¹ * g * x ∈ H <;> simp [uniform, hx]

/-- 四项差。子群可以不正规，两个子群平均算子可以不交换。 -/
theorem four_expansion (H J : Subgroup G) : RealExpansion (four H J) := by
  obtain ⟨V, va, vm, vf, ρ, hχ, hz⟩ := Conjectures.Goldbach.AlreadZetaCompositumC2 H J
  have he : ρ.character = four H J := funext hχ
  rw [← he]
  apply expansion_of_character ρ hz
  intro g
  rw [he]
  simp only [four, permChar_eq, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    sub_zero, add_zero]

theorem uniform_sum (H : Subgroup G) : ∑ g, uniform H g = 1 := by
  have hp : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [uniform, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype (fun g => g ∈ H), Nat.card_eq_fintype_card] at *
  exact mul_inv_cancel₀ hp

private theorem cross {H J : Subgroup G} (h : H ≤ J) (s : G) :
    ∑ g, uniform J (s * g) * uniform H g = uniform J s := by
  calc
    _ = ∑ g, uniform J s * uniform H g := by
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g ∈ H
      · have he : s * g ∈ J ↔ s ∈ J := by
          constructor
          · intro hs
            simpa using J.mul_mem hs (J.inv_mem (h hg))
          · exact fun hs => J.mul_mem hs (h hg)
        simp [uniform, he]
      · simp [uniform, hg]
    _ = _ := by rw [← Finset.mul_sum, uniform_sum, mul_one]

theorem corr_difference {H J : Subgroup G} (h : H ≤ J) (s : G) :
    realCorr (uniform H - uniform J) s = uniform H s - uniform J s := by
  have rev : ∑ g, uniform H (s * g) * uniform J g = uniform J s := by
    calc
      _ = ∑ g, uniform J (s⁻¹ * g) * uniform H g := by
        refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g => ?_
        simp [mul_comm]
      _ = _ := by rw [cross h]; simp [uniform]
  simp only [realCorr, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    cross h, cross (le_refl H), cross (le_refl J), rev, sub_self, sub_zero]

/-- 嵌套差。只用一个向量和它的左平移。 -/
theorem nested_expansion {H J : Subgroup G} (h : H ≤ J) : RealExpansion (nested H J) := by
  let a : G → G → ℝ := fun x g => (uniform H - uniform J) (x⁻¹ * g)
  refine ⟨G, inferInstance, a, fun x => ?_, fun σ => ?_⟩
  · have he : ∑ g, a x g = ∑ g, (uniform H - uniform J) g :=
      Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
    simp only [he, Pi.sub_apply, Finset.sum_sub_distrib, uniform_sum, sub_self]
  · rw [nested, permChar_eq, permChar_eq, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← corr_difference h]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_
    simp [a, mul_assoc]

end Goldbach.Arithmetic
end
end FileGBReal

section FileTriangleBounds
/-!
# 从实零和相关到三道问题的条件归约

换序只用每个素位上有限的提升集合和有界长度窗口。
保留分歧处的全部平均，因而不需把任一提升当作唯一。
-/

noncomputable section
namespace Goldbach.Triangle
open ArtinLSeries ArtinLSeries.RestrictMapQTheory NumberField
open ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory
open Goldbach.Quotient.Window Goldbach.Quotient Goldbach.Compositum.Continuation

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} [Fintype ι]

/-- 每一个系数都是特征标的实线性函数。这里仅需可加性。 -/
theorem sum_weight (χ : ι → Gal(E/ℚ) → ℂ) (z : ℂ) (j : PrimeIndex) :
    weight (fun g => ∑ i, χ i g) z j = ∑ i, weight (χ i) z j := by
  classical
  have ha : idealGalNcard (fun g => ∑ i, χ i g) j.1 (j.2 + 1) =
      ∑ i, idealGalNcard (χ i) j.1 (j.2 + 1) := by
    have h := asIdealIsMaximal (L := E) j.1 (j.2 + 1)
    simp only [idealGalNcard, finsum_mem_eq_finite_toFinset_sum _ h]
    rw [Finset.sum_comm, Finset.sum_div]
  simp only [weight, idealAbsNorm_4, ha, Finset.sum_mul, Finset.sum_div, Complex.re_sum]

/-- 常数按各向量的有限个常数求和，不要求统一于域、向量或高度。 -/
theorem sum_estimate {χ : ι → Gal(E/ℚ) → ℂ} (h : ∀ i, Estimate (χ i)) :
    Estimate (fun g => ∑ i, χ i g) := by
  classical
  intro z hz
  have hc (i : ι) : ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T →
      (∑ j ∈ (finite_length T).toFinset, weight (χ i) z j * (T-length j)) ≤ C*T :=
    h i z hz
  choose C hC using hc
  refine ⟨∑ i, C i, fun T hT => ?_⟩
  change (∑ j ∈ (finite_length T).toFinset, weight (fun g => ∑ i, χ i g) z j * (T-length j))
    ≤ (∑ i, C i)*T
  simp only [sum_weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => hC i T hT

/-- 唯一的算术输入。每个有限 Galois 群只要求实零和向量的相关窗上界。 -/
def RealBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (a : Gal(L/ℚ) → ℝ), ∑ g, a g = 0 → Estimate (fun g => (Arithmetic.realCorr a g : ℂ))

/-- 可仅在选定的上域检验。 -/
def VectorBound (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ (a : Gal(L/ℚ) → ℝ), ∑ g, a g = 0 → Estimate (fun g => (Arithmetic.realCorr a g : ℂ))

theorem expansion_local (bound : VectorBound E) {χ : Gal(E/ℚ) → ℂ}
    (h : Arithmetic.RealExpansion χ) : Estimate χ := by
  obtain ⟨I,_,a,ha,he⟩ := h
  have heq : χ = fun g => ∑ i, (Arithmetic.realCorr (a i) g : ℂ) := by
    ext g : 1
    rw [he g, Complex.ofReal_sum]
  rw [heq]
  exact sum_estimate (fun i => bound (a i) (ha i))

theorem expansion (bound : RealBound) {χ : Gal(E/ℚ) → ℂ}
    (h : Arithmetic.RealExpansion χ) : Estimate χ :=
  expansion_local (bound E) h

omit [IsGalois ℚ E] in
theorem perm (H : Subgroup Gal(E/ℚ)) (g : Gal(E/ℚ)) :
    subtypeToMonoidHom H (fun _ => 1) g = Arithmetic.permChar H g := by
  simp only [subtypeToMonoidHom, Arithmetic.permChar, dite_eq_ite]

theorem pair_estimate (bound : RealBound) : PairEstimate := by
  intro L _ _ _ H J h
  apply expansion bound
  have he : pair H J = Arithmetic.nested H J := by
    funext g
    simp only [pair, Arithmetic.nested, perm]
  rw [he]
  exact Arithmetic.nested_expansion h

theorem four_estimate (bound : RealBound) : FourEstimate := by
  intro L _ _ _ H J
  apply expansion bound
  have he : four H J = Arithmetic.four H J := by
    funext g
    simp only [four, Arithmetic.four, perm]
  rw [he]
  exact Arithmetic.four_expansion H J

/-- 两个显式输入同时给出四域整延拓、合成域与一般有限扩张的整商。 -/
theorem joint (supply : Supply) (bound : RealBound) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  have h : continuationStatement := continuation supply (four_estimate bound)
  exact ⟨h,compositum_iff_continuation.mpr h, fun k K _ _ _ _ _ =>
    divide supply (pair_estimate bound) k K⟩

end Goldbach.Triangle
end
end FileTriangleBounds

section FileTriangleComplex
/-!
# 只在全虚的正规上域做相关估计

把原来四个域都嵌入同一个更大的全虚正规域。C3 的诱导公式自动处理分歧，
无须逐个比较新旧 Frobenius 的选取，也不用假设底域没有实位。
-/

noncomputable section
namespace Goldbach.Triangle
open NumberField NumberField.InfinitePlace ArtinLSeries ArtinLSeries.RestrictMapQTheory
open Goldbach.Compositum.Continuation Goldbach.Quotient Goldbach.Quotient.Window
open Conjectures.Goldbach

/-- 取四次分圆扩张的正规闭包。 -/
theorem imaginary (K : Type) [Field K] [NumberField K] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (_ : IsGalois ℚ E), IsTotallyComplex E := by
  let F := CyclotomicField 4 K
  have : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.mp
    (NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
      (by decide : 2 < 4) (IsCyclotomicExtension.zeta_spec 4 K F))
  obtain ⟨E,_,_,a,_,_,hg⟩ := existsGaloisTower K F
  exact ⟨E,inferInstance,inferInstance,a,hg,isTotallyComplex_of_algebra F E⟩

variable {L E : Type} [Field L] [NumberField L] [Field E] [NumberField E]

/-- 每个群元素都可分配一个正号或负号，使两种符号数量一样。 -/
theorem even_card [IsGalois ℚ E] [IsTotallyComplex E] :
    Even (Fintype.card Gal(E/ℚ)) := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, IsTotallyComplex.finrank]
  exact even_two_mul _

def ImaginaryBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F], VectorBound F

/-- 商题只需在一个全虚上域内处理嵌套差。 -/
theorem imaginary_divide (supply : Supply) (test : ImaginaryBound)
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] :
    EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  obtain ⟨X,A,hx,ha,na⟩ := supply k
  obtain ⟨Y,B,hy,hb,nb⟩ := supply K
  obtain ⟨F, _, _, _, _, _⟩ := imaginary K
  let ak : Algebra k F := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have sub : subgroupGal K F ≤ subgroupGal k F := by
    intro g hg x
    rw [IsScalarTower.algebraMap_apply k K F]
    exact hg _
  have est : Estimate (pair (subgroupGal K F) (subgroupGal k F)) := by
    apply expansion_local (test F)
    have eq : pair (subgroupGal K F) (subgroupGal k F) =
        Arithmetic.nested (subgroupGal K F) (subgroupGal k F) := by
      funext g
      simp only [pair, Arithmetic.nested, perm]
    rw [eq]
    exact Arithmetic.nested_expansion sub
  apply (quotient_iff_half_strip hx hy).mpr
  intro z hl _
  have pos : 0 < z.re := by linarith
  rw [hx.positive_order ha pos, hy.positive_order hb pos]
  exact compare hb.1 ha.1 nb na (two_euler (L := F) ha hb) z hl
    (fun hz _ => est z hz)

/-- 合成域和交域各自的正则因子在两侧各出现两次。 -/
theorem four_euler_over [Algebra L E] [IsGalois ℚ E] (K M : IntermediateField ℚ L) {A B Z W : ℂ → ℂ}
    (ha : Regularizes ↥(K ⊔ M) A) (hb : Regularizes ↥(K ⊓ M) B)
    (hk : Regularizes K Z) (hm : Regularizes M W) (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (artinLSeries_6 (four (subgroupGal_2 K E) (subgroupGal_2 M E)) s) *
      (Z*W) s = (A*B) s := by
  unfold four
  rw [Pi.mul_apply, Pi.mul_apply, hk.2 _ hs, hm.2 _ hs, ha.2 _ hs, hb.2 _ hs,
    dedekindZetaEqExp_3 (M := E) (K ⊔ M) hs, dedekindZetaEqExp_3 (M := E) (K ⊓ M) hs,
    dedekindZetaEqExp_3 (M := E) K hs, dedekindZetaEqExp_3 (M := E) M hs,
    subgroupGalIdentity_3, subgroupGalIdentity_2,
    subIdentity_204 _ _ hs, addIdentity_984 _ _ hs, addIdentity_984 _ _ hs]
  have alg (a b c d r : ℂ) :
      Complex.exp (a+b-(c+d)) * (r*Complex.exp c * (r*Complex.exp d)) =
        r*Complex.exp a * (r*Complex.exp b) := by
    rw [mul_mul_mul_comm r (Complex.exp c) r, mul_mul_mul_comm r (Complex.exp a) r,
      ← Complex.exp_add, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add, sub_add_cancel]
  exact alg _ _ _ _ _

/-- 先独立验证零阶，再接无穷位的两条签名不等式。 -/
theorem imaginary_four [IsGalois ℚ L] (supply : Supply) (test : ImaginaryBound)
    (K M : IntermediateField ℚ L) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  obtain ⟨X,A,hx,ha,na⟩ := supply ↥(K ⊔ M)
  obtain ⟨Y,B,hy,hb,nb⟩ := supply ↥(K ⊓ M)
  obtain ⟨U,Z,hu,hk,nk⟩ := supply K
  obtain ⟨V,W,hv,hm,nm⟩ := supply M
  obtain ⟨F,_,_,_,_,_⟩ := imaginary L
  have est (H J : Subgroup Gal(F/ℚ)) : Estimate (four H J) := by
    apply expansion_local (test F)
    have eq : four H J = Arithmetic.four H J := by
      funext g
      simp only [four, Arithmetic.four, perm]
    rw [eq]
    exact Arithmetic.four_expansion H J
  apply (C4.compositum_balance K M).strip hx hy hu hv
  intro z hl _
  have pos : 0 < z.re := by linarith
  have two : 1/2 < (2 : ℂ).re := by norm_num
  rw [hx.positive_order ha pos, hy.positive_order hb pos,
    hu.positive_order hk pos, hv.positive_order hm pos,
    ← analyticOrderNatAt_mul (hk.1.analyticAt z) (hm.1.analyticAt z)
      (finite_order hk.1 (nk 2 two) z) (finite_order hm.1 (nm 2 two) z),
    ← analyticOrderNatAt_mul (ha.1.analyticAt z) (hb.1.analyticAt z)
      (finite_order ha.1 (na 2 two) z) (finite_order hb.1 (nb 2 two) z)]
  exact compare (ha.1.mul hb.1) (hk.1.mul hm.1)
    (fun v h => mul_ne_zero (na v h) (nb v h)) (fun v h => mul_ne_zero (nk v h) (nm v h))
    (four_euler_over (E := F) K M ha hb hk hm) z hl (fun hz _ => est _ _ z hz)

/-- 以官方 C3 在绝对收敛域内辨认要求的欧拉乘积。 -/
theorem imaginary_continuation (supply : Supply) (test : ImaginaryBound) : continuationStatement := by
  classical
  unfold continuationStatement
  intro E V _ _ _ _ _ _ K M ρ π euler hχ _
  obtain ⟨g,hg,hgval⟩ := imaginary_four supply test K M
  obtain ⟨P,hP,hprod⟩ := (product_iff_agrees ρ (eulerValue ρ)).2 (fun _ _ => rfl)
  have he := AlreadZetaCompositumC3 K M ρ hχ P (eulerValue ρ) hP hprod
  refine ⟨P,g,hg,hP,fun s hs => ?_⟩
  have hval : eulerValue ρ s = g s :=
    mul_right_cancel₀ (mul_ne_zero (zeta_ne_zero_of_subfield K hs)
      (zeta_ne_zero_of_subfield M hs)) ((he s hs).trans (hgval s hs).symm)
  rw [← hval]
  exact hprod s hs

/-- 两个显式输入同时给出四域整延拓、合成域与一般有限扩张的整商。 -/
theorem imaginary_joint (supply : Supply) (bound : ImaginaryBound) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  have h : continuationStatement := imaginary_continuation supply bound
  exact ⟨h,compositum_iff_continuation.mpr h, fun k K _ _ _ _ _ =>
    imaginary_divide supply bound k K⟩

end Goldbach.Triangle
end
end FileTriangleComplex

section FileTriangleWeight
/-!
# 用纯实的有限平均表达三条问题共用的算术输入

每一项的权由素理想的对数、固定虚部的余弦和所有局部提升的平均给出。
第一个正长度至少是二的自然对数。这允许在上界中留常数项。
-/

noncomputable section
namespace Goldbach.Triangle
open NumberField IsDedekindDomain ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory
open ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory
open Goldbach.Quotient.Window Goldbach.Quotient Goldbach.Compositum.Continuation

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

abbrev Place := HeightOneSpectrum (𝓞 ℚ)
def logNorm (v : Place) : ℝ := Real.log (Ideal.absNorm v.asIdeal)

theorem log_min (v : Place) : Real.log 2 ≤ logNorm v :=
  Real.log_le_log (by norm_num) (by exact_mod_cast EulerProduct.idealBound_36 v)

theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem length_min (i : PrimeIndex) : Real.log 2 ≤ length i := by
  have h := log_min i.1
  change Real.log 2 ≤ ((i.2 : ℝ) + 1) * logNorm i.1
  exact h.trans (le_mul_of_one_le_left (log_two_pos.le.trans h) (by simp))

omit [IsGalois ℚ E] in
/-- 将一个次幂的复权改写成对数形式。 -/
theorem weight_eq (χ : Gal(E/ℚ) → ℂ) (ρ : ℂ) (i : PrimeIndex) :
    weight χ ρ i = logNorm i.1 *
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
    field_simp
  unfold weight logNorm
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- C3 用素理想与提升的全部合法配对。在分歧处同样按集合基数归一化。 -/
def localMean (f : Gal(E/ℚ) → ℝ) (i : PrimeIndex) : ℝ :=
  let F := (asIdealIsMaximal (L := E) i.1 (i.2+1)).toFinset
  (∑ q ∈ F, f q.2) / (F.card : ℝ)

theorem mean_cast (f : Gal(E/ℚ) → ℝ) (i : PrimeIndex) :
    (localMean f i : ℂ) = idealGalNcard (fun g => (f g : ℂ)) i.1 (i.2+1) := by
  have h := asIdealIsMaximal (L := E) i.1 (i.2+1)
  simp only [idealGalNcard, finsum_mem_eq_finite_toFinset_sum _ h,
    Set.ncard_eq_toFinset_card _ h, localMean, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

def oscillation (γ d : ℝ) : ℝ := Real.exp (-d/2) * Real.cos (γ*d)

def coeff (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (i : PrimeIndex) : ℝ :=
  logNorm i.1 * (localMean f i * oscillation γ (length i))

theorem weight_real (f : Gal(E/ℚ) → ℝ) {z : ℂ} (hz : z.re = 1/2) (i : PrimeIndex) :
    weight (fun g => (f g : ℂ)) z i = coeff f z.im i := by
  rw [weight_eq, ← mean_cast, Complex.re_ofReal_mul, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, hz,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, zero_add, neg_mul,
    Real.cos_neg, coeff, oscillation]
  rw [show -(1/2 * length i) = -length i / 2 by ring]

def shortSum (f : Gal(E/ℚ) → ℝ) (γ T : ℝ) : ℝ :=
  ∑ i ∈ (finite_length T).toFinset, coeff f γ i * (T-length i)

theorem short_empty (f : Gal(E/ℚ) → ℝ) (γ T : ℝ) (ht : T < Real.log 2) :
    shortSum f γ T = 0 := by
  unfold shortSum
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : length i ≤ T := (Set.Finite.mem_toFinset _).mp hi
  exact (ht.not_ge ((length_min i).trans hi')).elim

def RealTest (f : Gal(E/ℚ) → ℝ) : Prop :=
  ∀ γ : ℝ, ∃ C : ℝ, ∀ T : ℝ, Real.log 2 ≤ T → shortSum f γ T ≤ C*(1+T)

theorem test_estimate {f : Gal(E/ℚ) → ℝ} (h : RealTest f) :
    Estimate (fun g => (f g : ℂ)) := by
  intro z hz
  obtain ⟨C,hC⟩ := h z.im
  have hlog := log_two_pos
  refine ⟨|C| *(1+1/Real.log 2), fun T hT => ?_⟩
  change (∑ i ∈ (finite_length T).toFinset,
    weight (fun g => (f g : ℂ)) z i * (T-length i)) ≤ _
  simp only [weight_real f hz]
  change shortSum f z.im T ≤ _
  rcases lt_or_ge T (Real.log 2) with hsmall | hbig
  · rw [short_empty _ _ _ hsmall]
    positivity
  calc
    _ ≤ C*(1+T) := hC T hbig
    _ ≤ |C| *(1+T) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| *(1+1/Real.log 2)*T := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hg : 1 ≤ T / Real.log 2 := (one_le_div hlog).mpr hbig
      calc
        1+T ≤ T / Real.log 2 + T := add_le_add hg le_rfl
        _ = _ := by ring

/-- 实数版本只需偶阶群，允许常数随域、实向量与频率而变。 -/
def EvenTest : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    Even (Fintype.card Gal(F/ℚ)) →
    ∀ (a : Gal(F/ℚ) → ℝ), ∑ g, a g = 0 → RealTest (Arithmetic.realCorr a)

theorem real_joint (supply : Supply) (test : EvenTest) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  apply imaginary_joint supply
  intro F _ _ _ _ a ha
  exact test_estimate (test F even_card a ha)

end Goldbach.Triangle
end
end FileTriangleWeight
