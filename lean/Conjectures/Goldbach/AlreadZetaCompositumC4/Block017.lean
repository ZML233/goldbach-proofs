import Conjectures.Goldbach.AlreadZetaCompositumC4.Block016
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block014
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block015
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Fold

section FileRieszSaw
/-!
SPDX-License-Identifier: Apache-2.0

# 极限乘积的周期原函数与实区间增量

对数乘积只需单位区间上的一致余项及开区间连续性。
所有实区间都可跨过任意多个整点。端点的具体取值不影响积分。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Kummer
open Real MeasureTheory Filter Set
open scoped Topology Interval ArithmeticFunction.vonMangoldt

def wrap (f : ℝ → ℝ) (t : ℝ) := f (Int.fract t)
def corrected (F : ℝ → ℝ) (t : ℝ) := F t - saw t * dConst

structure SheetLimit (F : ℝ → ℝ) : Prop where
  near : ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0:ℝ) 1, |sheet N t - F t| ≤ 1 / (N:ℝ)
  int : IntervalIntegrable F volume 0 1
  cont : ContinuousOn F (Ioo 0 1)
  odd : ∀ t : ℝ, F (1-t) = -F t

namespace SheetLimit
variable {F : ℝ → ℝ} (h : SheetLimit F)
include h

theorem sc_error (k N : ℕ) (hN : 0 < N) :
    |sc k (sheet N) - sc k F| ≤ 1 / (N : ℝ) := by
  rw [← sc_sub k (sheet_int N) h.int, sc, ← Real.norm_eq_abs]
  have hle : ∀ t ∈ Ι (0:ℝ) 1, ‖(sheet N t - F t) * sine k t‖ ≤ 1 / (N:ℝ) := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (h.near N hN t (Ioc_subset_Icc_self ht))
  simpa only [sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => (sheet N t - F t) * sine k t) hle)

theorem sc_limit (k : ℕ) : Tendsto (fun n : ℕ => sc k (sheet n)) atTop (𝓝 (sc k F)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Real.dist_eq]
  exact h.sc_error k n hn

theorem sine_value (k : ℕ) (hk : 0 < k) :
    freq k * sc k F = dConst + log k := by
  have he := tendsto_nhds_unique ((h.sc_limit k).const_mul (freq k)) (sheet_limit k hk)
  rw [he, dConst, log_mul (by positivity) (by positivity), add_assoc]

theorem moments : Moments (corrected F) where
  int := h.int.sub ((saw_cont.intervalIntegrable _ _).mul_const _)
  cont := h.cont.sub (saw_cont.mul continuous_const).continuousOn
  odd t := by
    rw [corrected, corrected, h.odd]
    unfold saw
    ring
  test k hk := by
    have he := sc_sub k h.int ((saw_cont.intervalIntegrable _ _).mul_const dConst)
    change sc k (corrected F) = _ at he
    rw [he, sc_scale, mul_sub, h.sine_value k hk, ← mul_assoc, saw_sc k hk]
    ring

end SheetLimit

theorem periodic_wrap (f : ℝ → ℝ) : Function.Periodic (wrap f) 1 := by
  intro t
  rw [wrap, wrap, Int.fract_add_one]

theorem wrap_int {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (a b : ℝ) :
    IntervalIntegrable (wrap f) volume a b := by
  refine (periodic_wrap f).intervalIntegrable₀ one_ne_zero ?_ a b
  refine hf.congr_uIoo ?_
  rw [uIoo_of_le zero_le_one]
  intro t ht
  rw [wrap, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]

theorem wrap_unit (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    prim (wrap f) x = prim f x := by
  apply intervalIntegral.integral_congr_Ioo_of_le hx.1
  intro t ht
  rw [wrap, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2.trans_le hx.2⟩]

theorem wrap_prim {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (he : prim f 1 = 0) (x : ℝ) : prim (wrap f) x = prim f (Int.fract x) := by
  have hp : Function.Periodic (prim (wrap f)) 1 := by
    intro t
    have hd := (periodic_wrap f).intervalIntegral_add_eq_add 0 t (wrap_int hf)
    rw [zero_add] at hd
    change prim (wrap f) (t+1) = prim (wrap f) t + prim (wrap f) 1 at hd
    rwa [wrap_unit _ ⟨zero_le_one, le_rfl⟩, he, add_zero] at hd
  rw [← hp.sub_int_mul_eq (x := x) ⌊x⌋, mul_one]
  exact wrap_unit f ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

theorem trap_step (n : ℕ) (x : ℝ) : trap (n*Int.fract x) = trap (n*x) := by
  have he : (n:ℝ)*Int.fract x = n*x - (↑((n:ℤ) * ⌊x⌋) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [he, trap, Int.fract_sub_intCast, trap]

theorem marked (F : ℝ → ℝ) (t : ℝ) :
    wrap (corrected F) t = F (Int.fract t) - dConst * rho t := by
  rw [wrap, corrected, saw, rho, mul_comm _ dConst]

theorem general_real {f : ℝ → ℝ} (h : Moments f) (x : ℝ) :
    prim (wrap f) x = ∑' n : ℕ, Λ n / (n:ℝ)^2 * trap (n*x) := by
  rw [wrap_prim h.int h.ends, h.identity ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
  apply tsum_congr
  intro n
  rw [trap_step]

theorem trap_bound (x : ℝ) : |trap x| ≤ 1/8 := by
  have hl := Int.fract_nonneg x
  have hu := (Int.fract_lt_one x).le
  unfold trap
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) (by norm_num))]
  nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

theorem primitive_saw {x : ℝ} (hx : 0 ≤ x) :
    prim saw x = x * (1-x) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => u * (1-u) / 2) (saw t) t := by
    rw [show saw t = (1 * (1-t) + t * (-1)) / 2 by unfold saw; ring]
    exact ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).div_const 2
  rw [prim, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (show ContinuousOn (fun u : ℝ => u * (1-u) / 2) (Icc 0 x) by fun_prop)
    (fun t _ => hd t) (saw_cont.intervalIntegrable _ _)]
  ring

theorem primitive_rho (x : ℝ) : prim rho x = trap x := by
  have hz : prim saw 1 = 0 := by rw [primitive_saw zero_le_one]; norm_num
  change prim (wrap saw) x = _
  rw [wrap_prim (saw_cont.intervalIntegrable _ _) hz, primitive_saw (Int.fract_nonneg _), trap]

theorem rho_int (a b : ℝ) : IntervalIntegrable rho volume a b :=
  wrap_int (saw_cont.intervalIntegrable _ _) a b

theorem rho_segment (a b : ℝ) :
    (∫ t in a..b, rho t) = trap b - trap a := by
  rw [← primitive_rho, ← primitive_rho, prim, prim,
    intervalIntegral.integral_interval_sub_left (rho_int 0 b) (rho_int 0 a)]

theorem line_int {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    {w : ℝ} (hw : w ≠ 0) (r a b : ℝ) :
    IntervalIntegrable (fun t => f (w*t-r)) volume a b := by
  have h := (hf (w*a-r) (w*b-r)).comp_sub_right r
  rw [sub_add_cancel, sub_add_cancel] at h
  simpa only [mul_div_cancel_left₀ _ hw] using h.comp_mul_left (c := w)

theorem line_value {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    {w : ℝ} (hw : w ≠ 0) (r a b : ℝ) :
    (∫ t in a..b, f (w*t-r)) = w⁻¹ * (prim f (w*b-r) - prim f (w*a-r)) := by
  rw [prim, prim, intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)]
  simp only [sub_eq_add_neg, intervalIntegral.integral_comp_mul_add f hw (-r), smul_eq_mul]

def pitch (w r : ℝ) (n : ℕ) (u : ℝ) := Λ n / n * rho (n*(w*u-r))

def block (w r a b : ℝ) (n : ℕ) :=
  w⁻¹ * (Λ n / (n:ℝ)^2) * (trap (n*(w*b-r)) - trap (n*(w*a-r)))

def ceiling (w : ℝ) (n : ℕ) := w⁻¹ * (Λ n / (n:ℝ)^2)

theorem ceiling_pos {w : ℝ} (hw : 0 < w) (n : ℕ) : 0 ≤ ceiling w n :=
  mul_nonneg (inv_nonneg.mpr hw.le)
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))

theorem ceiling_sum (w : ℝ) : Summable (ceiling w) :=
  summable_Lambda_sq.mul_left w⁻¹

theorem block_bound {w : ℝ} (hw : 0 < w) (r a b : ℝ) (n : ℕ) :
    |block w r a b n| ≤ ceiling w n := by
  change |ceiling w n * (trap (n*(w*b-r)) - trap (n*(w*a-r)))| ≤ _
  rw [abs_mul, abs_of_nonneg (ceiling_pos hw n)]
  apply mul_le_of_le_one_right (ceiling_pos hw n)
  apply (abs_sub _ _).trans
  linarith [trap_bound (n*(w*b-r)), trap_bound (n*(w*a-r))]

theorem block_sum {w : ℝ} (hw : 0 < w) (r a b : ℝ) :
    Summable (block w r a b) :=
  (ceiling_sum w).of_norm_bounded (by
    intro n
    rw [Real.norm_eq_abs]
    exact block_bound hw r a b n)

theorem pitch_int {w : ℝ} (hw : 0 < w) (r a b : ℝ) (n : ℕ) :
    IntervalIntegrable (pitch w r n) volume a b := by
  by_cases hn : n = 0
  · simp only [hn, show pitch w r 0 = fun _ => 0 by funext u; simp [pitch] ]
    exact intervalIntegrable_const
  have he : pitch w r n = fun t => Λ n / n * rho (((n:ℝ)*w)*t - n*r) := by
    funext t
    simp only [pitch, mul_sub, mul_assoc]
  rw [he]
  exact (line_int rho_int (by positivity : (n:ℝ)*w ≠ 0) (n*r) a b).const_mul _

theorem pitch_value {w : ℝ} (hw : 0 < w) (r a b : ℝ) (n : ℕ) :
    (∫ t in a..b, pitch w r n t) = block w r a b n := by
  by_cases hn : n = 0
  · simp [hn, pitch, block]
  have he : pitch w r n = fun t => Λ n / n * rho (((n:ℝ)*w)*t - n*r) := by
    funext t
    simp only [pitch, mul_sub, mul_assoc]
  rw [he, intervalIntegral.integral_const_mul,
    line_value rho_int (by positivity : (n:ℝ)*w ≠ 0), primitive_rho, primitive_rho, block]
  rw [mul_assoc (n : ℝ) w b, mul_assoc (n : ℝ) w a, ← mul_sub, ← mul_sub]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem one_summable (x : ℝ) :
    Summable (fun n : ℕ => Λ n / (n:ℝ)^2 * trap (n*x)) := by
  apply summable_Lambda_sq.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg
    ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))]
  exact mul_le_of_le_one_right (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))
    ((trap_bound _).trans (by norm_num))

theorem full_value {f : ℝ → ℝ} (h : Moments f) {w : ℝ} (hw : 0 < w) (r a b : ℝ) :
    (∫ u in a..b, wrap f (w*u-r)) = ∑' n, block w r a b n := by
  rw [line_value (wrap_int h.int) hw.ne', general_real h, general_real h,
    ← (one_summable _).tsum_sub (one_summable _), ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold block
  ring

/-!
SPDX-License-Identifier: Apache-2.0

# 随积分变量移动的截断

先把每个频率的上限移到实变量上。区间无论多长，
这一项的积分都由同一个可和序列控制。逐项最终稳定。
-/

open Real MeasureTheory Filter Set
open scoped Topology Interval ArithmeticFunction.vonMangoldt

def indices (X a : ℝ) := Finset.Icc 1 ⌊X/a⌋₊

def gated (w r X : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Iic (X/n)).indicator (pitch w r n)

def portion (w r a b X : ℝ) (n : ℕ) := ∫ t in a..b, gated w r X n t

theorem mem_indices {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (X : ℝ) :
    n ∈ indices X a ↔ a ≤ X / n := by
  rw [indices, Finset.mem_Icc, Nat.le_floor_iff' hn.ne', and_iff_right (show 1 ≤ n from hn),
    le_div_iff₀ ha, le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n), mul_comm]

theorem nested {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (X : ℝ) :
    indices X t ⊆ indices X a := by
  intro n hn
  have h : 0 < n := (Finset.mem_Icc.mp hn).1
  exact (mem_indices h ha X).mpr
    (hat.trans ((mem_indices h (ha.trans_le hat) X).mp hn))

theorem gated_sum (w r X : ℝ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    S (X/t) (w*t-r) = ∑ n ∈ indices X a, gated w r X n t := by
  calc
    _ = ∑ n ∈ indices X t, gated w r X n t := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hp : 0 < n := (Finset.mem_Icc.mp hn).1
      have ht : t ∈ Iic (X/n) := (mem_indices hp (ha.trans_le hat) X).mp hn
      rw [gated, indicator_of_mem ht]
      rfl
    _ = _ := by
      apply Finset.sum_subset (nested ha hat X)
      intro n hn hn'
      have hp : 0 < n := (Finset.mem_Icc.mp hn).1
      have ht : t ∉ Iic (X/n) := mt (mem_indices hp (ha.trans_le hat) X).mpr hn'
      exact indicator_of_notMem ht _

theorem gated_int {w : ℝ} (hw : 0 < w) (r X : ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (gated w r X n) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((pitch_int hw r a b n).1).indicator measurableSet_Iic

theorem piece_int {w : ℝ} (hw : 0 < w) (r X : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => S (X/t) (w*t-r)) volume a b := by
  have ht := IntervalIntegrable.sum (indices X a)
    (f := gated w r X) (fun n _ => gated_int hw r X n hab)
  refine (intervalIntegrable_congr ?_).mpr ht
  rw [uIoc_of_le hab]
  intro t ht'
  simp only [Finset.sum_apply]
  exact gated_sum w r X ha ht'.1.le

theorem portion_zero (w r X : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℕ}
    (hn : n ∉ indices X a) : portion w r a b X n = 0 := by
  rw [portion, intervalIntegral.integral_of_le hab, gated, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic]
  rcases n.eq_zero_or_pos with h | h
  · simp [h, pitch]
  have hlt := lt_of_not_ge (mt (mem_indices h ha X).mpr hn)
  rw [Ioc_eq_empty (not_lt.mpr (le_trans (min_le_right b _) hlt.le)), setIntegral_empty]

theorem truncated (w r X : ℝ) (hw : 0 < w) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, S (X/t) (w*t-r)) = ∑' n, portion w r a b X n := by
  rw [tsum_eq_sum (s := indices X a) (fun n hn => portion_zero w r X ha hab hn)]
  unfold portion
  rw [← intervalIntegral.integral_finsetSum
    (s := indices X a) (f := gated w r X) (fun n _ => gated_int hw r X n hab)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun _ ht => gated_sum w r X ha ht.1

theorem portion_bound {w : ℝ} (hw : 0 < w) (r X : ℝ) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    |portion w r a b X n| ≤ ceiling w n := by
  rw [portion, intervalIntegral.integral_of_le hab, gated, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic]
  rcases le_total a (min b (X/n)) with h | h
  · rw [← intervalIntegral.integral_of_le h, pitch_value hw]
    exact block_bound hw _ _ _ _
  · rw [Ioc_eq_empty (not_lt.mpr h), setIntegral_empty, abs_zero]
    exact ceiling_pos hw n

theorem portion_limit {w : ℝ} (hw : 0 < w) (r : ℝ) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Tendsto (fun X : ℝ => portion w r a b X n) atTop (𝓝 (block w r a b n)) := by
  rcases n.eq_zero_or_pos with h | h
  · subst n
    simp [portion, gated, pitch, block, Set.indicator]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (b * n)] with X hX
  have hb : b ≤ X / n := (le_div_iff₀ (Nat.cast_pos.mpr h : (0:ℝ) < n)).mpr hX
  rw [portion, intervalIntegral.integral_of_le hab, gated, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, min_eq_left hb, ← intervalIntegral.integral_of_le hab, pitch_value hw]

theorem portion_guard {w : ℝ} (hw : 0 < w) (r X : ℝ) {a b : ℝ} (hab : a ≤ b) :
    |∑' n, portion w r a b X n| ≤ ∑' n, ceiling w n := by
  have h : ∀ n, ‖portion w r a b X n‖ ≤ ceiling w n := by
    intro n
    rw [Real.norm_eq_abs]
    exact portion_bound hw _ _ hab n
  have hs := (ceiling_sum w).of_norm_bounded h
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum h (ceiling_sum w))

theorem block_guard {w : ℝ} (hw : 0 < w) (r a b : ℝ) :
    |∑' n, block w r a b n| ≤ ∑' n, ceiling w n := by
  have hs := block_sum hw r a b
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  exact hs.norm.tsum_le_tsum (by intro n; rw [Real.norm_eq_abs]; exact block_bound hw _ _ _ n)
    (ceiling_sum w)

def difference (F : ℝ → ℝ) (w r X u : ℝ) :=
  periodicDiff F (X/u) (Int.fract (w*u-r))

theorem difference_eq (F : ℝ → ℝ) (w r X t : ℝ) :
    difference F w r X t = wrap (corrected F) (w*t-r) - S (X/t) (w*t-r) := by
  rw [difference, periodicDiff, marked]
  have he : rho (Int.fract (w*t-r)) = rho (w*t-r) := by simp [rho]
  rw [he]
  simp only [S, rho_fract]

namespace SheetLimit
variable {F : ℝ → ℝ} (h : SheetLimit F)
include h

theorem unweighted_int {w : ℝ} (hw : 0 < w) (r X : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (difference F w r X) volume a b := by
  rw [show difference F w r X = fun t =>
      wrap (corrected F) (w*t-r) - S (X/t) (w*t-r) from funext (difference_eq F w r X)]
  exact (line_int (wrap_int h.moments.int) hw.ne' r a b).sub (piece_int hw r X ha hab)

theorem unweighted_sum {w : ℝ} (hw : 0 < w) (r X : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, difference F w r X t) =
      (∑' n, block w r a b n) - ∑' n, portion w r a b X n := by
  simp only [difference_eq]
  rw [intervalIntegral.integral_sub (line_int (wrap_int h.moments.int) hw.ne' r a b)
    (piece_int hw r X ha hab), full_value h.moments hw, truncated w r X hw ha hab]

theorem unweighted_bound {w : ℝ} (hw : 0 < w) (r X : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, difference F w r X t| ≤ 2 * ∑' n, ceiling w n := by
  rw [h.unweighted_sum hw r X ha hab]
  apply (abs_sub _ _).trans
  linarith [block_guard hw r a b, portion_guard hw r X hab]

theorem unweighted_limit {w : ℝ} (hw : 0 < w) (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X : ℝ => ∫ t in a..b, difference F w r X t) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence (bound := ceiling w)
    (f := fun X : ℝ => portion w r a b X) (g := block w r a b)
    (ceiling_sum w) (portion_limit hw r hab)
    (Eventually.of_forall fun X n => by
      rw [Real.norm_eq_abs]
      exact portion_bound hw r X hab n)
  have h' := ht.const_sub (∑' n, block w r a b n)
  rw [sub_self] at h'
  exact h'.congr (fun X => (h.unweighted_sum hw r X ha hab).symm)

end SheetLimit
open Goldbach.Cubic.Period.Arch

theorem actual_limit : SheetLimit Density.F where
  near := fun _ hN _ ht => Density.sheet_error hN ht
  int := Density.F_integrable
  cont := Density.F_continuousOn
  odd := Density.F_symm

theorem actual_identity (x : ℝ) :
    (∫ t in (0:ℝ)..x, Density.F (Int.fract t) - dConst * rho t) =
      ∑' n : ℕ, Λ n / (n:ℝ)^2 * trap (n*x) := by
  simp only [← marked]
  exact general_real actual_limit.moments x

theorem actual_truncation {w : ℝ} (hw : 0 < w) (r : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X : ℝ => ∫ u in a..b, periodicDiff Density.F (X/u)
      (Int.fract (w*u-r))) atTop (𝓝 0) :=
  actual_limit.unweighted_limit hw r ha hab

theorem signed_control {w : ℝ} (hw : 0 < w) (z : ℝ) :
    Pairing.Control (difference Density.F w z) (2 * ∑' n, ceiling w n) where
  int := fun X _ _ ha hab => actual_limit.unweighted_int hw z X ha hab
  bound := fun X _ _ ha hab => actual_limit.unweighted_bound hw z X ha hab
  lim := fun _ _ ha hab => actual_limit.unweighted_limit hw z ha hab

end Goldbach.Carry.Cyc.Kummer

/-!
SPDX-License-Identifier: Apache-2.0

# 从严格截断到周期误差的加权传递

对给定的测试左端 c，先把与标签和相位无关的非负上界积分，再令 X 增大。
这一步不交换依赖于 X 的零测例外集和极限。允许测试函数也随截断而变。
-/
namespace Goldbach.Carry.Cyc.Transfer

open MeasureTheory Filter Real
open scoped Topology Classical

variable {M : ℕ} [Fact M.Prime] {α β c X u : ℝ}

def head (α β : ℝ) : ℝ := 10/width α β
def slope (M : ℕ) : ℝ := 15 + log M / ((M:ℝ)-1) * M

theorem spread (M : ℕ) (α β u X : ℝ) :
    budget M α β u X = head α β / X + slope M * (u/X) := by
  unfold budget head slope
  rw [div_mul_eq_div_div]
  ring

theorem small (M : ℕ) (α β u : ℝ) :
    Tendsto (fun X => budget M α β u X) atTop (𝓝 0) := by
  simp only [spread]
  have h₁ : Tendsto (fun X : ℝ => head α β / X) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have h₂ : Tendsto (fun X : ℝ => u/X) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  simpa only [mul_zero,zero_add] using h₁.add (h₂.const_mul (slope M))

theorem control (M : ℕ) (α β : ℝ) (hu : 0 < u) (hx : u < X) (hX : 1 ≤ X) :
    |budget M α β u X| ≤ |head α β| + |slope M| := by
  rw [spread]
  have hp := hu.trans hx
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hp]
    exact div_le_self (abs_nonneg _) hX
  · rw [abs_mul,abs_of_pos (div_pos hu hp)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr hx.le)

theorem scal_eq (R : ℝ) : scalarRest R = -Mertens.error R / 2 := by
  unfold scalarRest Mertens.error
  ring

def envelope (M : ℕ) (α β c X : ℝ) :=
  (Set.Ioo c X).indicator (fun u : ℝ =>
    (|budget M α β u X| + |scalarRest (X/u)|) / u^2)

theorem measurable (M : ℕ) (α β c X : ℝ) : Measurable (envelope M α β c X) := by
  have hb : Measurable (fun u => budget M α β u X) := by
    simp only [spread]
    fun_prop
  have hs : Measurable (fun u : ℝ => scalarRest (X/u)) := by
    simp only [scal_eq]
    exact (Mertens.meas.comp (measurable_const.div measurable_id)).neg.div_const _
  exact ((hb.abs.add hs.abs).div (measurable_id.pow_const 2)).indicator measurableSet_Ioo

theorem point (M : ℕ) (α β : ℝ) (hc : 0 < c) (u : ℝ) :
    Tendsto (fun X : ℝ => envelope M α β c X u) atTop (𝓝 0) := by
  by_cases h : c < u
  · have hs : Tendsto (fun X : ℝ => scalarRest (X/u)) atTop (𝓝 0) := by
      simp only [scal_eq]
      simpa only [Function.comp_def,id_eq,neg_zero,zero_div] using
        (Mertens.vanish.comp (tendsto_id.atTop_div_const (hc.trans h))).neg.div_const (2:ℝ)
    have ht := ((small M α β u).abs.add hs.abs).div_const (u^2)
    simp only [abs_zero,zero_add,zero_div] at ht
    exact ht.congr' ((eventually_gt_atTop u).mono fun X hx =>
      (Set.indicator_of_mem (show u ∈ Set.Ioo c X from ⟨h,hx⟩) _).symm)
  · simp [envelope,Set.indicator,h]

theorem major (M : ℕ) (α β : ℝ) (hc : 0 < c) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ X : ℝ, 1 ≤ X → ∀ u, ‖envelope M α β c X u‖ ≤ g u := by
  obtain ⟨C,hC,h⟩ := Mertens.bounded
  let B := |head α β| + |slope M| + C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨_,Mertens.majorant hc B,?_⟩
  intro X hX u
  by_cases ht : u ∈ Set.Ioo c X
  · have hu := hc.trans ht.1
    have hh : |scalarRest (X/u)| ≤ C := by
      rw [scal_eq,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [h (X/u) ((one_le_div hu).mpr ht.2.le)]
    rw [envelope,Set.indicator_of_mem ht,
      Set.indicator_of_mem (show u ∈ Set.Ioi c from ht.1),Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (|budget M α β u X| + |scalarRest (X/u)|) / u^2 by positivity)]
    exact div_le_div_of_nonneg_right (add_le_add (control M α β hu ht.2 hX) hh) (sq_nonneg _)
  · rw [envelope,Set.indicator_of_notMem ht,norm_zero]
    by_cases hy : u ∈ Set.Ioi c
    · rw [Set.indicator_of_mem hy]
      exact div_nonneg hB (sq_nonneg _)
    · rw [Set.indicator_of_notMem hy]

theorem integrable (M : ℕ) (α β : ℝ) (hc : 0 < c) (hX : 1 ≤ X) :
    Integrable (envelope M α β c X) := by
  obtain ⟨g,hg,h⟩ := major M α β hc
  exact hg.mono' (measurable M α β c X).aestronglyMeasurable
    (Eventually.of_forall (h X hX))

theorem negligible (M : ℕ) (α β : ℝ) (hc : 0 < c) :
    Tendsto (fun X => ∫ u, envelope M α β c X u) atTop (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := major M α β hc
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := (atTop:Filter ℝ)) (F := envelope M α β c)
    (f := fun _ => (0:ℝ)) g
    (Eventually.of_forall fun X => (measurable M α β c X).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun X hX => Eventually.of_forall (h X hX)) hg
    (Eventually.of_forall (point M α β hc))
  rwa [integral_zero] at ht

def charge (F : ℝ → ℝ) (j : (ZMod M)ˣ) (α β X u : ℝ) :=
  archForm F j α β u + rawPart j α β u X

def noise (F : ℝ → ℝ) (j : (ZMod M)ˣ) (α β X u : ℝ) :=
  phases j α β u (periodicDiff F (X/u))

def test (w f : ℝ → ℝ) (u : ℝ) := w u * f u / u^2

theorem bound_ae (F : ℝ → ℝ) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hc : 0 < c) (hX : 1 ≤ X) (ht : 1 ≤ width α β * X)
    {w : ℝ → ℝ} (hw : ∀ u, c < u → u < X → |w u| ≤ 1) :
    ∀ᵐ u : ℝ, ‖(Set.Ioo c X).indicator
      (test w (charge F j α β X - noise F j α β X)) u‖ ≤ envelope M α β c X u := by
  filter_upwards [raw_reduce_ae F j hb ha (zero_lt_one.trans_le hX) ht] with u h
  by_cases hx : u ∈ Set.Ioo c X
  · have h₁ : |charge F j α β X u - (scalarRest (X/u) + noise F j α β X u)| ≤
        budget M α β u X := h (hc.trans hx.1) hx.2
    have h₂ : |charge F j α β X u - noise F j α β X u| ≤
        |budget M α β u X| + |scalarRest (X/u)| := by
      rw [show charge F j α β X u - noise F j α β X u =
        charge F j α β X u - (scalarRest (X/u) + noise F j α β X u) + scalarRest (X/u) by ring]
      exact (abs_add_le _ _).trans (add_le_add (h₁.trans (le_abs_self _)) le_rfl)
    rw [envelope,Set.indicator_of_mem hx,Set.indicator_of_mem hx,test,Pi.sub_apply,
      Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg u),abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (hw u hx.1 hx.2)).trans h₂) (sq_nonneg _)
  · rw [envelope,Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,norm_zero]

theorem total (F : ℝ → ℝ) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hc : 0 < c) (w : ℝ → ℝ → ℝ) (hw : ∀ X u, c < u → u < X → |w X u| ≤ 1) :
    Tendsto (fun X => ∫ u in Set.Ioo c X,
      test (w X) (charge F j α β X - noise F j α β X) u) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (negligible M α β hc)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/width α β)] with X hX ht
  rw [← integral_indicator measurableSet_Ioo]
  have hwX : 1 ≤ width α β * X := by
    rw [mul_comm]
    exact (div_le_iff₀ (width_pos hb ha)).mp ht
  exact norm_integral_le_of_norm_le (integrable M α β hc hX)
    (bound_ae F j hb ha hc hX hwX (hw X))

end Goldbach.Carry.Cyc.Transfer
end
end FileRieszSaw

section FileCPSlice
/-!
# 半直线和单片

半直线取闭左端点以保留所有计数恒等式。只有向积分转移时才舍去单点。
允许 c 取任意实数，即使区间跨过零点，所有跳点仍为正。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Pairing
open Real MeasureTheory Filter Set
open scoped Topology Classical

def pair (q : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (c X : ℝ) :=
  ∫ u in Ioc c X, f u * q X u / u^2

structure Paired (q : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop where
  int : ∀ X, IntegrableOn (fun u => f u * q X u / u^2) (Ioc c X)
  lim : Tendsto (pair q f c) atTop (𝓝 0)

variable {q q' : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {C c a b t X : ℝ}

theorem Paired.open_int (p : Paired q f c) (X : ℝ) :
    IntegrableOn (fun u => f u * q X u / u^2) (Ioo c X) :=
  (p.int X).mono_set Ioo_subset_Ioc_self

theorem Paired.open_limit (p : Paired q f c) :
    Tendsto (fun X => ∫ u in Ioo c X, f u * q X u / u^2) atTop (𝓝 0) := by
  refine p.lim.congr' (Eventually.of_forall fun X => ?_)
  exact integral_Ioc_eq_integral_Ioo

theorem Paired.interval_int (p : Paired q f c) (hX : c ≤ X) :
    IntervalIntegrable (fun u => f u * q X u / u^2) volume c X :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr (p.int X)

theorem Paired.interval_limit (p : Paired q f c) :
    Tendsto (fun X => ∫ u in c..X, f u * q X u / u^2) atTop (𝓝 0) := by
  refine p.lim.congr' ?_
  filter_upwards [eventually_ge_atTop c] with X hX
  rw [pair,intervalIntegral.integral_of_le hX]

theorem Paired.sub (p : Paired q f c) (p' : Paired q g c) :
    Paired q (fun u => f u - g u) c := by
  constructor
  · intro X
    simp only [sub_mul,sub_div]
    exact (p.int X).sub' (p'.int X)
  · have he := p.lim.sub p'.lim
    rw [sub_zero] at he
    refine he.congr' (Eventually.of_forall fun X => ?_)
    simp only [pair,sub_mul,sub_div,integral_sub (p.int X) (p'.int X)]

theorem Paired.sub_right (p : Paired q f c) (p' : Paired q' f c) :
    Paired (fun X u => q X u - q' X u) f c := by
  constructor
  · intro X
    simp only [mul_sub,sub_div]
    exact (p.int X).sub' (p'.int X)
  · have he := p.lim.sub p'.lim
    rw [sub_zero] at he
    refine he.congr' (Eventually.of_forall fun X => ?_)
    simp only [pair,mul_sub,sub_div,integral_sub (p.int X) (p'.int X)]

def ray (t u : ℝ) : ℝ := if t ≤ u then 1 else 0
def slice (a b u : ℝ) : ℝ := if u ∈ Ico a b then 1 else 0

theorem slice_eq (hab : a ≤ b) :
    slice a b = fun u => ray a u - ray b u := by
  ext u
  by_cases hu : b ≤ u
  · simp [slice,ray,hu,hab.trans hu,mem_Ico,not_lt.mpr hu]
  · simp [slice,ray,hu,mem_Ico,lt_of_not_ge hu]

private theorem ray_ae (q : ℝ → ℝ → ℝ) (t c X : ℝ) :
    (fun u => ray t u * q X u / u^2) =ᵐ[volume.restrict (Ioc c X)]
      (Ioi t).indicator (fun u => q X u / u^2) := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with u hu
  rcases lt_or_gt_of_ne hu with h | h
  · simp [ray,not_le.mpr h,Set.indicator,not_lt.mpr h.le]
  · simp [ray,h.le,Set.indicator,h]

theorem ray_eq_half (q : ℝ → ℝ → ℝ) (t c X : ℝ) :
    pair q (ray t) c X = half q (max c t) X := by
  rw [pair,integral_congr_ae (ray_ae q t c X),setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi]
  rfl

theorem Control.ray_pair (h : Control q C) (ht : 0 < t) (c : ℝ) :
    Paired q (ray t) c := by
  have hp := ht.trans_le (le_max_right c t)
  constructor
  · intro X
    rw [integrableOn_congr_fun_ae (ray_ae q t c X),
      integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,inter_comm,Ioc_inter_Ioi]
    exact h.half_int hp X
  · exact (h.half_limit hp).congr' (Eventually.of_forall fun X => (ray_eq_half q t c X).symm)

theorem Control.ray_bound (h : Control q C) (ht : 0 < t) (c X : ℝ) :
    |pair q (ray t) c X| ≤ C/t^2 := by
  rw [ray_eq_half]
  have hl := le_max_right c t
  exact (h.half_bound (ht.trans_le hl) X).trans
    (div_le_div_of_nonneg_left h.nonneg (by positivity) (pow_le_pow_left₀ ht.le hl 2))

theorem Control.slice_pair (h : Control q C) (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    Paired q (slice a b) c := by
  rw [slice_eq hab]
  exact (h.ray_pair ha c).sub (h.ray_pair (ha.trans_le hab) c)

theorem Control.slice_eval (h : Control q C) (ha : 0 < a) (hab : a ≤ b) (c X : ℝ) :
    pair q (slice a b) c X = half q (max c a) X - half q (max c b) X := by
  rw [← ray_eq_half q a,← ray_eq_half q b,slice_eq hab]
  simp only [pair,sub_mul,sub_div,
    integral_sub ((h.ray_pair ha c).int X) ((h.ray_pair (ha.trans_le hab) c).int X)]

end Goldbach.Carry.Cyc.Pairing
end
end FileCPSlice

section FileCPCarry
/-!
# 位移取整函数与进位的加权配对

在固定截止 X 以下只有有限跳点，先在积分内部展开有限和。
对配对值本身再使用级数控制收敛，避免对 |q| 作跨 X 的一致假设。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Pairing
open Real MeasureTheory Filter Finset
open scoped Topology Classical

def cut (w s : ℝ) (k : ℕ) := ((k:ℝ) + s) / w

variable {q : ℝ → ℝ → ℝ} {C w s α β : ℝ}

theorem cut_pos (hw : 0 < w) (hs : 0 < s) (k : ℕ) : 0 < cut w s k := by
  unfold cut
  positivity

theorem cut_le (hw : 0 < w) (s u : ℝ) (k : ℕ) :
    cut w s k ≤ u ↔ k < ⌊w*u+1-s⌋₊ := by
  rw [cut,div_le_iff₀ hw,mul_comm u w,← Nat.succ_le_iff,
    Nat.le_floor_iff' (Nat.succ_ne_zero k),Nat.cast_succ]
  constructor <;> intro h <;> linarith only [h]

theorem N_rays (hw : 0 < w) (s : ℝ) {u X : ℝ} (hu : u ≤ X) :
    N s (w*u) = ∑ k ∈ range ⌊w*X+1-s⌋₊, ray (cut w s k) u := by
  have hh : ⌊w*u+1-s⌋₊ ≤ ⌊w*X+1-s⌋₊ :=
    Nat.floor_mono (by linarith only [mul_le_mul_of_nonneg_left hu hw.le])
  have he : (range ⌊w*X+1-s⌋₊).filter (fun k => cut w s k ≤ u) = range ⌊w*u+1-s⌋₊ := by
    ext k
    rw [mem_filter,mem_range,mem_range,cut_le hw]
    omega
  unfold ray
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one,N]

theorem Control.N_finite (h : Control q C) (hw : 0 < w) (hs : 0 < s) (c X : ℝ) :
    IntegrableOn (fun u => N s (w*u) * q X u / u^2) (Set.Ioc c X) ∧
    pair q (fun u => N s (w*u)) c X =
      ∑ k ∈ range ⌊w*X+1-s⌋₊, pair q (ray (cut w s k)) c X := by
  let T := range ⌊w*X+1-s⌋₊
  let F (k : ℕ) (u : ℝ) := ray (cut w s k) u * q X u / u^2
  have hi (k : ℕ) (_hk : k ∈ T) : Integrable (F k) (volume.restrict (Set.Ioc c X)) :=
    (h.ray_pair (cut_pos hw hs k) c).int X
  have he : Set.EqOn (fun u => N s (w*u) * q X u / u^2)
      (fun u => ∑ k ∈ T, F k u) (Set.Ioc c X) := by
    intro u hu
    dsimp only [F,T]
    rw [N_rays hw s hu.2,sum_mul,sum_div]
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioc).mpr (integrable_finsetSum T hi)
  · rw [pair,setIntegral_congr_fun measurableSet_Ioc he,integral_finsetSum T hi]
    rfl

theorem Control.N_eval (h : Control q C) (hw : 0 < w) (hs : 0 < s) (c X : ℝ) :
    pair q (fun u => N s (w*u)) c X = ∑' k : ℕ, pair q (ray (cut w s k)) c X := by
  rw [(h.N_finite hw hs c X).2]
  symm
  apply tsum_eq_sum
  intro k hk
  have ht : X < cut w s k := lt_of_not_ge (fun hle => hk (mem_range.mpr ((cut_le hw s X k).mp hle)))
  have hx := ht.trans_le (le_max_right c _)
  simp [ray_eq_half,half,Set.Ioc_eq_empty hx.le.not_gt]

theorem cut_summable (hw : 0 < w) (hs : 0 < s) (C : ℝ) :
    Summable (fun k : ℕ => C / (cut w s k)^2) := by
  have hsum := Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)
  have hs' : Summable (fun k : ℕ => 1 / ((k:ℝ)+s)^2) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
      ((summable_nat_add_iff 1).mpr hsum)
    intro k
    have ht : 0 < ((k+1:ℕ):ℝ) := by positivity
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos ht 2)
      (pow_le_pow_left₀ ht.le (le_add_of_nonneg_right hs.le) 2)
  refine (hs'.mul_left (C*w^2)).congr fun k => ?_
  rw [cut,div_pow,div_div_eq_mul_div,mul_one_div]

theorem Control.N_pair (h : Control q C) (hw : 0 < w) (hs : 0 < s) (c : ℝ) :
    Paired q (fun u => N s (w*u)) c := by
  refine ⟨fun X => (h.N_finite hw hs c X).1,?_⟩
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun X (k : ℕ) => pair q (ray (cut w s k)) c X) (g := fun _ => (0:ℝ))
    (cut_summable hw hs C) (fun k => (h.ray_pair (cut_pos hw hs k) c).lim)
    (Eventually.of_forall fun X k => by
      rw [Real.norm_eq_abs]
      exact h.ray_bound (cut_pos hw hs k) c X)
  simp only [tsum_zero] at ht
  exact ht.congr' (Eventually.of_forall fun X => (h.N_eval hw hs c X).symm)

theorem Control.D_pair (h : Control q C) {M : ℕ} [Fact M.Prime] (j : (ZMod M)ˣ)
    (hb : 0 < β) (ha : β < α) (c : ℝ) : Paired q (D j α β) c :=
  ((h.N_pair (hb.trans ha) (r_pos j) c).sub (h.N_pair hb (r_pos j) c)).sub
    (h.N_pair (sub_pos.mpr ha) one_pos c)

end Goldbach.Carry.Cyc.Pairing
end
end FileCPCarry

section FileCPPhases
/-!
# 实际变上限周期差与三个相位

输入仅由实区间上无权的可积性、原函数一致界和固定区间极限组成。
组合相位的三个界可以不同。测试进位和被测相位的标签与频率也可以不同。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Pairing
open Real MeasureTheory Filter
open scoped Topology

variable {F : ℝ → ℝ} {M L : ℕ} [Fact M.Prime] [Fact L.Prime]
  {α β A B a b w Cx Cz Ct : ℝ} {q q' : ℝ → ℝ → ℝ}

def wave (F : ℝ → ℝ) (w s X u : ℝ) :=
  periodicDiff F (X/u) (Int.fract (w*u-s))

def Inputs (F : ℝ → ℝ) : Prop :=
  ∀ w s : ℝ, 0 < w → ∃ C : ℝ, Control (wave F w s) C

/-- Direct assembly when the three unweighted theorems are stated separately. -/
theorem inputs_of_three
    (hi : ∀ w s : ℝ, 0 < w → ∀ X a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (wave F w s X) volume a b)
    (hb : ∀ w s : ℝ, 0 < w → ∃ C : ℝ, ∀ X a b : ℝ, 0 < a → a ≤ b →
      |∫ u in a..b, wave F w s X u| ≤ C)
    (hl : ∀ w s : ℝ, 0 < w → ∀ a b : ℝ, 0 < a → a ≤ b →
      Tendsto (fun X => ∫ u in a..b, wave F w s X u) atTop (𝓝 0)) :
    Inputs F := by
  intro w s hw
  obtain ⟨C,hC⟩ := hb w s hw
  exact ⟨C,hi w s hw,hC,hl w s hw⟩

theorem Control.sub (h : Control q Cx) (g : Control q' Cz) :
    Control (fun X u => q X u - q' X u) (Cx+Cz) := by
  constructor
  · exact fun X a b ha hab => (h.int X a b ha hab).sub (g.int X a b ha hab)
  · intro X a b ha hab
    rw [intervalIntegral.integral_sub (h.int X a b ha hab) (g.int X a b ha hab)]
    exact (abs_sub _ _).trans (add_le_add (h.bound X a b ha hab) (g.bound X a b ha hab))
  · intro a b ha hab
    have he := (h.lim a b ha hab).sub (g.lim a b ha hab)
    rw [sub_zero] at he
    exact he.congr' (Eventually.of_forall fun X =>
      (intervalIntegral.integral_sub (h.int X a b ha hab) (g.int X a b ha hab)).symm)

/-- Only three controls at the indicated frequencies and shifts are needed. -/
theorem phase_control (j : (ZMod M)ˣ)
    (hx : Control (wave F α (r j)) Cx) (hz : Control (wave F β (r j)) Cz)
    (ht : Control (wave F (α-β) 0) Ct) :
    Control (fun X u => phases j α β u (periodicDiff F (X/u))) (Cx+Cz+Ct) := by
  simpa only [phases,wave,sub_zero] using (hx.sub hz).sub ht

theorem Inputs.controls (H : Inputs F) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α) :
    ∃ C : ℝ, Control (fun X u => phases j α β u (periodicDiff F (X/u))) C := by
  obtain ⟨Cx,hx⟩ := H α (r j) (hb.trans ha)
  obtain ⟨Cz,hz⟩ := H β (r j) hb
  obtain ⟨Ct,ht⟩ := H (α-β) 0 (sub_pos.mpr ha)
  exact ⟨_,phase_control j hx hz ht⟩

theorem Inputs.wave_D (H : Inputs F) (hw : 0 < w) (s : ℝ)
    (i : (ZMod L)ˣ) (hB : 0 < B) (hA : B < A) (c : ℝ) :
    Paired (wave F w s) (D i A B) c := by
  obtain ⟨_,h⟩ := H w s hw
  exact h.D_pair i hB hA c

theorem Inputs.wave_slice (H : Inputs F) (hw : 0 < w) (s : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    Paired (wave F w s) (slice a b) c := by
  obtain ⟨_,h⟩ := H w s hw
  exact h.slice_pair ha hab c

theorem Inputs.phases_D (H : Inputs F) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (i : (ZMod L)ˣ) (hB : 0 < B) (hA : B < A) (c : ℝ) :
    Paired (fun X u => phases j α β u (periodicDiff F (X/u))) (D i A B) c := by
  obtain ⟨_,h⟩ := H.controls j hb ha
  exact h.D_pair i hB hA c

theorem Inputs.phases_self (H : Inputs F) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (c : ℝ) :
    Paired (fun X u => phases j α β u (periodicDiff F (X/u))) (D j α β) c :=
  H.phases_D j hb ha j hb ha c

theorem Inputs.phases_slice (H : Inputs F) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (ha' : 0 < a) (hab : a ≤ b) (c : ℝ) :
    Paired (fun X u => phases j α β u (periodicDiff F (X/u))) (slice a b) c := by
  obtain ⟨_,h⟩ := H.controls j hb ha
  exact h.slice_pair ha' hab c

end Goldbach.Carry.Cyc.Pairing

/-!
# 严格截断与实际有限标签配对

允许许多标签有相同的圆分像。单片用原标签选择，故不额外乘以原像数。
这里只对周期差求和。
-/
namespace Goldbach.Carry.Cyc.Pairing
open MeasureTheory Filter Finset
open scoped Topology Classical

/-- A joint conclusion for an integrand depending on its upper endpoint. -/
structure IntegralZero (G : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  int : ∀ X, IntegrableOn (G X) (Set.Ioc c X)
  lim : Tendsto (fun X => ∫ u in Set.Ioc c X, G X u) atTop (𝓝 0)

variable {q G H : ℝ → ℝ → ℝ} {f F : ℝ → ℝ} {c a b α β : ℝ}

theorem Paired.integral (p : Paired q f c) :
    IntegralZero (fun X u => f u * q X u / u^2) c :=
  ⟨p.int,p.lim⟩

theorem IntegralZero.open_int (p : IntegralZero G c) (X : ℝ) :
    IntegrableOn (G X) (Set.Ioo c X) := (p.int X).mono_set Set.Ioo_subset_Ioc_self

theorem IntegralZero.open_limit (p : IntegralZero G c) :
    Tendsto (fun X => ∫ u in Set.Ioo c X, G X u) atTop (𝓝 0) :=
  p.lim.congr' (Eventually.of_forall fun _ => integral_Ioc_eq_integral_Ioo)

theorem IntegralZero.interval_int (p : IntegralZero G c) {X : ℝ} (hx : c ≤ X) :
    IntervalIntegrable (G X) volume c X :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (p.int X)

theorem IntegralZero.interval_limit (p : IntegralZero G c) :
    Tendsto (fun X => ∫ u in c..X, G X u) atTop (𝓝 0) := by
  refine p.lim.congr' ?_
  filter_upwards [eventually_ge_atTop c] with X hx
  exact (intervalIntegral.integral_of_le hx).symm

theorem IntegralZero.congr (p : IntegralZero G c)
    (he : ∀ X u, c < u → u < X → G X u = H X u) :
    IntegralZero H c := by
  have he' (X : ℝ) : G X =ᵐ[volume.restrict (Set.Ioc c X)] H X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne X)] with u hu h
    exact he X u hu.1 (lt_of_le_of_ne hu.2 h)
  exact ⟨fun X => (p.int X).congr_fun_ae (he' X),
    p.lim.congr' (Eventually.of_forall fun X => integral_congr_ae (he' X))⟩

theorem IntegralZero.zero (c : ℝ) : IntegralZero (fun _ _ => 0) c := by
  constructor
  · exact fun _ => integrableOn_zero
  · simp only [integral_zero]
    exact tendsto_const_nhds

theorem Paired.strict (p : Paired q f c) :
    IntegralZero (fun X u => (if u < X then f u else 0) * q X u / u^2) c := by
  exact p.integral.congr (fun X u _ hu => by rw [ite_eq_left hu])

theorem IntegralZero.const_mul (p : IntegralZero G c) (d : ℝ) :
    IntegralZero (fun X u => d * G X u) c := by
  constructor
  · exact fun X => (p.int X).const_mul d
  · have ht := p.lim.const_mul d
    simpa only [integral_const_mul,mul_zero] using ht

variable {ι : Type*}

theorem IntegralZero.sum (I : Finset ι) {g : ι → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ I, IntegralZero (g i) c) :
    IntegralZero (fun X u => ∑ i ∈ I, g i X u) c := by
  have hi (X : ℝ) (i : ι) (hi : i ∈ I) :
      Integrable (g i X) (volume.restrict (Set.Ioc c X)) := (h i hi).int X
  constructor
  · exact fun X => integrable_finsetSum I (hi X)
  · have ht := tendsto_finsetSum (f := fun i X => ∫ u in Set.Ioc c X, g i X u)
      (a := fun _ => (0:ℝ)) I (fun i hi => (h i hi).lim)
    rw [sum_const_zero] at ht
    exact ht.congr' (Eventually.of_forall fun X => (integral_finsetSum I (hi X)).symm)

def single [DecidableEq ι] (i₀ i : ι) (a b u : ℝ) :=
  if i = i₀ then slice a b u else 0

theorem Control.single_pair {C : ℝ} (h : Control q C) [DecidableEq ι] (i₀ i : ι)
    (ha : 0 < a) (hab : a ≤ b) (l : ℝ) :
    Paired q (single i₀ i a b) l := by
  by_cases hi : i = i₀
  · have he : single i₀ i a b = slice a b := by
      ext u
      simp only [single,ite_eq_left hi]
    rw [he]
    exact h.slice_pair ha hab l
  · constructor
    · intro X
      simp only [single,ite_eq_right hi,zero_mul,zero_div]
      exact integrableOn_zero
    · unfold pair
      simp only [single,ite_eq_right hi,zero_mul,zero_div,integral_zero]
      exact tendsto_const_nhds

variable {M : ℕ} [Fact M.Prime]

theorem Inputs.phases_Dcut (h : Inputs F) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (c : ℝ) :
    IntegralZero (fun X u => Dcut j α β X u *
      phases j α β u (periodicDiff F (X/u)) / u^2) c :=
  (h.phases_self j hb ha c).strict

theorem Inputs.label_D (h : Inputs F) (I : Finset ι) (j : ι → (ZMod M)ˣ)
    (hb : 0 < β) (ha : β < α) (c : ℝ) :
    IntegralZero (fun X u => ∑ i ∈ I, Dcut (j i) α β X u *
      phases (j i) α β u (periodicDiff F (X/u)) / u^2) c := by
  exact IntegralZero.sum I (g := fun i X u => Dcut (j i) α β X u *
    phases (j i) α β u (periodicDiff F (X/u)) / u^2)
      (fun i _ => h.phases_Dcut (j i) hb ha c)

theorem Inputs.label_S (h : Inputs F) [DecidableEq ι] (I : Finset ι) (j : ι → (ZMod M)ˣ)
    (i₀ : ι) (hb : 0 < β) (ha : β < α) (hl : 0 < a) (hr : a ≤ b) (c : ℝ) :
    IntegralZero (fun X u => ∑ i ∈ I, (if u < X then single i₀ i a b u else 0) *
      phases (j i) α β u (periodicDiff F (X/u)) / u^2) c := by
  refine IntegralZero.sum I (g := fun i X u => (if u < X then single i₀ i a b u else 0) *
    phases (j i) α β u (periodicDiff F (X/u)) / u^2) ?_
  intro i _
  obtain ⟨_,hi⟩ := h.controls (j i) hb ha
  exact (hi.single_pair i₀ i hl hr c).strict

end Goldbach.Carry.Cyc.Pairing

namespace Goldbach.Carry.Cyc.Pairing
open MeasureTheory Filter
open scoped Topology

variable {q : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {C a b α β : ℝ}

/-- Reindexing is useful when the parameter of q is not the integration endpoint. -/
theorem Control.shift (h : Control q C) (d : ℝ) :
    Control (fun Y => q (Y+d)) C := by
  refine ⟨fun Y => h.int (Y+d),fun Y => h.bound (Y+d),?_⟩
  intro a b ha hab
  exact (h.lim a b ha hab).comp
    (show Tendsto (fun Y => Y+d) atTop atTop from tendsto_atTop_add_const_right _ d tendsto_id)

theorem Control.fixed_bound (h : Control q C) (ha : 0 < a) (hab : a ≤ b) (X : ℝ) :
    |∫ u in a..b, q X u / u^2| ≤ C/a^2 := by
  simpa only [show b+(X-b) = X by ring] using (h.shift (X-b)).weighted_bound ha hab

private theorem Control.local_int (h : Control q C)
    (hf : ∀ p, Control p C → ∀ c, Paired p f c) (X l r : ℝ) :
    IntervalIntegrable (fun u => f u * q X u / u^2) volume l r := by
  have hi (a b : ℝ) (hab : a ≤ b) :
      IntervalIntegrable (fun u => f u * q X u / u^2) volume a b := by
    simpa only [show b+(X-b) = X by ring] using
      (hf _ (h.shift (X-b)) a).interval_int hab
  rcases le_total l r with hl | hr
  · exact hi l r hl
  · exact (hi r l hr).symm

theorem Control.D_int (h : Control q C) {M : ℕ} [Fact M.Prime] (j : (ZMod M)ˣ)
    (hb : 0 < β) (ha : β < α) (X l r : ℝ) :
    IntervalIntegrable (fun u => D j α β u * q X u / u^2) volume l r :=
  h.local_int (f := D j α β) (fun _ hp => hp.D_pair j hb ha) X l r

theorem Control.slice_int (h : Control q C) (ha : 0 < a) (hab : a ≤ b) (X l r : ℝ) :
    IntervalIntegrable (fun u => slice a b u * q X u / u^2) volume l r :=
  h.local_int (f := slice a b) (fun _ hp => hp.slice_pair ha hab) X l r

end Goldbach.Carry.Cyc.Pairing

namespace Goldbach.Carry.Cyc.Pairing
open MeasureTheory Finset
open scoped Topology

variable {q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {C a b c w s α β : ℝ}

theorem Control.half_diff_bound (h : Control q C) (ha : 0 < a) (hab : a ≤ b) (X : ℝ) :
    |half q a X - half q b X| ≤ C/a^2 := by
  rcases le_total X b with hx | hx
  · have he : half q b X = 0 := by simp [half,Set.Ioc_eq_empty hx.not_gt]
    rw [he,sub_zero]
    exact h.half_bound ha X
  · have h₁ := h.weighted_int ha (hab.trans hx)
    have h₂ := h.weighted_int (ha.trans_le hab) hx
    rw [half,half,← intervalIntegral.integral_of_le (hab.trans hx),
      ← intervalIntegral.integral_of_le hx,
      ← intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂.symm) h₂]
    simp only [add_sub_cancel_right]
    exact h.fixed_bound ha hab X

theorem Control.slice_bound (h : Control q C) (ha : 0 < a) (hab : a ≤ b) (c X : ℝ) :
    |pair q (slice a b) c X| ≤ C/a^2 := by
  rw [h.slice_eval ha hab]
  have hl := le_max_right c a
  exact (h.half_diff_bound (ha.trans_le hl) (max_le_max le_rfl hab) X).trans
    (div_le_div_of_nonneg_left h.nonneg (by positivity) (pow_le_pow_left₀ ha.le hl 2))

def charge (w s C : ℝ) := ∑' k, C/(cut w s k)^2

theorem Control.N_bound (h : Control q C) (hw : 0 < w) (hs : 0 < s) (c X : ℝ) :
    |pair q (fun u => N s (w*u)) c X| ≤ charge w s C := by
  rw [(h.N_finite hw hs c X).2,charge]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun k _ => h.ray_bound (cut_pos hw hs k) c X)).trans ?_
  exact (cut_summable hw hs C).sum_le_tsum _ (fun k _ => div_nonneg h.nonneg (sq_nonneg _))

theorem Paired.pair_sub (p : Paired q f c) (p' : Paired q g c) (X : ℝ) :
    pair q (fun u => f u - g u) c X = pair q f c X - pair q g c X := by
  simp only [pair,sub_mul,sub_div,integral_sub (p.int X) (p'.int X)]

theorem Control.D_bound (h : Control q C) {M : ℕ} [Fact M.Prime] (j : (ZMod M)ˣ)
    (hb : 0 < β) (ha : β < α) (c X : ℝ) :
    |pair q (D j α β) c X| ≤
      charge α (r j) C + charge β (r j) C + charge (α-β) 1 C := by
  have hx := h.N_pair (hb.trans ha) (r_pos j) c
  have hz := h.N_pair hb (r_pos j) c
  have ht := h.N_pair (sub_pos.mpr ha) one_pos c
  unfold D
  rw [(hx.sub hz).pair_sub ht X,hx.pair_sub hz X]
  refine (abs_sub _ _).trans (add_le_add ?_ (h.N_bound (sub_pos.mpr ha) one_pos c X))
  exact (abs_sub _ _).trans (add_le_add (h.N_bound (hb.trans ha) (r_pos j) c X)
    (h.N_bound hb (r_pos j) c X))

end Goldbach.Carry.Cyc.Pairing
end
end FileCPPhases

section FileRieszPair
/-!
SPDX-License-Identifier: Apache-2.0

# 进位的无条件逐标签配对

这里直接令截断实数趋于无穷。先分出可积的周期差，再拆开无穷处和
有限处各项。严格开端点只在单次积分内替换。自配对和单片配对
都使用带权的真实无穷处主项。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Transfer

open MeasureTheory Filter Set
open Goldbach.Cubic.Period.Arch
open scoped Classical Topology ArithmeticFunction.vonMangoldt

variable {M : ℕ} [Fact M.Prime] {α β c X a b : ℝ} {w : ℝ → ℝ}

theorem inputs : Pairing.Inputs Density.F :=
  fun _ s hw => ⟨_, Kummer.signed_control hw s⟩

def raw (j : (ZMod M)ˣ) (α β X u : ℝ) := rawPart j α β u X

theorem split_test (F : ℝ → ℝ) (j : (ZMod M)ˣ) (α β X : ℝ) (w : ℝ → ℝ) :
    test w (charge F j α β X - noise F j α β X) =
      fun u => test w (archForm F j α β) u + test w (raw j α β X) u -
        test w (noise F j α β X) u := by
  funext u
  simp only [test,Pi.sub_apply,charge,raw,mul_sub,mul_add,sub_div,add_div]

theorem arch_int (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hc : 0 < c) (hx : c ≤ X) (hw : Measurable w) (h₁ : ∀ u, |w u| ≤ 1) :
    IntegrableOn (test w (archForm Density.F j α β)) (Ioo c X) := by
  have ht := Density.weighted_integrable hw h₁ (Density.form_integrable j hb ha hc hx)
  have h : IntegrableOn (fun u => w u * (archForm Density.F j α β u / u^2)) (Ioo c X) :=
    ht.1.mono_set Ioo_subset_Ioc_self
  unfold test
  simpa only [mul_div_assoc] using h

theorem raw_int (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hc : 0 < c) (hx : c ≤ X) (hw : Measurable w) (h₁ : ∀ u, |w u| ≤ 1) :
    IntegrableOn (test w (raw j α β X)) (Ioo c X) := by
  have hd : Raw.Data w α β c X := ⟨hb.le,ha.le,hc,hx,hw,fun u _ => h₁ u⟩
  have ht := (hd.raw_int j X).1.mono_set Ioo_subset_Ioc_self
  unfold test
  simpa only [raw,mul_div_assoc] using ht

theorem weighted_eq (w f : ℝ → ℝ) (hx : c ≤ X) :
    Density.weighted w f c X = ∫ u in Ioo c X, test w f u := by
  rw [Density.weighted,intervalIntegral.integral_of_le hx,integral_Ioc_eq_integral_Ioo]
  simp only [test,mul_div_assoc]

theorem cancel (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hc : 0 < c) (hw : Measurable w) (h₁ : ∀ u, |w u| ≤ 1)
    (hp : Pairing.Paired (noise Density.F j α β) w c) :
    Tendsto (fun X =>
      Density.weighted w (archForm Density.F j α β) c X +
      Density.weighted w (raw j α β X) c X) atTop (𝓝 0) := by
  have hn : Tendsto (fun X => ∫ u in Ioo c X, test w (noise Density.F j α β X) u)
      atTop (𝓝 0) := hp.open_limit
  have h := (total Density.F j hb ha hc (fun _ => w) (fun _ u _ _ => h₁ u)).add hn
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop c] with X hx
  have hA := arch_int j hb ha hc hx hw h₁
  have hR := raw_int j hb ha hc hx hw h₁
  have hN : IntegrableOn (test w (noise Density.F j α β X)) (Ioo c X) := hp.open_int X
  simp only [split_test]
  have hs := integral_sub (Integrable.add hA hR) hN
  simp only [Pi.add_apply] at hs
  rw [hs,sub_add_cancel,integral_add hA hR,
    weighted_eq _ _ hx,weighted_eq _ _ hx]

theorem on_digits (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α) (hc : 0 < c) :
    Tendsto (fun X =>
      Density.weighted (D j α β) (archForm Density.F j α β) c X +
      Density.weighted (D j α β) (raw j α β X) c X) atTop (𝓝 0) :=
  cancel j hb ha hc (Mertens.meas_digit j α β) (Density.digit_abs j hb ha.le)
    (inputs.phases_self j hb ha c)

theorem on_interval (f : ℝ → ℝ) (hab : a ≤ b) (hX : b ≤ X) :
    Density.weighted (Pairing.slice a b) f a X = ∫ u in a..b, f u / u^2 := by
  rw [weighted_eq _ _ (hab.trans hX),intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  have h : test (Pairing.slice a b) f = (Ico a b).indicator (fun u : ℝ => f u/u^2) := by
    funext u
    by_cases hu : u ∈ Ico a b <;> simp [test,Pairing.slice,indicator,hu]
  have he : Ioo a X ∩ Ico a b = Ioo a b := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hX⟩,h.1.le,h.2⟩⟩
  rw [h,setIntegral_indicator measurableSet_Ico,he]

theorem on_slice (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α) (ha' : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X => (∫ u in a..b, archForm Density.F j α β u / u^2) +
      ∫ u in a..b, raw j α β X u / u^2) atTop (𝓝 0) := by
  have hm : Measurable (Pairing.slice a b) :=
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  have h₁ : ∀ u, |Pairing.slice a b u| ≤ 1 := by
    intro u
    unfold Pairing.slice
    split <;> norm_num
  refine (cancel j hb ha ha' hm h₁ (inputs.phases_slice j hb ha ha' hab a)).congr' ?_
  filter_upwards [eventually_ge_atTop b] with X hx
  rw [on_interval _ hab hx,on_interval _ hab hx]


theorem interval_int (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hc : 0 < c) (hx : c ≤ X) :
    IntervalIntegrable (fun u => raw j α β X u / u^2) volume c X := by
  have hd : Raw.Data (fun _ => 1) α β c X :=
    ⟨hb.le,ha.le,hc,hx,measurable_const,fun u _ => by norm_num⟩
  simpa only [raw,one_mul] using hd.raw_int j X

end Goldbach.Carry.Cyc.Transfer

namespace Goldbach.Cubic.Period.Arch.Carry.Input

open MeasureTheory Filter Finset
open Goldbach.Carry.Cyc (D)
open Density Far
open scoped Classical Topology

variable {G τ ι : Type*} {M : ℕ} [Fact M.Prime] (P : Input G M)

/-- Each integral is taken on the support band of the test. -/
def finiteTest [Fintype ι] (v : ι → Band G) (X : ℝ) :=
  ∑ i, (v i).amp * ∫ u in (v i).lo..(v i).hi,
    Goldbach.Carry.Cyc.Transfer.raw (P.j (v i).tag) (rate M P.S.lo) (rate M P.S.hi) X u / u^2

variable [Group G] [Fintype G]

def finiteSum (X : ℝ) := ∑ g,
  weighted (D (P.j g) (rate M P.S.lo) (rate M P.S.hi))
    (Goldbach.Carry.Cyc.Transfer.raw (P.j g) (rate M P.S.lo) (rate M P.S.hi) X)
    P.S.lo X

theorem finite_exact (hs : P.S.lo < P.S.hi) :
    P.finiteTest P.bands P.X = P.finiteSum P.X := by
  have he (g : G) : profile P.bands g = P.digit g := funext (P.full g)
  have hv : ∀ i, P.S.lo ≤ (P.bands i).lo ∧ (P.bands i).hi ≤ P.X := by
    intro i
    cases i with
    | inl k => exact ⟨le_rfl,P.setup.cut⟩
    | inr k => exact P.range k
  have h := sum_bands P.bands
    (fun g => Goldbach.Carry.Cyc.Transfer.raw (P.j g) (rate M P.S.lo) (rate M P.S.hi) P.X)
    (fun g => Goldbach.Carry.Cyc.Transfer.interval_int _ (rate_pos M P.setup.top_pos)
      (P.strict hs) P.S.pos (P.S.ordered.trans P.setup.cut)) hv
  simp_rw [he] at h
  refine h.trans (sum_congr rfl fun g _ => ?_)
  exact weighted_cut _ _ _ (P.S.ordered.trans P.setup.cut) _

theorem finite_eventually (hs : P.S.lo < P.S.hi) :
    ∀ᶠ X : ℝ in atTop, P.finiteTest (P.atCut X).bands X = P.finiteSum X := by
  filter_upwards [eventually_ge_atTop P.S.hi] with X he
  have eq : (P.atCut X).X = X := max_eq_right he
  have h := (P.atCut X).finite_exact hs
  rw [eq] at h
  exact h

theorem main_cancel (hs : P.S.lo < P.S.hi) :
    Tendsto (fun X => P.mainSum X + P.finiteSum X) atTop (𝓝 0) := by
  have h := tendsto_finsetSum univ fun g _ =>
    Goldbach.Carry.Cyc.Transfer.on_digits (P.j g) (rate_pos M P.setup.top_pos)
      (P.strict hs) P.S.pos
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero] at h
  exact h

variable [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

/-- The self-pairing of the actual band model tends to zero without averaging. -/
theorem diagonal_limit (hopp : ∀ i g, P.j (c i*g) = -P.j g) (hs : P.S.lo < P.S.hi) :
    Tendsto (fun X : ℝ => 2 * archGamma c hc (P.atCut X).bands +
      P.finiteTest (P.atCut X).bands X) atTop (𝓝 0) := by
  have h := (P.self_limit c hc hopp hs).add (P.main_cancel hs)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [P.finite_eventually hs] with X hx
  rw [hx]
  ring

variable [Fintype ι]

/-- Mixed polarization against any fixed finite signed family, without a mesh error. -/
theorem polarized_limit (hopp : ∀ i g, P.j (c i*g) = -P.j g) (hs : P.S.lo < P.S.hi)
    (v : ι → Band G) :
    Tendsto (fun X : ℝ => archGamma c hc (Sum.elim v (P.atCut X).bands)
      - archGamma c hc v - archGamma c hc (P.atCut X).bands + P.finiteTest v X)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum univ fun i _ =>
    (Goldbach.Carry.Cyc.Transfer.on_slice (P.j (v i).tag) (rate_pos M P.setup.top_pos)
      (P.strict hs) (v i).pos (v i).ordered).const_mul (v i).amp
  simp only [mul_add,mul_zero,Finset.sum_const_zero,Finset.sum_add_distrib] at h
  have h₂ := P.mixed_limit c hc hopp hs v
  let z := ∑ i, (v i).amp * ∫ u in (v i).lo..(v i).hi,
    archForm F (P.j (v i).tag) (rate M P.S.lo) (rate M P.S.hi) u / u^2
  have ht : Tendsto (fun X => z + P.finiteTest v X) atTop (𝓝 0) := h
  have h₃ := (h₂.sub_const z).add ht
  change Tendsto _ atTop (𝓝 (z - z + 0)) at h₃
  rw [sub_self,zero_add] at h₃
  refine h₃.congr fun X => ?_
  ring

end Goldbach.Cubic.Period.Arch.Carry.Input
end
end FileRieszPair

section FileArchChain
/-!
Consecutive minima in CYCLOTOMIC §8. The calculation is for actual sums of
archimedean contributions of input and stored output profiles. It retains
the exact sum of the squared decrements, including zero decrements.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Far

def Descending (J : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k < J, 0 ≤ a (k+1) ∧ a (k+1) ≤ a k

def squares (J : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range J, (a k - a (k+1))^2

def factor (J : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range J, a (k+1) * (a k - a (k+1))

theorem factor_eq (J : ℕ) (a : ℕ → ℝ) :
    2 * factor J a + squares J a = (a 0)^2 - (a J)^2 := by
  have ht := sum_range_sub' (fun k => a k ^ 2) J
  rw [← ht,factor,squares,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem factor_bounds {J : ℕ} {a : ℕ → ℝ} (ha : Descending J a) :
    0 ≤ factor J a ∧ factor J a ≤ ((a 0)^2 - (a J)^2)/2 := by
  have hsq : 0 ≤ squares J a := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨sum_nonneg fun k hk => ?_,by linarith only [factor_eq J a,hsq]⟩
  obtain ⟨h₁,h₂⟩ := ha k (mem_range.mp hk)
  exact mul_nonneg h₁ (sub_nonneg.mpr h₂)

/-- Equal decrements when J divides the packet sizes. -/
def level (Z w : ℝ) (J k : ℕ) : ℝ := Z - k * ((Z-w)/J)

@[simp] theorem level_start (Z w : ℝ) (J : ℕ) : level Z w J 0 = Z := by simp [level]

theorem level_end (Z w : ℝ) {J : ℕ} (hj : 0 < J) : level Z w J J = w := by
  have h : (J:ℝ) ≠ 0 := by positivity
  rw [level,mul_div_cancel₀ _ h]
  ring

theorem level_step (Z w : ℝ) (J k : ℕ) :
    level Z w J k - level Z w J (k+1) = (Z-w)/J := by
  simp only [level,Nat.cast_add,Nat.cast_one]
  ring

theorem level_descending {Z w : ℝ} {J : ℕ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) :
    Descending J (level Z w J) := by
  have h : 0 ≤ (Z-w)/J := div_nonneg (sub_nonneg.mpr hwz) (Nat.cast_nonneg _)
  intro k hk
  constructor
  · have he : level Z w J J ≤ level Z w J (k+1) := by
      unfold level
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show k+1 ≤ J from hk)) h) _
    exact hw.trans ((level_end Z w hj).ge.trans he)
  · exact sub_nonneg.mp (h.trans (level_step Z w J k).ge)

theorem level_squares (Z w : ℝ) {J : ℕ} (hj : 0 < J) :
    squares J (level Z w J) = (Z-w)^2/J := by
  simp only [squares,level_step,sum_const,card_range,nsmul_eq_mul]
  have hp : 0 < (J:ℝ) := by exact_mod_cast hj
  field_simp

variable {G ι τ : Type*} [Group G] [Fintype ι] [Fintype τ]
variable (c : τ → G) (hc : ∀ i, c i*c i = 1)
variable {M : ℝ} {S : Band G} {v : ι → Band G}

/-- Input energy less the stored maxima. The final surviving minimum is
not subtracted in this definition, as in the right side of Liu (4). -/
def remaining (D : ℝ) (S : Band G) (v : ι → Band G) (J : ℕ) (a : ℕ → ℝ) :=
  contribution c hc D (times (a 0) (single S)) +
    (∑ k ∈ range J, contribution c hc D (node S v (a (k+1)) (a (k+1)))) -
    ∑ k ∈ range J, contribution c hc D (node S v (a k) (a (k+1)))

theorem remaining_eq (hr : Remote c M S v) (D : ℝ) (J : ℕ) (a : ℕ → ℝ) :
    remaining c hc D S v J a =
      (a J)^2 * contribution c hc D (single S) + factor J a * charge c hc S v := by
  have hh : ∑ k ∈ range J, loss c hc D S v (a k) (a (k+1)) =
      factor J a * charge c hc S v := by
    simp only [loss_eq c hc hr,factor,Finset.sum_mul]
  have ht := sum_range_sub' (fun k => contribution c hc D (times (a k) (single S))) J
  rw [sum_sub_distrib] at ht
  unfold loss at hh
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib] at hh
  unfold remaining
  rw [← contribution_times c hc D (single S) (a J)]
  linarith only [hh,ht]

theorem remaining_bounds [Nonempty τ] (hr : Remote c M S v) (D : ℝ)
    {J : ℕ} {a : ℕ → ℝ} (ha : Descending J a) :
    let err := remaining c hc D S v J a - (a J)^2 * contribution c hc D (single S)
    0 ≤ err ∧ err ≤ (5/4) * ((a 0)^2 - (a J)^2) / cutoff M S := by
  dsimp only
  rw [remaining_eq c hc hr,add_sub_cancel_left]
  obtain ⟨hf,hf'⟩ := factor_bounds ha
  obtain ⟨hp,hp'⟩ := charge_bounds c hc hr
  refine ⟨mul_nonneg hf hp,(mul_le_mul hf' hp' hp (hf.trans hf')).trans_eq ?_⟩
  ring

theorem remaining_level [Nonempty τ] (hr : Remote c M S v) (D : ℝ)
    {J : ℕ} {Z w : ℝ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) :
    let err := remaining c hc D S v J (level Z w J) - w^2 * contribution c hc D (single S)
    0 ≤ err ∧ err ≤ (5/4) * (Z^2-w^2) / ((M-1)*S.lo) := by
  simpa only [level_start,level_end _ _ hj,cutoff] using
    remaining_bounds c hc hr D (level_descending hj hw hwz)

theorem remaining_level_eq (hr : Remote c M S v) (D : ℝ)
    {J : ℕ} (Z w : ℝ) (hj : 0 < J) :
    remaining c hc D S v J (level Z w J) = w^2 * contribution c hc D (single S) +
      (Z^2-w^2-(Z-w)^2/J)/2 * charge c hc S v := by
  have he := factor_eq J (level Z w J)
  rw [level_start,level_end _ _ hj,level_squares Z w hj] at he
  rw [remaining_eq c hc hr,level_end _ _ hj,
    show factor J (level Z w J) = (Z^2-w^2-(Z-w)^2/J)/2 by linarith only [he]]

end Goldbach.Cubic.Period.Arch.Far
end
end FileArchChain

section FileArchBlocks
/-!
Blockwise accounting of the archimedean terms in CYCLOTOMIC §8.
The distant family may have a different finite index type in every block.
The estimate concerns only the archimedean and discriminant forms.
-/
noncomputable section
open Finset
open scoped Classical
namespace Goldbach.Cubic.Period.Arch.Far

variable {G τ : Type*} {m J : ℕ} {M Z : ℝ}

theorem reciprocal_sum (S : Fin m → Band G) (hb : ∀ i, (2:ℝ)^i.val ≤ (S i).lo) :
    ∑ i, 1 / (S i).lo ≤ 2 := by
  let f (k : ℕ) : ℝ := 2 / 2^k
  calc
    _ ≤ ∑ i : Fin m, 1 / (2:ℝ)^i.val :=
      sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) (hb i)
    _ = ∑ i ∈ range m, (f i - f (i+1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1:ℝ)/2^k)]
      exact sum_congr rfl fun k _ => by unfold f; rw [pow_succ]; simp only [div_eq_mul_inv,mul_inv]; ring
    _ ≤ 2 := by
      rw [sum_range_sub']
      have hm : 0 ≤ f m := by unfold f; positivity
      exact (sub_le_self _ hm).trans_eq (by simp [f])

variable [Group G] [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

/-- The single surviving piece, with its own discriminant coefficient D. -/
theorem single_bound {S : Band G} (h : Small M S) (D : ℝ) :
    contribution c hc D (single S) ≤ (1+max D 0) / (2*S.lo) := by
  have ha : ∀ i, 0 ≤ (single S i).amp := by intro i; simp [single,h.unit]
  have hd : DisjointTags (single S) :=
    fun i j he => False.elim (he (Subsingleton.elim i j))
  refine (contribution_le c hc D ha hd).trans_eq ?_
  simp only [budget,Fintype.sum_unique,single,h.unit,one_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable {κ : Fin m → Type*} [∀ i, Fintype (κ i)]

/-- The excess over the surviving single pieces, before dividing by L². -/
def excess (D : ℝ) (S : Fin m → Band G) (v : ∀ i, κ i → Band G)
    (J : ℕ) (Z : ℝ) (w : Fin m → ℝ) :=
  ∑ i, (remaining c hc D (S i) (v i) J (level Z (w i) J) -
    (w i)^2 * contribution c hc D (single (S i)))

variable {S : Fin m → Band G} {v : ∀ i, κ i → Band G} {w : Fin m → ℝ}

theorem excess_bounds (D : ℝ) (hm : 7 ≤ M)
    (hr : ∀ i, Remote c M (S i) (v i)) (hb : ∀ i, (2:ℝ)^i.val ≤ (S i).lo)
    (hj : 0 < J) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ Z) :
    0 ≤ excess c hc D S v J Z w ∧
    excess c hc D S v J Z w ≤ (5/2)*Z^2/(M-1) := by
  have hp : 0 < M-1 := by linarith
  have hh (i : Fin m) := remaining_level c hc (hr i) D hj (hw i).1 (hw i).2
  unfold excess
  refine ⟨sum_nonneg fun i _ => (hh i).1,?_⟩
  let B := (5/4)*Z^2/(M-1)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ i, B * (1/(S i).lo) := by
      refine sum_le_sum fun i _ => (hh i).2.trans ?_
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self (Z^2) (sq_nonneg (w i)))
          (by norm_num : (0:ℝ) ≤ 5/4)) (mul_pos hp (S i).pos).le
      refine h.trans_eq ?_
      unfold B
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = B * ∑ i, 1/(S i).lo := (Finset.mul_sum _ _ _).symm
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left (reciprocal_sum S hb) hB
    _ = _ := by unfold B; simp only [div_eq_mul_inv,mul_inv]; ring

/-- The decrement-square term multiplied by the single-piece contribution. -/
theorem squares_budget (D : ℝ) (hs : ∀ i, Small M (S i))
    (hb : ∀ i, (2:ℝ)^i.val ≤ (S i).lo) (hj : 0 < J)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ Z) :
    ∑ i, squares J (level Z (w i) J) * contribution c hc D (single (S i)) ≤
      (1+max D 0)*Z^2/J := by
  have hD : 0 ≤ 1+max D 0 := by linarith [le_max_right D (0:ℝ)]
  let B := (1+max D 0)*Z^2/(2*J)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ i, B * (1/(S i).lo) := by
      refine sum_le_sum fun i _ => ?_
      rw [level_squares _ _ hj]
      have h₁ := single_bound c hc (hs i) D
      have h₂ : (Z-w i)^2/(J:ℝ) ≤ Z^2/J :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hw i).2)
          (sub_le_self _ (hw i).1) 2) (Nat.cast_nonneg _)
      have hp := (S i).pos
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (Z-w i)^2/(J:ℝ))).trans ?_
      refine (mul_le_mul_of_nonneg_right h₂
        (by positivity : 0 ≤ (1+max D 0)/(2*(S i).lo))).trans_eq ?_
      unfold B
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = B * ∑ i, 1/(S i).lo := (Finset.mul_sum _ _ _).symm
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left (reciprocal_sum S hb) hB
    _ = _ := by unfold B; simp only [div_eq_mul_inv,mul_inv]; ring

/-- Averaging over any number of lifts and dividing by L² removes both
the number of lifts and the common scale Z = L H. -/
theorem normalize_lifts {β : Type*} [Fintype β] [Nonempty β]
    (err : β → ℝ) {L H C : ℝ} (hl : 0 < L)
    (hb : ∀ i, err i ≤ C * (L*H)^2) :
    (∑ i, err i) / (Fintype.card β * L^2) ≤ C * H^2 := by
  have hp : 0 < (Fintype.card β:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum (s := univ) (fun i _ => hb i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem normalized_excess {β : Type*} [Fintype β] [Nonempty β]
    {κ' : β → Fin m → Type*} [∀ j i, Fintype (κ' j i)]
    (D : ℝ) {L H : ℝ} (hl : 0 < L) (hm : 7 ≤ M)
    (S' : β → Fin m → Band G) (V : ∀ j i, κ' j i → Band G)
    (hr : ∀ j i, Remote c M (S' j i) (V j i))
    (hb : ∀ j i, (2:ℝ)^i.val ≤ (S' j i).lo)
    (hj : 0 < J) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L*H) :
    (∑ j, excess c hc D (S' j) (V j) J (L*H) w) / (Fintype.card β * L^2) ≤
      (5/2)*H^2/(M-1) := by
  rw [show (5/2)*H^2/(M-1) = ((5/2)/(M-1))*H^2 by ring]
  refine normalize_lifts _ hl fun j => ?_
  exact (excess_bounds c hc D hm (hr j) (hb j) hj hw).2.trans_eq (by ring)

end Goldbach.Cubic.Period.Arch.Far
end
end FileArchBlocks

section FileArchRun
/-!
Iterating the comparisons, including the final maximum across blocks.
All identities are pointwise in the label and the original frequency.
The statements use the same stored profiles as Far.remaining.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Far

variable {G ι : Type*} [Fintype ι] {S : Band G} {v : ι → Band G}
variable {M : ℝ} {a : ℕ → ℝ} {J : ℕ}

/-- The live profile after exactly k comparisons at a fixed slot. -/
def keep (S : Band G) (v : ι → Band G) (a : ℕ → ℝ) (g : G) (x : ℝ) : ℕ → ℝ
  | 0 => profile (times (a 0) (single S)) g x
  | k+1 => min (keep S v a g x k) (profile (node S v (a (k+1)) (a (k+1))) g x)

/-- The maximum set aside at the next comparison. -/
def store (S : Band G) (v : ι → Band G) (a : ℕ → ℝ) (g : G) (x : ℝ) (k : ℕ) :=
  max (keep S v a g x k) (profile (node S v (a (k+1)) (a (k+1))) g x)

theorem keep_eq (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    (ha : Descending J a) (g : G) (x : ℝ) {k : ℕ} (hk : k ≤ J) :
    keep S v a g x k = profile (times (a k) (single S)) g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ha k hk
    rw [keep,ih (by omega)]
    exact (adjacent hs hv hf h₁ h₂ g x).1

theorem store_eq (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    (ha : Descending J a) (g : G) (x : ℝ) {k : ℕ} (hk : k < J) :
    store S v a g x k = profile (node S v (a k) (a (k+1))) g x ∧
    store S v a g x k = profile (node S v (a (k+1)) (a (k+1))) g x +
      (a k - a (k+1)) * readBand S g x := by
  obtain ⟨h₁,h₂⟩ := ha k hk
  have e := (adjacent hs hv hf h₁ h₂ g x).2
  rw [store,keep_eq hs hv hf ha g x hk.le]
  exact ⟨e.1,e.1.trans e.2⟩

theorem keep_level (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    {Z w : ℝ} (hj : 0 < J) (hw : 0 ≤ w) (hwz : w ≤ Z) (g : G) (x : ℝ) :
    keep S v (level Z w J) g x J = w * readBand S g x := by
  rw [keep_eq hs hv hf (level_descending hj hw hwz) g x le_rfl,level_end _ _ hj,
    profile_times,profile_single]

/-- Empty blocks produce zero; no special case for an empty index type is needed. -/
theorem max_profile {u : ι → Band G} (hd : DisjointTags u) (ha : ∀ i, 0 ≤ (u i).amp)
    (g : G) (x : ℝ) :
    univ.fold max 0 (fun i => readBand (u i) g x) = profile u g x := by
  have hn (i : ι) : 0 ≤ readBand (u i) g x := read_nonneg (ha i) g x
  unfold profile
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨sum_nonneg fun i _ => hn i,
      fun i hi => single_le_sum (fun j _ => hn j) hi⟩
  rw [Finset.le_fold_max]
  by_cases hz : ∀ i, readBand (u i) g x = 0
  · exact Or.inl (sum_eq_zero (fun i _ => hz i)).le
  obtain ⟨i,hi⟩ := not_forall.mp hz
  obtain ⟨_,he⟩ := read_support (ha i) hi
  refine Or.inr ⟨i,mem_univ i,?_⟩
  refine le_of_eq (sum_eq_single i ?_ ?_)
  · intro j _ hne
    by_contra hj
    obtain ⟨_,hf⟩ := read_support (ha j) hj
    rcases hd j i hne (hf.1.trans he.1.symm) with h|h
    · exact hf.2.2.not_ge (h.trans he.2.1)
    · exact he.2.2.not_ge (h.trans hf.2.1)
  · simp

def unitBand (u : Band G) : Band G := {u with amp := 1}

theorem read_unit (u : Band G) (g : G) (x : ℝ) :
    u.amp * readBand (unitBand u) g x = readBand u g x := by
  by_cases h : covers u g x
  · have hw : covers (unitBand u) g x := h
    rw [readBand,ite_eq_left hw,readBand,ite_eq_left h]
    exact mul_one _
  · have hw : ¬covers (unitBand u) g x := h
    rw [readBand,ite_eq_right hw,readBand,ite_eq_right h,mul_zero]

/-- Start every row at Z, run J consecutive minima, then merge all the
survivors by maxima. The resulting profile is L times the original data. -/
theorem run_max {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (u : ι → Band G) (V : ∀ i, κ i → Band G)
    (hs : ∀ i, Small M (unitBand (u i))) (hv : ∀ i, Thin (V i))
    (hf : ∀ i, Beyond M (unitBand (u i)) (V i) (u i).tag)
    (hd : DisjointTags u) {Z L : ℝ} (hj : 0 < J) (hl : 0 ≤ L)
    (ha : ∀ i, 0 ≤ (u i).amp) (hz : ∀ i, L*(u i).amp ≤ Z) (g : G) (x : ℝ) :
    univ.fold max 0 (fun i => keep (unitBand (u i)) (V i)
      (level Z (L*(u i).amp) J) g x J) = L * profile u g x := by
  have he : (fun i => keep (unitBand (u i)) (V i) (level Z (L*(u i).amp) J) g x J) =
      (fun i => readBand ((times L u) i) g x) := by
    funext i
    rw [keep_level (hs i) (hv i) (hf i) hj (mul_nonneg hl (ha i)) (hz i),
      mul_assoc,read_unit,times,read_weight]
  have hd' : DisjointTags (times L u) := fun i j hij => hd i j hij
  rw [he,max_profile hd' (fun i => mul_nonneg hl (ha i)),profile_times]

/-- When J divides L the equally spaced real schedule is exactly integral.
The natural expression is nonnegative even at the final step k = J. -/
theorem level_integral {L H h k : ℕ} (hj : 0 < J) (hl : J ∣ L) (hh : h ≤ H) (hk : k ≤ J) :
    ∃ n : ℕ, level ((L:ℝ)*H) ((L:ℝ)*h) J k = (n:ℝ) := by
  obtain ⟨d,rfl⟩ := hl
  refine ⟨J*d*h + (J-k)*d*(H-h),?_⟩
  simp only [level,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_sub hh]
  have hp : 0 < (J:ℝ) := by exact_mod_cast hj
  field_simp
  ring

section DyadicRun
open Goldbach.Cubic.Period.Arch.Dyadic
variable [Group G] {m : ℕ} (t : ℕ → G) (r : ℕ → ℝ) (hcut : Cuts m r)

omit [Group G] in
theorem step_lower (i : Fin m) : (2:ℝ)^i.val ≤ (unitBand (steps t r hcut i)).lo := by
  rw [← edge_exp]
  exact Real.exp_le_exp.mpr (hcut _ i.isLt).1

omit [Group G] in
theorem step_small (hm : 7 ≤ M) (i : Fin m) : Small M (unitBand (steps t r hcut i)) := by
  refine ⟨hm,rfl,?_⟩
  change Real.exp (Dyadic.edge (i.val+1)) ≤ 2 * (unitBand (steps t r hcut i)).lo
  rw [edge_exp,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (step_lower t r hcut i) (by norm_num)

theorem run_steps {κ : Fin m → Type*} [∀ i, Fintype (κ i)]
    (V : ∀ i, κ i → Band G) (hm : 7 ≤ M)
    (hv : ∀ i, Thin (V i))
    (hf : ∀ i, Beyond M (unitBand (steps t r hcut i)) (V i) (t i.val))
    {L H : ℝ} (hj : 0 < J) (hl : 0 ≤ L) (hh : ∀ i : Fin m, height i.val ≤ H)
    (g : G) (x : ℝ) :
    univ.fold max 0 (fun i => keep (unitBand (steps t r hcut i)) (V i)
      (level (L*H) (L*height i.val) J) g x J) =
      L * profile (steps t r hcut) g x :=
  run_max (steps t r hcut) V (step_small t r hcut hm) hv hf
    (steps_disjoint t r hcut) hj hl (steps_nonneg t r hcut)
    (fun i => mul_le_mul_of_nonneg_left (hh i) hl) g x

end DyadicRun
end Goldbach.Cubic.Period.Arch.Far
end
end FileArchRun
