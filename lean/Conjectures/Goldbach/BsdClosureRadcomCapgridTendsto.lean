import Mathlib

open Finset Filter
open scoped Topology

theorem Conjectures.Goldbach.BsdClosureRadcomCapgridTendsto : (by classical exact ∀ {H p : ℝ → ℝ}, Continuous H → (∀ {s t : ℝ}, s ≤ t → (t - s) * p s ≤ H t - H s) → (∀ {s t : ℝ}, s ≤ t → H t - H s ≤ (t - s) * p t) → ∀ {a : ℕ → ℝ} {s b : ℝ}, Filter.Tendsto a Filter.atTop (nhds s) → 0 ≤ b → Filter.Tendsto (fun d : ℕ => (b / (d : ℝ)) * ∑ j ∈ Finset.range d, p (a d + j * (b / (d : ℝ)))) Filter.atTop (nhds (H (s + b) - H s))) := by
  intro H p hH hleft hright a s b ha hb
  let u : ℕ → ℝ := fun d => b / (d:ℝ)
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun d => a d - u d) atTop (𝓝 s) := by
    simpa only [sub_zero] using ha.sub hu
  have hlo : Tendsto (fun d => H (a d - u d + b) - H (a d - u d)) atTop
      (𝓝 (H (s+b) - H s)) :=
    (hH.continuousAt.tendsto.comp (ht.add_const b)).sub (hH.continuousAt.tendsto.comp ht)
  have hhi : Tendsto (fun d => H (a d + b) - H (a d)) atTop (𝓝 (H (s+b) - H s)) :=
    (hH.continuousAt.tendsto.comp (ha.add_const b)).sub (hH.continuousAt.tendsto.comp ha)
  have tel (d : ℕ) (hd : 0 < d) (y : ℝ) :
      (∑ j ∈ range d, (H (y+((j:ℝ)+1)*u d) - H (y+j*u d))) = H (y+b)-H y := by
    have hm : (d:ℝ)*u d = b := mul_div_cancel₀ b (by positivity : (d:ℝ) ≠ 0)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, hm]
      using sum_range_sub (fun j : ℕ => H (y+j*u d)) d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hx : 0 ≤ u d := div_nonneg hb (by positivity)
    change H (a d-u d+b) - H (a d-u d) ≤ u d * ∑ j ∈ range d, p (a d+j*u d)
    rw [← tel d hd, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h := hright (s := a d-u d+j*u d) (t := a d+j*u d) (by linarith)
    rw [show a d-u d+((j:ℝ)+1)*u d = a d+j*u d by ring]
    rwa [show a d+j*u d - (a d-u d+j*u d) = u d by ring] at h
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hx : 0 ≤ u d := div_nonneg hb (by positivity)
    change u d * (∑ j ∈ range d, p (a d+j*u d)) ≤ H (a d+b) - H (a d)
    rw [← tel d hd, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h := hleft (s := a d+j*u d) (t := a d+((j:ℝ)+1)*u d) (by linarith)
    rwa [show a d+((j:ℝ)+1)*u d - (a d+j*u d) = u d by ring] at h
