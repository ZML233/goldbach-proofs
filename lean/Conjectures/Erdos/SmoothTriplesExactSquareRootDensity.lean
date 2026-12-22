import Mathlib
import Main
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.B04Joint
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A120Affine

/-
SPDX-License-Identifier: Apache-2.0

Apply Brice Pouly's product law, Theorem 1.4, to the three consecutive
affine forms. Their large-prime parts are tested for equality to one.
The scalar mean comes from the ordinary prime number theorem. A cutoff
comparison and a dyadic contraction recover the initial interval.

The modules A000 through A120 adapt the public formalization at
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b5,
including Vlado Vojdanovski's ordinary Chowla argument and the Goldbach
4.36 port. The analytic input is the pinned half-plane theorem.
-/

open Finset Filter Topology ShiftAffine
open scoped Classical
noncomputable section
namespace TripleDensity

theorem separate_band :
    Tendsto (fun X : ℝ => (block X : ℂ) / ((X/2 : ℝ) : ℂ) -
      test.mean (X/2) (Real.sqrt X) ^ 3) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨Y,hY⟩ := (separate_observations LFunction_ne_zero_of_half_lt_re
    affine_forms (by decide : 0 < 1) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (half_pos he)).exists
  have ht : Tendsto (fun X : ℝ => X/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually_ge_atTop Y,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop Y, admissible] with X hx hy hr ha
  have hp : 0 < X/2 := by positivity
  have h := hY 0 (X/2) hy (fun _ => Real.sqrt X) hr (fun _ _ => ha.1) (fun _ => ha.2)
    (fun _ => test) (fun _ => 1) constant_weight (X/2) X le_rfl (by linarith)
    (by linarith) (band X) (band_interval hx)
  have hc : cycle 1 (fun _ => 1) = 1 := by simp [cycle]
  have hn : ((X/2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [joint_eq hx.le, show X - X/2 = X/2 by ring,div_self hn,hc,one_mul,one_mul] at h
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  simpa only [prod_const,card_univ,Fintype.card_fin] using h

theorem ordinary : Tendsto Q atTop (𝓝 (s^3)) := by
  have h : Tendsto (fun X : ℝ => (block X : ℂ) / ((X/2:ℝ):ℂ))
      atTop (𝓝 ((s:ℂ)^3)) := by
    simpa only [sub_add_cancel,zero_add] using separate_band.add (marginal_limit.pow 3)
  apply density_of_band
  have ht := (Complex.continuous_re.tendsto _).comp h
  have ht' : Tendsto (fun X : ℝ => (block X : ℝ) / (X/2)) atTop (𝓝 (s^3)) := by
    simpa only [Function.comp_def, ← Complex.ofReal_intCast, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, Complex.ofReal_re] using ht
  refine (ht'.div_const 2).congr fun X => ?_
  rw [div_div, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end TripleDensity
end

theorem Conjectures.Erdos.SmoothTriplesExactSquareRootDensity : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    let a := ((1 : ℝ) - Real.log 2)^3
    Filter.Tendsto Q Filter.atTop (nhds a)) := by
  classical
  intro S Q a
  have h : Filter.Tendsto TripleDensity.Q Filter.atTop (nhds a) := TripleDensity.ordinary
  refine h.congr fun X => ?_
  exact TripleDensity.count_form X
