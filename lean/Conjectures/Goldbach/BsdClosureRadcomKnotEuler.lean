import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomKnotEuler : (by classical exact ∀ {F : ℝ × ℝ → ℝ} {z : ℝ} {f : ℝ → ℝ}, Monotone f → (∀ w : ℝ × ℝ, 0 < w.1 → F w = w.1^2 * f ((w.2 - z) / w.1^2 + z)) → ∀ᵐ t ∂MeasureTheory.volume, DifferentiableAt ℝ F (1, t) ∧ (t ≤ 0 → F (1, t) ≤ fderiv ℝ F (1, t) ((2 : ℝ)⁻¹, -z))) := by
  intro F z f hm h
  filter_upwards [hm.ae_differentiableAt] with t ht
  let x : ℝ × ℝ := (1, t)
  let u := fun w : ℝ × ℝ => (w.2 - z) / w.1^2 + z
  have hu : u x = t := by simp [u, x]
  have hx : (x.1 : ℝ) ≠ 0 := one_ne_zero
  have hu' : DifferentiableAt ℝ u x := by
    unfold u
    fun_prop (disch := positivity)
  have hfu : DifferentiableAt ℝ f (u x) := hu.symm ▸ ht
  have hpos : ∀ᶠ w : ℝ × ℝ in nhds x, 0 < w.1 :=
    (continuous_fst.tendsto x).eventually (lt_mem_nhds (show 0 < x.1 from one_pos))
  have hF : DifferentiableAt ℝ F x := by
    refine (((differentiableAt_fst.pow 2).mul (hfu.comp x hu'))).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with w hw
    exact h w hw
  refine ⟨hF, ?_⟩
  intro ht0
  let a := fun r : ℝ => 1 + r / 2
  let b := fun r : ℝ => t - r*z
  let q := fun r : ℝ => (b r - z) / a r ^ 2 + z
  have ha : HasDerivAt a (2:ℝ)⁻¹ 0 := by
    simpa [a, one_div] using (((hasDerivAt_id' (0:ℝ)).div_const 2).const_add 1)
  have hb : HasDerivAt b (-z) 0 := by
    simpa [b] using (((hasDerivAt_id' (0:ℝ)).mul_const z).const_sub t)
  have ha0 : a 0 = 1 := by simp [a]
  have hb0 : b 0 = t := by simp [b]
  have hq0 : q 0 = t := by simp [q, ha0, hb0]
  have ha2 : HasDerivAt (fun r => a r ^ 2) 1 0 := by
    convert ha.pow 2 using 1
    rw [ha0]
    norm_num
  have hq : HasDerivAt q (-t) 0 := by
    convert (((hb.sub_const z).div ha2 (by simp [ha0])).add_const z) using 1
    simp [ha0, hb0]
    ring
  have ht' : HasDerivAt f (deriv f t) (q 0) := hq0.symm ▸ ht.hasDerivAt
  have hg := ha2.mul (ht'.comp 0 hq)
  have hD := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha.prodMk hb)
    (by simp [ha0, hb0, x])
  have heq : (F ∘ (fun r => (a r, b r))) =ᶠ[nhds 0] (fun r => a r ^ 2 * (f ∘ q) r) := by
    filter_upwards [ha.continuousAt.eventually (lt_mem_nhds (show 0 < a 0 by rw [ha0]; norm_num))]
      with r hr
    exact h (a r, b r) hr
  have he := hD.unique (hg.congr_of_eventuallyEq heq)
  change F (1, t) ≤ fderiv ℝ F x _
  rw [he, h (1,t) (by norm_num)]
  simp [Function.comp, hq0, ha0]
  nlinarith [hm.deriv_nonneg (x := t)]
