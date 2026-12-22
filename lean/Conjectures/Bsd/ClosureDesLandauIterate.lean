import Mathlib
open Filter Topology
set_option maxHeartbeats 2000000 in

theorem Conjectures.Bsd.ClosureDesLandauIterate : (by classical exact ∀ {I : Type} {c z : I → ℂ} {r : ℝ}, Summable (fun i => ‖c i‖) → 0 < r → (∀ i, 0 < (z i).re) → (∀ i, r ≤ ‖z i‖) → ∀ {T b M : ℝ}, 0 < T → 0 < b → ∀ (α : ℂ), (∀ t ≥ T, (α * (∑' i, c i * Complex.exp (-t * z i) * (r / z i) ^ (0 : ℕ))).re ≤ M * Real.exp (-(t * b))) → ∀ (n : ℕ) (t : ℝ), t ≥ T → (α * (∑' i, c i * Complex.exp (-t * z i) * (r / z i) ^ n)).re ≤ M * Real.exp (-(t * b)) * (r / b) ^ n) := by
  intro I c z r hc hr hz hz' T b M ht hb α h n
  let F := fun (k : ℕ) (x : ℝ) (i : I) => c i * Complex.exp (-x * z i) * (r / z i) ^ k
  let G := fun k x => (α * ∑' i, F k x i).re
  let B := fun (k : ℕ) (x : ℝ) => M * Real.exp (-(x*b)) * (r/b)^k
  have bd (k : ℕ) (t : ℝ) (hp : 0 < t) (i : I) : ‖F k t i‖ ≤ ‖c i‖ := by
    have hzi : 0 < ‖z i‖ := hr.trans_le (hz' i)
    have p : ‖(r:ℂ)/z i‖ ≤ 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (div_le_one hzi).mpr (hz' i)
    have u : ‖Complex.exp (-(t:ℂ)*z i)‖ ≤ 1 := by
      simp only [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
        Complex.ofReal_re,neg_zero,zero_mul,sub_zero,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hz i).le
    unfold F
    rw [norm_mul,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) p)).trans
      (mul_le_of_le_one_right (norm_nonneg _) u)
  have lim (k) : Tendsto (G k) atTop (𝓝 0) := by
    have t : Tendsto (fun x => ∑' i, F k x i) atTop (𝓝 (∑' _ : I, (0:ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence (f := F k) (g := fun _ => (0:ℂ)) hc ?_
        (eventually_atTop.2 ⟨1,fun t ht => bd k t (by linarith)⟩)
      intro i
      have e : Tendsto (fun x : ℝ => Complex.exp (-(x:ℂ)*z i)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
          Complex.ofReal_im,neg_zero,zero_mul,sub_zero,neg_mul]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hz i))
      simpa [F] using (e.const_mul (c i)).mul_const (((r:ℂ)/z i)^k)
    simpa [G,Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (t.const_mul α)
  have der (k) (t : ℝ) (pt : 0 < t) :
      HasDerivAt (G (k+1)) (-r*G k t) t := by
    have dt (i : I) (x : ℝ) (_ : x ∈ Set.Ioi (0:ℝ)) :
        HasDerivAt (fun y => F (k+1) y i) (-(r:ℂ)*F k x i) x := by
      have zi : z i ≠ 0 := norm_pos_iff.mp (hr.trans_le (hz' i))
      have s := (((((hasDerivAt_id' x).ofReal_comp.neg.mul_const (z i)).cexp).const_mul (c i)).mul_const
        (((r:ℂ)/z i)^(k+1)))
      convert s using 1
      unfold F
      rw [pow_succ]
      try simp only [Pi.neg_apply,Complex.ofReal_one]
      field_simp
      <;> ring
    have u := hasDerivAt_tsum_of_isPreconnected (g := fun i y => F (k+1) y i)
      (g' := fun i y => -(r:ℂ)*F k y i) (hc.mul_left r) isOpen_Ioi (convex_Ioi (0:ℝ)).isPreconnected
      dt (fun i y hy => by
        rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (bd k y hy i) hr.le) pt
      (Summable.of_norm_bounded hc (bd (k+1) t pt)) pt
    rw [tsum_mul_left] at u
    have q := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (u.const_mul α)
    rw [show α * (-(r:ℂ)*(∑' i, F k t i)) = -(r:ℂ)*(α*∑' i,F k t i) by ring] at q
    simpa [G,Function.comp_def] using q
  change ∀ t : ℝ, t ≥ T → G n t ≤ B n t
  induction n with
  | zero => simpa [B,G,F] using h
  | succ k ih =>
    let Z := fun x => G (k+1) x - B (k+1) x
    have dz (x : ℝ) (hx : T ≤ x) : HasDerivAt Z (-r*G k x - -r*B k x) x := by
      apply (der k x (ht.trans_le hx)).sub
      convert (((((hasDerivAt_id' x).mul_const b).neg.exp).const_mul M).mul_const ((r/b)^(k+1))) using 1
      unfold B
      rw [pow_succ]
      try simp only [Pi.neg_apply,Complex.ofReal_one]
      field_simp
      <;> ring
    have mono : MonotoneOn Z (Set.Ici T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T)
        (fun x hx => (dz x hx).continuousAt.continuousWithinAt)
        (fun x hx => (dz x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(dz x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr (mul_le_mul_of_nonpos_left (ih x (interior_subset hx)) (neg_nonpos.mpr hr.le))
    have m := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hb)
    have l : Tendsto Z atTop (𝓝 0) := by
      simpa [Z,B,Function.comp_def] using (lim (k+1)).sub ((m.const_mul M).mul_const ((r/b)^(k+1)))
    intro t h
    exact sub_nonpos.mp (ge_of_tendsto l (eventually_atTop.2 ⟨t,fun x hx => mono h (h.trans hx) hx⟩) : Z t ≤ 0)
