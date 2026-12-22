import Mathlib
open MeasureTheory Filter
open scoped Topology
theorem Conjectures.Goldbach.LiurmtCriticalWindowCurvature : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    (∀ x : ℝ, W (1-x) = W x) → (∫ x : ℝ, (W x)^2) = 1 →
    ContDiff ℝ 1 W →
    Filter.Tendsto (fun h : ℝ => (H (1+h) + S N) / h^2) (nhdsWithin (0:ℝ) ({0}ᶜ))
      (nhds (S N / 2 * ∫ x : ℝ, (deriv W x)^2))) := by
  intro N _ _ W cw hW S J D H sym norm cd

  have j (y : ℝ) (hy : 1/3 ≤ y) : J y = 0 := by
    have : (fun x : ℝ => W (x+y) * W x) = fun _ => 0 := by
      funext x
      by_cases h : x ≤ 1/3
      · rw [hW x (Or.inl h),mul_zero]
      rw [hW (x+y) (Or.inr (by linarith)),zero_mul]
    simp [J,this]
  have d (y : ℝ) (hy : y ≤ 2/3 ∨ 4/3 ≤ y) : D y = 0 := by
    have : (fun x : ℝ => W (y-x) * W x) = fun _ => 0 := by
      funext x
      by_cases h : x ≤ 1/3 ∨ 2/3 ≤ x
      · rw [hW x h,mul_zero]
      push Not at h
      rw [hW (y-x) (by rcases hy with a|a; left; linarith; right; linarith),zero_mul]
    simp [D,this]
  have edge (y : ℝ) (hy : 2/3 ≤ y) : H y = -S N * D y := by
    unfold H
    rw [tsum_eq_single 0]
    · simp [j y (by linarith)]
    intro b nb
    have l : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have a : 4/3 ≤ ((b:ℝ)+1)*y := by nlinarith
    simp [d _ (Or.inr a),j (((b:ℝ)+1)*y) (by linarith)]

  have hs : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (1:ℝ)/3) (b := 2/3)) (by
      intro x hx
      by_contra n
      rw [Set.mem_Icc,not_and_or] at n
      exact hx (hW x (n.imp (fun a => (lt_of_not_ge a).le) (fun a => (lt_of_not_ge a).le))))
  have hs2 : Integrable (fun x => (W x)^2) := by
    simp only [pow_two]
    exact (cw.mul cw).integrable_of_hasCompactSupport (hs.mul_left (f := W))
  have ip (h : ℝ) : Integrable (fun x => W (x+h)*W x) :=
    ((cw.comp (continuous_id.add continuous_const)).mul cw).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun x => W (x+h)))
  have dif (h : ℝ) : Integrable (fun x => (W (x+h) - W x)^2) := by
    convert ((hs2.comp_add_right h).add hs2).sub ((ip h).const_mul 2) using 1
    funext x
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  have ident (h : ℝ) (hh : 2/3 ≤ 1+h) :
      H (1+h)+S N = S N/2 * ∫ x : ℝ, (W (x+h) - W x)^2 := by
    have r : D (1+h) = ∫ x : ℝ, W (x+h)*W x := by
      unfold D
      rw [← integral_sub_left_eq_self _ volume (1:ℝ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [sym x,show 1+h-(1-x) = x+h by ring]
    have e : (fun x => (W (x+h) - W x)^2) =
        fun x => (W (x+h)^2 + W x^2) - 2*(W (x+h)*W x) := by funext; ring
    have e1 : Integrable (fun x => W (x+h)^2 + W x^2) := (hs2.comp_add_right h).add hs2
    rw [edge (1+h) hh,r,e,integral_sub e1
      ((ip h).const_mul 2),integral_add (hs2.comp_add_right h) hs2,integral_const_mul,
      integral_add_right_eq_self (fun x => W x ^2) h,norm]
    ring

  obtain ⟨L,b⟩ := hs.deriv.exists_bound_of_continuous (cd.continuous_deriv le_rfl)
  let B := Set.indicator (Set.Icc (-2:ℝ) 2) (fun _ => L^2)
  have ib : Integrable B := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  let F := fun h x : ℝ => ((W (x+h) - W x) / h)^2
  have sm : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < 1/3 :=
    (eventually_lt_nhds (show (0:ℝ) < 1/3 by norm_num)).filter_mono nhdsWithin_le_nhds |>.and
      ((eventually_gt_nhds (show -(1/3:ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds)
      |>.mono fun i e => abs_lt.mpr e.symm
  have hlim : Tendsto (fun h => ∫ x, F h x) (𝓝[≠] 0) (𝓝 (∫ x, deriv W x ^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ ib ?_
    · exact Eventually.of_forall fun h => (show Continuous (F h) by unfold F;fun_prop).aestronglyMeasurable
    · filter_upwards [sm,self_mem_nhdsWithin] with h small nz
      have hn : h ≠ 0 := nz
      refine Eventually.of_forall fun x => ?_
      unfold F B
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ Set.Icc (-2:ℝ) 2
      · rw [Set.indicator_of_mem hx]
        have t := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun u _ => cd.differentiable (by norm_num) u) (fun u _ => b u)
          (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ x) (Set.mem_univ (x+h))
        simp only [Real.norm_eq_abs,add_sub_cancel_left] at t
        apply sq_le_sq.mpr
        rw [abs_div]
        exact ((div_le_iff₀ (abs_pos.mpr hn)).mpr t).trans (le_abs_self _)
      rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_Icc,not_and_or] at hx
      obtain ⟨h1,h2⟩ := abs_lt.mp small
      have z : W x = 0 := hW x (by rcases hx with u|u;left; linarith;right;linarith)
      have z' : W (x+h) = 0 := hW _ (by rcases hx with u|u;left; linarith;right;linarith)
      simp [z,z']
    · refine Eventually.of_forall fun x => ?_
      have t := (hasDerivAt_iff_tendsto_slope_zero.mp ((cd.differentiable (by norm_num) x).hasDerivAt)).pow 2
      simpa [F,smul_eq_mul,div_eq_mul_inv,mul_comm] using t
  apply (hlim.const_mul (S N/2)).congr'
  filter_upwards [sm] with h small
  have e : 2/3 ≤ 1+h := by linarith [(abs_lt.mp small).1]
  rw [ident h e]
  simp only [F,div_pow,integral_div]
  ring
