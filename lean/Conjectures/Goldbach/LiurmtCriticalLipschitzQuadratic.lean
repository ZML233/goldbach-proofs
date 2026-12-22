import Mathlib
open MeasureTheory Filter
open scoped Topology
theorem Conjectures.Goldbach.LiurmtCriticalLipschitzQuadratic : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    (∀ x : ℝ, W (1-x) = W x) → (∫ x : ℝ, (W x)^2) = 1 →
    0 ≤ S N → ∀ L : ℝ, 0 ≤ L → (∀ x y : ℝ, |W x - W y| ≤ L * |x-y|) →
    ∀ t : ℝ, 2/3 ≤ t → t ≤ 4/3 → H t + S N ≤ S N * L^2 * (1-t)^2 / 3) := by
  intro N _ _ W cw hW S J D H sym norm sn L l lip t lo hi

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
  let b := Set.indicator (Set.Icc (1/3:ℝ) (2/3)) (fun _ => L^2 * (t-1)^2)
  have ib : Integrable b := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  have k : (∫ x, b x) = 1/3 * (L^2 * (t-1)^2) := by
    unfold b
    rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul]
    norm_num
  have ub : (∫ x, (W (x+(t-1))-W x)^2) ≤ ∫ x, b (x+(t-1)) + b x := by
    apply integral_mono (dif _) ((ib.comp_add_right _).add ib)
    intro x
    have a := pow_le_pow_left₀ (abs_nonneg _) (lip (x+(t-1)) x) 2
    rw [← abs_pow,abs_of_nonneg (sq_nonneg _),mul_pow,← abs_pow,abs_of_nonneg (sq_nonneg _),
      show x+(t-1)-x = t-1 by ring] at a
    simp only [Pi.add_apply,b,Set.indicator,Set.mem_Icc]
    split_ifs with u v v
    · exact a.trans (le_add_of_nonneg_right (by positivity))
    · rwa [add_zero]
    · rwa [zero_add]
    · rw [hW _ (by push Not at u;by_cases e : 1/3 ≤ x+(t-1);exact .inr (u e).le;exact .inl (le_of_not_ge e)),
        hW _ (by push Not at v;by_cases e : 1/3 ≤ x;exact .inr (v e).le;exact .inl (le_of_not_ge e))]
      norm_num
  rw [integral_add (ib.comp_add_right _) ib,integral_add_right_eq_self,k] at ub
  have lhs := ident (t-1) (by linarith)
  rw [show 1+(t-1)=t by ring] at lhs
  rw [lhs]
  exact (mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ S N / 2)).trans (le_of_eq (by ring))
