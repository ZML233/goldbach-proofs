import Mathlib

open Set Real Filter
open scoped Topology
namespace BinMax

private noncomputable def slope (d : ℕ) (x : ℝ) : ℝ :=
  d/x + (Real.log (1-x)-Real.log x)/Real.binEntropy x

private theorem slope_decreases (d : ℕ) : StrictAntiOn (slope d) (Ioo (0:ℝ) 1) := by
  have D (x : ℝ) (X : x∈Ioo (0:ℝ) 1) : ∃ z < 0, HasDerivAt (slope d) z x := by
    have hx := X.1
    have hy := sub_pos.mpr X.2
    have H := Real.binEntropy_pos X.1 X.2
    have H' := Real.hasDerivAt_binEntropy X.1.ne' X.2.ne
    have A : HasDerivAt (fun t:ℝ => Real.log (1-t)-Real.log t)
        (-1/(1-x)-1/x) x := by
      convert (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log hy.ne').sub
        (Real.hasDerivAt_log hx.ne') using 1 <;> first | rfl | simp [one_div]
    have B : HasDerivAt (fun t:ℝ => (d:ℝ)/t) (-d/x^2) x := by
      simpa using (hasDerivAt_const x (d:ℝ)).fun_div (hasDerivAt_id x) hx.ne'
    refine ⟨_,?_,B.add (A.fun_div H' H.ne')⟩
    have N : -1/(1-x)-1/x < 0 := by
      have g : (-1:ℝ)/(1-x)<0 := div_neg_of_neg_of_pos (by norm_num) hy
      linarith [one_div_pos.mpr hx]
    have T := mul_neg_of_neg_of_pos N H
    have K : 0 ≤ (Real.log (1-x)-Real.log x)*(Real.log (1-x)-Real.log x) := mul_self_nonneg _
    apply add_neg_of_nonpos_of_neg
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (sq_nonneg _)
    · apply div_neg_of_neg_of_pos _ (sq_pos_of_pos H)
      exact sub_neg_of_lt (lt_of_lt_of_le T K)
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · exact fun x hx => (D x hx).choose_spec.2.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨z,neg,zD⟩ := D x (interior_subset hx)
    rwa [zD.deriv]

private theorem root_iff_slope (d : ℕ) {x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    ((x-d/((d:ℝ)+1))*Real.log (1-x)-x*Real.log x=0) ↔ slope d x=0 := by
  have hx := X.1.ne'
  have H := (Real.binEntropy_pos X.1 X.2).ne'
  have dn : (d:ℝ)+1≠0 := by positivity
  have alg : slope d x * (x*Real.binEntropy x) =
      ((x-d/((d:ℝ)+1))*Real.log (1-x)-x*Real.log x)*((d:ℝ)+1) := by
    unfold slope
    field_simp [hx,H,dn]
    simp only [Real.binEntropy,Real.log_inv]
    ring
  constructor
  · intro e
    rw [e,zero_mul] at alg
    exact (mul_eq_zero.mp alg).resolve_right (mul_ne_zero hx H)
  · intro e
    rw [e,zero_mul] at alg
    exact (mul_eq_zero.mp alg.symm).resolve_right dn

private theorem objective_deriv (d : ℕ) {x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t:ℝ => t^d * Real.binEntropy t) ((x^d * Real.binEntropy x)*slope d x) x := by
  have hx := X.1.ne'
  have H := (Real.binEntropy_pos X.1 X.2).ne'
  convert (hasDerivAt_pow d x).mul (Real.hasDerivAt_binEntropy hx X.2.ne) using 1
  unfold slope
  field_simp [hx,H]
  cases d with
  | zero => simp
  | succ d => simp only [Nat.succ_sub_one,pow_succ]; ring

theorem shape (d : ℕ) : ∃ θ ∈ Set.Ioo (0:ℝ) 1,
    ((θ - d / ((d:ℝ)+1)) * Real.log (1-θ) - θ*Real.log θ = 0) ∧
    (∀ y ∈ Set.Ioo (0:ℝ) 1, ((y - d / ((d:ℝ)+1)) * Real.log (1-y) - y*Real.log y = 0) → y=θ) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ θ → x^d * Real.binEntropy x < θ^d * Real.binEntropy θ := by
  let f (x : ℝ) := x^d * Real.binEntropy x
  have cont : Continuous f := (continuous_id.pow d).mul Real.binEntropy_continuous
  obtain ⟨θ,hθ,M⟩ := isCompact_Icc.exists_isMaxOn (f:=f) (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) cont.continuousOn
  have interior_root (x : ℝ) (X : x∈Icc (0:ℝ) 1) (m : IsMaxOn f (Icc 0 1) x) :
      x∈Ioo (0:ℝ) 1 ∧ slope d x=0 := by
    have half : 0 < f (1/2) := mul_pos (pow_pos (by norm_num) _) (Real.binEntropy_pos (by norm_num) (by norm_num))
    have pos := half.trans_le (isMaxOn_iff.mp m (1/2) (by norm_num))
    have nz : x≠0 := by rintro rfl; simp [f] at pos
    have no : x≠1 := by rintro rfl; simp [f] at pos
    have ix : x∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne X.1 nz.symm, lt_of_le_of_ne X.2 no⟩
    refine ⟨ix,?_⟩
    have zero := (m.isLocalMax (Icc_mem_nhds ix.1 ix.2)).hasDerivAt_eq_zero (objective_deriv d ix)
    exact (mul_eq_zero.mp zero).resolve_left pos.ne'
  obtain ⟨th,root⟩ := interior_root _ hθ M
  have uniq (y : ℝ) (Y : y∈Ioo (0:ℝ) 1) (z : slope d y=0) : y=θ :=
    (slope_decreases d).injOn Y th (z.trans root.symm)
  refine ⟨θ,th,(root_iff_slope d th).mpr root,fun y Y E=>uniq y Y ((root_iff_slope d Y).mp E),?_⟩
  intro x X ne
  change f x < f θ
  apply lt_of_le_of_ne (isMaxOn_iff.mp M x X)
  intro e
  have other : IsMaxOn f (Icc 0 1) x := isMaxOn_iff.mpr (fun y hy=>(isMaxOn_iff.mp M y hy).trans e.symm.le)
  have b := interior_root _ X other
  exact ne (uniq _ b.1 b.2)

end BinMax
