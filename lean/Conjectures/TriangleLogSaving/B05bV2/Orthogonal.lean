import Conjectures.TriangleLogSaving.B05bV2.Profiles

/-! Reflection turns the off-diagonal terms into endpoint terms and orthogonal cosines. -/

noncomputable section
namespace TLSJoin
open Finset Real MeasureTheory

theorem grid_orthogonal (n : ℕ) {j k : ℕ} (h : j ≠ k) :
    (∫ u in (0:ℝ)..L n/2, cos ((yg n j - yg n k)*u)) = 0 := by
  have hd := sub_ne_zero.mpr ((yg_mono n).injective.ne h)
  have hi : (yg n j - yg n k)*(L n/2) = (((j:ℤ)-k:ℤ):ℝ)*π := by
    rw [yg_eq,yg_eq,mesh]
    push_cast
    have := L_pos n
    field_simp
    ring
  have hf (x : ℝ) :
      HasDerivAt (fun t => sin ((yg n j-yg n k)*t)/(yg n j-yg n k))
        (cos ((yg n j-yg n k)*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (yg n j-yg n k)).sin.div_const _) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (Continuous.intervalIntegrable (by fun_prop) _ _),hi,sin_int_mul_pi,mul_zero,sin_zero,sub_self]

theorem diagonal_eq (n : ℕ) (u : ℝ) :
    diagonal n u = ∑ k ∈ range (M n), ∑ j ∈ range (M n),
      cos ((yg n j - yg n k)*u)/yg n k := by
  unfold diagonal Cn Sn Un Vn
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_mul,cos_sub]
  ring

theorem diagonal_integral (n : ℕ) :
    (∫ u in (0:ℝ)..L n/2, diagonal n u) = L n/2 * harmonic n := by
  simp_rw [diagonal_eq]
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _),harmonic,Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _),sum_eq_single_of_mem k hk]
  · simp [intervalIntegral.integral_const,div_eq_mul_inv]
  · intro j _ hj
    rw [intervalIntegral.integral_div,grid_orthogonal n hj,zero_div]

theorem full_interaction (n : ℕ) :
    2 * (∫ u in (0:ℝ)..L n/2, interaction n u) - shape n 0 ^ 2 =
      2*L n * harmonic n + flux n (L n/2) := by
  have hi : IntervalIntegrable (fun u => 2*interaction n u) volume 0 (L n/2) :=
    (interaction_cont n).intervalIntegrable _ _ |>.const_mul _
  have hd : IntervalIntegrable (fun u => 4*diagonal n u) volume 0 (L n/2) :=
    (diagonal_cont n).intervalIntegrable _ _ |>.const_mul _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => flux_deriv n x)
    (hi.sub hd)
  rw [intervalIntegral.integral_sub hi hd,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,diagonal_integral,flux_zero] at he
  linarith

end TLSJoin
