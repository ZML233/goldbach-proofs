import Mathlib

open Finset
open scoped ComplexConjugate

namespace LiurmtDrift

private noncomputable def e (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  rw [e, e, ← Complex.exp_conj]
  simp

private theorem e_zero : e 0 = 1 := by simp [e]

private theorem norm_expand (P : Finset ℕ) (b : ℕ → ℂ) (g : ℕ → ℝ) (t : ℝ) :
    ‖∑ j ∈ P, b j * e (g j*t)‖^2 =
      ∑ j ∈ P, ∑ k ∈ P, (b j * star (b k) * e ((g j-g k)*t)).re := by
  have he : ((‖∑ j ∈ P, b j * e (g j*t)‖^2 : ℝ):ℂ) =
      ∑ j ∈ P, ∑ k ∈ P, b j * star (b k) * e ((g j-g k)*t) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [map_mul, ← e_neg]
    calc
      _ = (b j * conj (b k)) * (e (g j*t) * e (-(g k*t))) := by ring
      _ = _ := by
        rw [← e_add, show g j*t + -(g k*t) = (g j-g k)*t by ring]
        rfl
  simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re he


private theorem e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

private theorem e_bound (x : ℝ) : ‖e x - 1‖ ≤ min 2 |x| := by
  refine le_min ?_ ?_
  · calc
      _ ≤ ‖e x‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by simp [e_norm]; norm_num
  · simpa only [e, mul_comm (x : ℂ) Complex.I, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))

private theorem pair_drift (a b : ℂ) (p q : ℝ) :
    |(a*star b*e (p+q)).re - (a*star b*e p).re| ≤ ‖a‖*‖b‖*min 2 |q| := by
  have he : a*star b*e (p+q) - a*star b*e p = a*star b*e p*(e q-1) := by
    rw [e_add]
    ring
  rw [← Complex.sub_re, he]
  calc
    _ ≤ ‖a*star b*e p*(e q-1)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      simp only [norm_mul, norm_star, e_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (e_bound q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end LiurmtDrift

theorem Conjectures.Goldbach.LiurmtEdgeHeightDrift : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (J : DirichletCharacter ℂ N → Finset ℕ) (g : DirichletCharacter ℂ N → ℕ → ℝ) (a : DirichletCharacter ℂ N → ℕ → ℂ),
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let c := 2 / (N.totient : ℝ)
    let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
    let b := fun χ j => a χ j * e (g χ j * Real.log (N:ℝ))
    let Z := fun χ (u : ℝ) => ∑ j ∈ J χ, b χ j * e (g χ j * u)
    let K := fun u : ℝ => c * ∑ χ ∈ O, ‖Z χ u‖^2
    ∀ (δ : DirichletCharacter ℂ N → ℕ → ℝ) (u : ℝ),
    let Y := fun χ => ∑ j ∈ J χ, a χ j * e ((g χ j + δ χ j)*(Real.log (N:ℝ) + u))
    |c * (∑ χ ∈ O, ‖Y χ‖^2) - K u| ≤
      c * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * min 2 (|(Real.log (N:ℝ) + u)*(δ χ j - δ χ k)|)) := by
  classical
  intro N _ _ _ J g a O c e b Z K δ u Y
  let t := Real.log (N:ℝ) + u
  have hz (χ : DirichletCharacter ℂ N) :
      Z χ u = ∑ j ∈ J χ, a χ j * LiurmtDrift.e (g χ j*t) := by
    change (∑ j ∈ J χ, a χ j * LiurmtDrift.e (g χ j * Real.log (N:ℝ)) *
      LiurmtDrift.e (g χ j*u)) = _
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← LiurmtDrift.e_add]
    congr 2
    dsimp [t]
    ring
  have hz2 (χ : DirichletCharacter ℂ N) :
      ‖Z χ u‖^2 = ∑ j ∈ J χ, ∑ k ∈ J χ,
        (a χ j * star (a χ k) * LiurmtDrift.e ((g χ j-g χ k)*t)).re := by
    rw [hz]
    exact LiurmtDrift.norm_expand _ _ _ _
  have hy2 (χ : DirichletCharacter ℂ N) :
      ‖Y χ‖^2 = ∑ j ∈ J χ, ∑ k ∈ J χ,
        (a χ j * star (a χ k) * LiurmtDrift.e (((g χ j+δ χ j)-(g χ k+δ χ k))*t)).re := by
    exact LiurmtDrift.norm_expand (J χ) (a χ) (fun j => g χ j+δ χ j) t
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change |c * (∑ χ ∈ O, ‖Y χ‖^2) - c * (∑ χ ∈ O, ‖Z χ u‖^2)| ≤
    c * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * min 2 (|t*(δ χ j - δ χ k)|)
  simp only [hy2, hz2]
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun χ _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [show ((g χ j+δ χ j)-(g χ k+δ χ k))*t = (g χ j-g χ k)*t + t*(δ χ j-δ χ k) by ring]
  exact LiurmtDrift.pair_drift _ _ _ _
