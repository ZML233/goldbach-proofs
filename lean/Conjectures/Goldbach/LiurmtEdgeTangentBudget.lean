import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A quadratic bound for a finite family of complex exponential sums.
   Author: 郎海成 -/

noncomputable section
namespace Edge168
open Finset

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem phase_sub (x y u : ℝ) :
    star (phase (y * u)) * phase (x * u) = phase ((x - y) * u) := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- The squared error has a polynomial majorant with matching value at zero. -/
theorem phase_quadratic (x : ℝ) :
    2 * ‖phase x - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 := by
  let F : ℝ → ℝ := fun t =>
    t ^ 4 - 4 * ((Real.cos t - 1) ^ 2 + (Real.sin t - t) ^ 2)
  have hd (t : ℝ) : HasDerivAt F (4 * t * (t ^ 2 + 2 * Real.cos t - 2)) t := by
    have hc := ((Real.hasDerivAt_cos t).sub_const 1).pow 2
    have hs := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)).pow 2
    convert ((hasDerivAt_id' t).pow 4).sub ((hc.add hs).const_mul 4) using 1 <;>
      norm_num [F] <;> ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t).deriv]
    have ht' : 0 ≤ t := interior_subset ht
    exact mul_nonneg (mul_nonneg (by norm_num) ht')
      (by linarith only [Real.one_sub_sq_div_two_le_cos (x := t)])
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F t := by
    have h0 : F 0 = 0 := by simp [F]
    exact h0.symm.le.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
  have h : 0 ≤ F x := by
    rcases le_total 0 x with hx | hx
    · exact hp x hx
    · have he : F (-x) = F x := by
        simp only [F, Real.cos_neg, Real.sin_neg]
        ring
      rw [← he]
      exact hp _ (neg_nonneg.mpr hx)
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 2 * ‖phase x - 1 - (x : ℂ) * Complex.I‖)
    (sq_nonneg x), mul_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [phase, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  unfold F at h
  convert (sub_nonneg.mp h) using 1 <;> ring

def rem (z : ℂ) (x : ℝ) : ℝ :=
  (z * (phase x - 1 - (x : ℂ) * Complex.I)).re

theorem rem_bound (z : ℂ) (x : ℝ) : 2 * |rem z x| ≤ ‖z‖ * x ^ 2 := by
  unfold rem
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (phase_quadratic x) (norm_nonneg z)

/-- Keeping both orders in the linear term avoids hypotheses on the heights. -/
theorem pair_formula (b c : ℂ) (x y u : ℝ) :
    rem (star c * b) ((x - y) * u) =
      (star (c * phase (y * u)) * (b * phase (x * u))).re - (star c * b).re +
      u * ((star c * ((x : ℂ) * b)).im + (star b * ((y : ℂ) * c)).im) := by
  have h : star (c * phase (y * u)) * (b * phase (x * u)) =
      star c * b * phase ((x - y) * u) := by
    rw [star_mul, ← phase_sub]
    ring
  unfold rem
  rw [h, mul_sub, mul_sub, mul_one]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem paired (s : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ j ∈ s, ∑ k ∈ s, star (f k) * g j) = star (∑ k ∈ s, f k) * ∑ j ∈ s, g j := by
  rw [mul_sum]
  simp only [star_sum, sum_mul]

private theorem energy (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ s, ∑ k ∈ s, (star (f k) * f j).re) = ‖∑ j ∈ s, f j‖ ^ 2 := by
  simp only [← Complex.re_sum, paired]
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem slope (s : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ j ∈ s, ∑ k ∈ s, (star (f k) * g j).im) =
      (star (∑ k ∈ s, f k) * ∑ j ∈ s, g j).im := by
  simp only [← Complex.im_sum, paired]

private theorem slope_rev (s : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ j ∈ s, ∑ k ∈ s, (star (f j) * g k).im) =
      (star (∑ j ∈ s, f j) * ∑ k ∈ s, g k).im := by
  rw [sum_comm]
  exact slope s f g

def wave (s : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ j ∈ s, b j * phase (g j * u)

theorem sum_formula (s : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) (u : ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, rem (star (b k) * b j) ((g j - g k) * u)) =
      ‖wave s g b u‖ ^ 2 - ‖wave s g b 0‖ ^ 2 +
      u * (2 * (star (wave s g b 0) * ∑ j ∈ s, (g j : ℂ) * b j).im) := by
  have h0 : wave s g b 0 = ∑ j ∈ s, b j := by simp [wave, phase]
  rw [h0]
  unfold wave
  simp only [pair_formula, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [energy s (fun j => b j * phase (g j * u)), energy s b,
    slope s b (fun j => (g j : ℂ) * b j), slope_rev s b (fun j => (g j : ℂ) * b j),
    two_mul]

private theorem sum_bound {ι : Type*} (s : Finset ι) (f h : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 2 * |f i| ≤ r * h i) :
    2 * |∑ i ∈ s, f i| ≤ r * ∑ i ∈ s, h i := by
  have t := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f s)
    (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum] at t
  rw [mul_sum]
  exact t.trans (sum_le_sum hf)

theorem row_bound (s : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) (u : ℝ) :
    2 * |‖wave s g b u‖ ^ 2 - ‖wave s g b 0‖ ^ 2 +
      u * (2 * (star (wave s g b 0) * ∑ j ∈ s, (g j : ℂ) * b j).im)| ≤
    u ^ 2 * ∑ j ∈ s, ∑ k ∈ s, ‖b j‖ * ‖b k‖ * |g j - g k| ^ 2 := by
  rw [← sum_formula]
  apply sum_bound
  intro j _
  apply sum_bound
  intro k _
  refine (rem_bound _ _).trans ?_
  rw [norm_mul, Complex.star_def, Complex.norm_conj, mul_pow, sq_abs]
  exact le_of_eq (by ring)

/-- The outer family and its nonnegative normalization are arbitrary. -/
theorem budget {ι : Type*} (O : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (J : ι → Finset ℕ) (g : ι → ℕ → ℝ) (b : ι → ℕ → ℂ) (u : ℝ) :
    2 * |c * (∑ i ∈ O, ‖wave (J i) (g i) (b i) u‖ ^ 2) -
      c * (∑ i ∈ O, ‖wave (J i) (g i) (b i) 0‖ ^ 2) -
      u * (-2 * c * ∑ i ∈ O, (star (wave (J i) (g i) (b i) 0) *
        ∑ j ∈ J i, (g i j : ℂ) * b i j).im)| ≤
    u ^ 2 * (c * ∑ i ∈ O, ∑ j ∈ J i, ∑ k ∈ J i,
      ‖b i j‖ * ‖b i k‖ * |g i j - g i k| ^ 2) := by
  have h := sum_bound O
    (fun i => ‖wave (J i) (g i) (b i) u‖ ^ 2 - ‖wave (J i) (g i) (b i) 0‖ ^ 2 +
      u * (2 * (star (wave (J i) (g i) (b i) 0) * ∑ j ∈ J i, (g i j : ℂ) * b i j).im))
    (fun i => ∑ j ∈ J i, ∑ k ∈ J i, ‖b i j‖ * ‖b i k‖ * |g i j - g i k| ^ 2)
    (u ^ 2) (fun i _ => row_bound (J i) (g i) (b i) u)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have aux (x y z : ℝ) : c*x - c*y - u*(-2*c*z) = c*(x-y+u*(2*z)) := by ring
  rw [aux, abs_mul, abs_of_nonneg hc, mul_left_comm (2:ℝ) c, mul_left_comm (u^2) c]
  exact mul_le_mul_of_nonneg_left h hc

end Edge168
end

theorem Conjectures.Goldbach.LiurmtEdgeTangentBudget : (by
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
    let M := fun r : ℕ => c * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * |g χ j - g χ k|^r
    let D := -2 * c * ∑ χ ∈ O, (star (Z χ 0) * (∑ j ∈ J χ, (g χ j : ℂ) * b χ j)).im
    ∀ u : ℝ, 2 * |K u - K 0 - u * D| ≤ u^2 * M 2) := by
  classical
  intro N _ _ _ J g a
  let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
  let c := 2 / (N.totient : ℝ)
  let b := fun χ j => a χ j * Edge168.phase (g χ j * Real.log (N : ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hb (χ : DirichletCharacter ℂ N) (j : ℕ) : ‖b χ j‖ = ‖a χ j‖ := by
    simp only [b, Edge168.phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact fun u => by
    have h := Edge168.budget O c hc J g b u
    simp only [hb] at h
    exact h
