import Mathlib

open Finset
open scoped ComplexConjugate

namespace LiurmtFourth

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

private theorem pair (a : ℂ) (x : ℝ) : (a*e x).re + (a*e (-x)).re = 2*a.re*Real.cos x := by
  simp only [e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  ring

private theorem cos_filter (x : ℝ) :
    2*Real.cos (2*x) - 8*Real.cos x + 6 = 16*Real.sin (x/2)^4 := by
  have hx : Real.cos x = 1 - 2*Real.sin (x/2)^2 := by
    simpa only [show 2*(x/2) = x by ring] using Real.cos_two_mul_eq_one_sub (x/2)
  rw [Real.cos_two_mul, hx]
  ring

private theorem filter (a : ℂ) (x : ℝ) :
    (a*e (2*x)).re + (a*e (-(2*x))).re - 4*((a*e x).re + (a*e (-x)).re) + 6*a.re =
      16*a.re*Real.sin (x/2)^4 := by
  linear_combination pair a (2*x) - 4*pair a x + a.re*cos_filter x

end LiurmtFourth

theorem Conjectures.Goldbach.LiurmtEdgeFourthFilter : (by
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
    ∀ h : ℝ,
    K (2*h) + K (-2*h) - 4 * (K h + K (-h)) + 6 * K 0 =
      16 * c * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, (b χ j * star (b χ k)).re * Real.sin ((g χ j - g χ k)*h/2)^4) := by
  classical
  intro N _ _ _ J g a O c e b Z K h
  have hK (t : ℝ) : K t = c * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ,
      (b χ j * star (b χ k) * LiurmtFourth.e ((g χ j-g χ k)*t)).re := by
    change c*(∑ χ ∈ O, ‖Z χ t‖^2) = _
    apply congrArg (fun x : ℝ => c*x)
    exact sum_congr rfl fun χ _ => LiurmtFourth.norm_expand (J χ) (b χ) (g χ) t
  simp only [hK, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  let r := (g χ j-g χ k)*h
  let z := b χ j * star (b χ k)
  rw [show (g χ j-g χ k)*(2*h) = 2*r by dsimp [r]; ring,
    show (g χ j-g χ k)*(-2*h) = -(2*r) by dsimp [r]; ring,
    show (g χ j-g χ k)*(-h) = -r by dsimp [r]; ring,
    mul_zero, LiurmtFourth.e_zero, mul_one]
  linear_combination c * LiurmtFourth.filter z r
