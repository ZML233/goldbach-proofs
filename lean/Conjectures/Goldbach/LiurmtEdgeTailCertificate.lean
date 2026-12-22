import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Expand a finite complex energy before taking any differences.
   The odd part cancels for each ordered pair, so no symmetry of the
   coefficients or of the index set is required. Author 郎海成. -/
noncomputable section
namespace Edge168
open Finset
open scoped ComplexConjugate

def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def kernel (z : ℂ) (x t : ℝ) : ℝ :=
  z.re * Real.cos (x*t) - z.im * Real.sin (x*t)

def energy (s : Finset ℕ) (b : ℕ → ℂ) (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  ‖∑ j ∈ s, b j * wave (g j * t)‖^2

def fourth (F : ℝ → ℝ) (h : ℝ) : ℝ :=
  F (2*h) + F (-2*h) - 4*(F h + F (-h)) + 6*F 0

theorem wave_sub (x y : ℝ) : wave x * star (wave y) = wave (x-y) := by
  change Complex.exp ((x:ℂ)*Complex.I) * conj (Complex.exp ((y:ℂ)*Complex.I)) =
    Complex.exp (((x-y:ℝ):ℂ)*Complex.I)
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

theorem pair_phase (a b : ℂ) (x y t : ℝ) :
    (a * wave (x*t) * star (b * wave (y*t))).re =
      kernel (a * star b) (x-y) t := by
  have prod : a * wave (x*t) * star (b * wave (y*t)) =
      (a * star b) * wave ((x-y)*t) := by
    rw [star_mul, sub_mul, ← wave_sub]
    ring
  rw [prod, Complex.mul_re, kernel, wave, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem norm_square (s : Finset ℕ) (u : ℕ → ℂ) :
    ‖∑ j ∈ s, u j‖^2 = ∑ j ∈ s, ∑ k ∈ s, (u j * star (u k)).re := by
  have sq (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    change ‖z‖^2 = (z * conj z).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [sq, star_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, Complex.re_sum]

theorem phase_sum (s : Finset ℕ) (b : ℕ → ℂ) (g : ℕ → ℝ) (t : ℝ) :
    energy s b g t =
      ∑ j ∈ s, ∑ k ∈ s, kernel (b j * star (b k)) (g j - g k) t := by
  rw [energy, norm_square]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    pair_phase (b j) (b k) (g j) (g k) t

theorem fourth_kernel (z : ℂ) (x h : ℝ) :
    fourth (kernel z x) h = 16 * (z.re * Real.sin (x*h/2)^4) := by
  have half := Real.cos_two_mul_eq_one_sub (x*h/2)
  rw [show 2*(x*h/2) = x*h by ring] at half
  unfold fourth kernel
  rw [show x*(2*h) = 2*(x*h) by ring, show x*(-2*h) = -(2*(x*h)) by ring,
    show x*(-h) = -(x*h) by ring]
  simp only [Real.cos_neg, Real.sin_neg, mul_zero, Real.cos_zero, Real.sin_zero]
  rw [Real.cos_two_mul, half]
  ring

theorem fourth_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (h : ℝ) :
    fourth (fun t => ∑ i ∈ s, f i t) h = ∑ i ∈ s, fourth (f i) h := by
  unfold fourth
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]

theorem fourth_energy (s : Finset ℕ) (b : ℕ → ℂ) (g : ℕ → ℝ) (h : ℝ) :
    fourth (energy s b g) h =
      16 * ∑ j ∈ s, ∑ k ∈ s, (b j * star (b k)).re * Real.sin ((g j-g k)*h/2)^4 := by
  let pair (j k : ℕ) := kernel (b j * star (b k)) (g j - g k)
  have e : energy s b g = fun t => ∑ j ∈ s, ∑ k ∈ s, pair j k t :=
    funext (phase_sum s b g)
  rw [e, fourth_sum s (fun j t => ∑ k ∈ s, pair j k t) h, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fourth_sum s (pair j) h, mul_sum]
  exact sum_congr rfl fun k _ => fourth_kernel (b j * star (b k)) (g j - g k) h

theorem family {ι : Type*} (O : Finset ι) (J : ι → Finset ℕ)
    (b : ι → ℕ → ℂ) (g : ι → ℕ → ℝ) (c h : ℝ) :
    fourth (fun t => c * ∑ i ∈ O, energy (J i) (b i) (g i) t) h =
      16 * c * ∑ i ∈ O, ∑ j ∈ J i, ∑ k ∈ J i,
        (b i j * star (b i k)).re * Real.sin ((g i j - g i k)*h/2)^4 := by
  have scaling (F : ℝ → ℝ) : fourth (fun t => c * F t) h = c * fourth F h := by
    unfold fourth
    ring
  rw [scaling (fun t => ∑ i ∈ O, energy (J i) (b i) (g i) t),
    fourth_sum O (fun i => energy (J i) (b i) (g i)) h]
  simp_rw [fourth_energy]
  rw [← mul_sum]
  ring

end Edge168
end

/- Use the fourth filter before taking absolute values. Bound the
   perturbation by Cauchy with the same scalar weight in both factors.
   Author 郎海成. -/
namespace Tail168
open Finset Edge168

private theorem sine (x h : ℝ) :
    16 * Real.sin (x*h/2)^4 ≤ h^4 * |x|^4 := by
  calc
    _ = 16 * (Real.sin (x*h/2)^2)^2 := by ring
    _ ≤ 16 * ((x*h/2)^2)^2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (Real.sin_sq_le_sq (x:=x*h/2)) 2) (by norm_num)
    _ = h^4 * (|x|^2)^2 := by rw [sq_abs]; ring
    _ = _ := by ring

private theorem pairCap (u v : ℂ) (x h : ℝ) :
    16 * ((u * star v).re * Real.sin (x*h/2)^4) ≤ h^4 * (‖u‖ * ‖v‖ * |x|^4) := by
  have hs : ‖star v‖ = ‖v‖ := Complex.norm_conj v
  have z : (u * star v).re ≤ ‖u‖ * ‖v‖ := by
    simpa only [norm_mul, hs] using Complex.re_le_norm (u * star v)
  calc
    _ ≤ 16 * (‖u‖ * ‖v‖ * Real.sin (x*h/2)^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z (by positivity)) (by norm_num)
    _ = (‖u‖ * ‖v‖) * (16 * Real.sin (x*h/2)^4) := by ring
    _ ≤ (‖u‖ * ‖v‖) * (h^4 * |x|^4) :=
      mul_le_mul_of_nonneg_left (sine x h) (by positivity)
    _ = _ := by ring

theorem momentBound {ι : Type*} (O : Finset ι) (J : ι → Finset ℕ)
    (a b : ι → ℕ → ℂ) (g : ι → ℕ → ℝ) (c h : ℝ)
    (hc : 0 ≤ c) (same : ∀ i j, ‖b i j‖ = ‖a i j‖) :
    fourth (fun t => c * ∑ i ∈ O, energy (J i) (b i) (g i) t) h ≤
      h^4 * (c * ∑ i ∈ O, ∑ j ∈ J i, ∑ k ∈ J i,
        ‖a i j‖ * ‖a i k‖ * |g i j - g i k|^4) := by
  rw [family, mul_comm (16:ℝ) c, mul_assoc c (16:ℝ), mul_left_comm (h^4) c]
  refine mul_le_mul_of_nonneg_left ?_ hc
  simp_rw [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  simpa only [same] using pairCap (b i j) (b i k) (g i j - g i k) h

private theorem weightedTriangle {ι : Type*} (O : Finset ι) (X Y : ι → ℂ)
    (c A B : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : c * (∑ i ∈ O, ‖X i‖^2) ≤ A^2)
    (hy : c * (∑ i ∈ O, ‖Y i-X i‖^2) ≤ B^2) :
    c * (∑ i ∈ O, ‖Y i‖^2) ≤ (A+B)^2 := by
  let u (i : ι) := ‖X i‖
  let v (i : ι) := ‖Y i - X i‖
  change c * (∑ i ∈ O, (u i)^2) ≤ A^2 at hx
  change c * (∑ i ∈ O, (v i)^2) ≤ B^2 at hy
  have cross : c * (∑ i ∈ O, u i * v i) ≤ A*B := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
    rw [mul_pow, mul_pow A B]
    calc
      _ ≤ c^2 * ((∑ i ∈ O, (u i)^2) * ∑ i ∈ O, (v i)^2) :=
        mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq O u v) (sq_nonneg c)
      _ = (c * ∑ i ∈ O, (u i)^2) * (c * ∑ i ∈ O, (v i)^2) := by ring
      _ ≤ _ := mul_le_mul hx hy
        (mul_nonneg hc (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg A)
  have allRows : (∑ i ∈ O, ‖Y i‖^2) ≤ (∑ i ∈ O, (u i)^2) +
      2 * (∑ i ∈ O, u i * v i) + ∑ i ∈ O, (v i)^2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have tri : ‖Y i‖ ≤ u i + v i := by
      have t := norm_add_le (X i) (Y i - X i)
      rw [show X i + (Y i - X i) = Y i by ring] at t
      exact t
    exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left allRows hc, hx, hy, cross]

theorem strictTriangle {ι : Type*} (O : Finset ι) (X Y : ι → ℂ) (c A B δ : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < δ)
    (hx : c * (∑ i ∈ O, ‖X i‖^2) ≤ A^2)
    (hy : c * (∑ i ∈ O, ‖Y i-X i‖^2) ≤ B^2) :
    c * (∑ i ∈ O, ‖Y i‖^2) < (A+B+δ)^2 := by
  refine lt_of_le_of_lt (weightedTriangle O X Y c A B hc ha hb hx hy) ?_
  exact (sq_lt_sq₀ (add_nonneg ha hb) (by positivity)).mpr (lt_add_of_pos_right _ hd)

end Tail168

theorem Conjectures.Goldbach.LiurmtEdgeTailCertificate : (by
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
    ∀ (Y : DirichletCharacter ℂ N → ℂ) (B h U L A δ : ℝ),
    0 ≤ B → c * (∑ χ ∈ O, ‖Y χ - Z χ 0‖^2) ≤ B^2 →
    K h + K (-h) ≤ 2*U → 2*L ≤ K (2*h) + K (-2*h) →
    0 ≤ A → 4*U - L + h^4 * M 4 / 2 ≤ 3*A^2 → 0 < δ →
    c * (∑ χ ∈ O, ‖Y χ‖^2) < (A+B+δ)^2) := by
  classical
  intro N _inst _hn _he J g a O c e b Z K M Y B h U L A δ hB hY hi lo hA hM hδ
  have hc : 0 ≤ c := by unfold c; positivity
  have same (i : DirichletCharacter ℂ N) (j : ℕ) : ‖b i j‖ = ‖a i j‖ := by
    dsimp only [b, e]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have diff := Tail168.momentBound O J a b g c h hc same
  change K (2*h) + K (-2*h) - 4*(K h + K (-h)) + 6*K 0 ≤ h^4 * M 4 at diff
  have atZero : K 0 ≤ A^2 := by linarith only [diff, hi, lo, hM]
  exact Tail168.strictTriangle O (fun i => Z i 0) Y c A B δ hc hA hB hδ atZero hY
