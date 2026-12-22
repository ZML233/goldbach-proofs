import Mathlib

open Finset
open scoped ComplexConjugate

theorem Conjectures.Goldbach.LiurmtEdgeSlopeCentered : (by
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
    ∀ d : DirichletCharacter ℂ N → ℝ,
    HasDerivAt K (-2 * c * ∑ χ ∈ O, (star (Z χ 0) * (∑ j ∈ J χ, ((g χ j - d χ : ℝ) : ℂ) * b χ j)).im) 0) := by
  classical
  intro N _ _ _ J g a O c e b Z K d
  let U χ := ∑ j ∈ J χ, (g χ j : ℂ) * b χ j
  let V χ := ∑ j ∈ J χ, ((g χ j - d χ : ℝ) : ℂ) * b χ j
  have hz (χ : DirichletCharacter ℂ N) :
      HasDerivAt (Z χ) (U χ * Complex.I) 0 := by
    change HasDerivAt (fun u : ℝ => ∑ j ∈ J χ, b χ j * e (g χ j * u))
      ((∑ j ∈ J χ, (g χ j : ℂ) * b χ j) * Complex.I) 0
    rw [sum_mul]
    apply HasDerivAt.fun_sum
    intro j _
    have hp := ((((hasDerivAt_id (0:ℝ)).const_mul (g χ j)).ofReal_comp).mul_const Complex.I).cexp.const_mul (b χ j)
    simp only [id_eq, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hp
    convert hp using 1 <;> ring
  have hz0 (χ : DirichletCharacter ℂ N) : Z χ 0 = ∑ j ∈ J χ, b χ j := by
    change (∑ j ∈ J χ, b χ j * e (g χ j * 0)) = _
    simp [e]
  have hcenter (χ : DirichletCharacter ℂ N) :
      (star (Z χ 0) * U χ).im = (star (Z χ 0) * V χ).im := by
    have hv : V χ = U χ - (d χ : ℂ) * Z χ 0 := by
      dsimp only [U,V]
      rw [hz0, mul_sum, ← sum_sub_distrib]
      simp_rw [Complex.ofReal_sub, sub_mul]
    have hre : star (Z χ 0) * Z χ 0 = ((‖Z χ 0‖ ^ 2 : ℝ):ℂ) := by
      change conj (Z χ 0) * Z χ 0 = _
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' (Z χ 0)
    rw [hv, mul_sub, Complex.sub_im,
      show star (Z χ 0) * ((d χ : ℂ) * Z χ 0) = (d χ : ℂ) * (star (Z χ 0) * Z χ 0) by ring,
      hre, ← Complex.ofReal_mul, Complex.ofReal_im, sub_zero]
  have hn (χ : DirichletCharacter ℂ N) :
      HasDerivAt (fun u => ‖Z χ u‖^2) (-2 * (star (Z χ 0) * V χ).im) 0 := by
    convert (hz χ).norm_sq using 1
    rw [Complex.inner,
      show (U χ * Complex.I) * conj (Z χ 0) = (star (Z χ 0) * U χ) * Complex.I by
        change _ = (conj (Z χ 0) * U χ) * Complex.I
        ring,
      Complex.mul_I_re, hcenter]
    ring
  have hk := (HasDerivAt.fun_sum (u := O) (fun χ _ => hn χ)).const_mul c
  change HasDerivAt K (-2 * c * ∑ χ ∈ O, (star (Z χ 0) * V χ).im) 0
  convert hk using 1
  rw [← mul_sum]
  ring
