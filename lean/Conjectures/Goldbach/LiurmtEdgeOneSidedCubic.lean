import Mathlib

open Finset
open scoped Classical

namespace LiurmtEdgeOneSidedCubicAux

private lemma norm_one_sub_exp_I_le (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((x : ℂ) * Complex.I)‖ ≤ |x| := by
  have hsq : ‖(1 : ℂ) - Complex.exp ((x : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin (x / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub,
      mul_neg, neg_mul, neg_neg]
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (x / 2)
      have h2 := Real.sin_sq_add_cos_sq (x / 2)
      have h3 : 2 * (x / 2) = x := by ring
      rw [h3] at h1
      linarith
    have hsin : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    nlinarith
  have hle : (2 * Real.sin (x / 2)) ^ 2 ≤ |x| ^ 2 := by
    have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have h2s : |2 * Real.sin (x / 2)| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |Real.sin (x / 2)| ≤ 2 * |x / 2| := by linarith
        _ = |x| := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    calc (2 * Real.sin (x / 2)) ^ 2 = |2 * Real.sin (x / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2s 2
  have hsq_le : ‖(1 : ℂ) - Complex.exp ((x : ℂ) * Complex.I)‖ ^ 2 ≤ |x| ^ 2 :=
    hsq.le.trans hle
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((x : ℂ) * Complex.I)), abs_nonneg x]

private lemma single_diff (J : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) (h : ℝ) (hh : 0 ≤ h) :
    let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
    let Z := fun u : ℝ => ∑ j ∈ J, b j * e (g j * u)
    |‖Z 0‖ ^ 2 - 3 * ‖Z (-h)‖ ^ 2 + 3 * ‖Z (-2 * h)‖ ^ 2 - ‖Z (-3 * h)‖ ^ 2| ≤
      h ^ 3 * ∑ j ∈ J, ∑ k ∈ J, ‖b j‖ * ‖b k‖ * |g j - g k| ^ 3 := by
  intro e Z
  have hnorm_sq : ∀ u : ℝ,
      ‖Z u‖ ^ 2 = (∑ j ∈ J, ∑ k ∈ J, b j * starRingEnd ℂ (b k) * e ((g j - g k) * u)).re := by
    intro u
    have hmul : ((‖Z u‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ J, ∑ k ∈ J, b j * starRingEnd ℂ (b k) * e ((g j - g k) * u) := by
      have h1 : ((‖Z u‖ ^ 2 : ℝ) : ℂ) = Z u * starRingEnd ℂ (Z u) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      dsimp only [Z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      have hconj : starRingEnd ℂ (e (g k * u)) = e (-(g k * u)) := by
        dsimp only [e]
        rw [← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      rw [hconj]
      have hexp : e (g j * u) * e (-(g k * u)) = e ((g j - g k) * u) := by
        dsimp only [e]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (b j * e (g j * u)) * (starRingEnd ℂ (b k) * e (-(g k * u)))
          = b j * starRingEnd ℂ (b k) * (e (g j * u) * e (-(g k * u))) := by ring
        _ = _ := by rw [hexp]
    have hre := congrArg Complex.re hmul
    rw [Complex.ofReal_re] at hre
    exact hre
  have hdiff : ‖Z 0‖ ^ 2 - 3 * ‖Z (-h)‖ ^ 2 + 3 * ‖Z (-2 * h)‖ ^ 2 - ‖Z (-3 * h)‖ ^ 2 =
      (∑ j ∈ J, ∑ k ∈ J, b j * starRingEnd ℂ (b k) * (1 - e (-h * (g j - g k))) ^ 3).re := by
    rw [hnorm_sq 0, hnorm_sq (-h), hnorm_sq (-2 * h), hnorm_sq (-3 * h)]
    have hlin : ∀ z₀ z₁ z₂ z₃ : ℂ,
        z₀.re - 3 * z₁.re + 3 * z₂.re - z₃.re = (z₀ - 3 * z₁ + 3 * z₂ - z₃).re := by
      intro z₀ z₁ z₂ z₃
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
    rw [hlin]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    let t := g j - g k
    have he0 : e (t * 0) = 1 := by simp [e]
    have he1 : e (t * (-h)) = e (-h * t) := by congr 1; ring
    have he2 : e (t * (-2 * h)) = (e (-h * t)) ^ 2 := by
      dsimp only [e]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have he3 : e (t * (-3 * h)) = (e (-h * t)) ^ 3 := by
      dsimp only [e]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    change b j * starRingEnd ℂ (b k) * e (t * 0) -
        3 * (b j * starRingEnd ℂ (b k) * e (t * (-h))) +
        3 * (b j * starRingEnd ℂ (b k) * e (t * (-2 * h))) -
        b j * starRingEnd ℂ (b k) * e (t * (-3 * h)) =
      b j * starRingEnd ℂ (b k) * (1 - e (-h * t)) ^ 3
    rw [he0, he1, he2, he3]
    ring
  rw [hdiff]
  calc |(∑ j ∈ J, ∑ k ∈ J, b j * starRingEnd ℂ (b k) * (1 - e (-h * (g j - g k))) ^ 3).re|
      ≤ ‖∑ j ∈ J, ∑ k ∈ J, b j * starRingEnd ℂ (b k) * (1 - e (-h * (g j - g k))) ^ 3‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ J, ∑ k ∈ J, ‖b j * starRingEnd ℂ (b k) * (1 - e (-h * (g j - g k))) ^ 3‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ J, ∑ k ∈ J, h ^ 3 * (‖b j‖ * ‖b k‖ * |g j - g k| ^ 3) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow]
        have h1sub : ‖(1 : ℂ) - e (-h * (g j - g k))‖ ≤ h * |g j - g k| := by
          have hle := norm_one_sub_exp_I_le (-h * (g j - g k))
          rw [abs_mul, abs_neg, abs_of_nonneg hh] at hle
          exact hle
        have hpow : ‖(1 : ℂ) - e (-h * (g j - g k))‖ ^ 3 ≤ (h * |g j - g k|) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) h1sub 3
        calc ‖b j‖ * ‖b k‖ * ‖(1 : ℂ) - e (-h * (g j - g k))‖ ^ 3
            ≤ ‖b j‖ * ‖b k‖ * (h * |g j - g k|) ^ 3 :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = h ^ 3 * (‖b j‖ * ‖b k‖ * |g j - g k| ^ 3) := by ring
    _ = h ^ 3 * ∑ j ∈ J, ∑ k ∈ J, ‖b j‖ * ‖b k‖ * |g j - g k| ^ 3 := by
        simp only [← Finset.mul_sum]

lemma main_bound {ι : Type*} (O : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (J : ι → Finset ℕ) (g : ι → ℕ → ℝ) (a : ι → ℕ → ℂ) (L : ℝ) (h : ℝ) (hh : 0 ≤ h) :
    let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
    let b := fun χ j => a χ j * e (g χ j * L)
    let Z := fun χ (u : ℝ) => ∑ j ∈ J χ, b χ j * e (g χ j * u)
    let K := fun u : ℝ => c * ∑ χ ∈ O, ‖Z χ u‖ ^ 2
    let M := c * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * |g χ j - g χ k| ^ 3
    |K 0 - 3 * K (-h) + 3 * K (-2 * h) - K (-3 * h)| ≤ h ^ 3 * M := by
  intro e b Z K M
  have hKdiff : K 0 - 3 * K (-h) + 3 * K (-2 * h) - K (-3 * h) =
      c * ∑ χ ∈ O, (‖Z χ 0‖ ^ 2 - 3 * ‖Z χ (-h)‖ ^ 2 +
        3 * ‖Z χ (-2 * h)‖ ^ 2 - ‖Z χ (-3 * h)‖ ^ 2) := by
    dsimp only [K]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hKdiff, abs_mul, abs_of_nonneg hc]
  have hsum : |∑ χ ∈ O, (‖Z χ 0‖ ^ 2 - 3 * ‖Z χ (-h)‖ ^ 2 +
        3 * ‖Z χ (-2 * h)‖ ^ 2 - ‖Z χ (-3 * h)‖ ^ 2)| ≤
      h ^ 3 * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * |g χ j - g χ k| ^ 3 := by
    calc |∑ χ ∈ O, (‖Z χ 0‖ ^ 2 - 3 * ‖Z χ (-h)‖ ^ 2 +
            3 * ‖Z χ (-2 * h)‖ ^ 2 - ‖Z χ (-3 * h)‖ ^ 2)|
        ≤ ∑ χ ∈ O, |‖Z χ 0‖ ^ 2 - 3 * ‖Z χ (-h)‖ ^ 2 +
            3 * ‖Z χ (-2 * h)‖ ^ 2 - ‖Z χ (-3 * h)‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ χ ∈ O, h ^ 3 * ∑ j ∈ J χ, ∑ k ∈ J χ, ‖b χ j‖ * ‖b χ k‖ * |g χ j - g χ k| ^ 3 :=
          Finset.sum_le_sum fun χ _ => single_diff (J χ) (g χ) (b χ) h hh
      _ = h ^ 3 * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * |g χ j - g χ k| ^ 3 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          have hbj : ‖b χ j‖ = ‖a χ j‖ := by
            dsimp only [b, e]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hbk : ‖b χ k‖ = ‖a χ k‖ := by
            dsimp only [b, e]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hbj, hbk]
  calc c * |∑ χ ∈ O, (‖Z χ 0‖ ^ 2 - 3 * ‖Z χ (-h)‖ ^ 2 +
          3 * ‖Z χ (-2 * h)‖ ^ 2 - ‖Z χ (-3 * h)‖ ^ 2)|
      ≤ c * (h ^ 3 * ∑ χ ∈ O, ∑ j ∈ J χ, ∑ k ∈ J χ, ‖a χ j‖ * ‖a χ k‖ * |g χ j - g χ k| ^ 3) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = h ^ 3 * M := by dsimp only [M]; ring

end LiurmtEdgeOneSidedCubicAux

theorem Conjectures.Goldbach.LiurmtEdgeOneSidedCubic : (by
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
    ∀ h : ℝ, 0 ≤ h →
    |K 0 - 3*K (-h) + 3*K (-2*h) - K (-3*h)| ≤ h^3 * M 3) := by
  classical
  intro N _ _ _ J g a O c e b Z K M h hh
  exact LiurmtEdgeOneSidedCubicAux.main_bound O c (by dsimp only [c]; positivity) J g a (Real.log (N : ℝ)) h hh
