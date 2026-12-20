import Conjectures.Erdos.P114.M0660
noncomputable section
open Complex Set Metric
namespace EHP
theorem unit_circle_cayley_identity (w : ℂ) (hw : ‖w‖=1) (hx : 0<w.re)
    (τ r : ℝ) (htr : τ*r=w.im/(1+w.re)) :
    w = 1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (r:ℂ) := by
  have hden : 1-((τ:ℂ)*I)*(r:ℂ) ≠ 0 := imaginary_mobius_real_no_pole τ r
  have hxp : (1+w.re) ≠ 0 := by positivity
  have hwq := unit_norm_coordinates w hw
  have he : w*(1-(τ:ℂ)*I*(r:ℂ))=1+(τ:ℂ)*I*(r:ℂ) := by
    apply Complex.ext
    · simp only [mul_re, mul_im, sub_re, sub_im, add_re, one_re, one_im,
        ofReal_re, ofReal_im, I_re, I_im]
      simp only [mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
      have hh : w.re+w.im*(τ*r)=1 := by rw [htr]; field_simp; nlinarith
      nlinarith [hh]
    · simp only [mul_re, mul_im, sub_re, sub_im, add_im, one_re, one_im,
        ofReal_re, ofReal_im, I_re, I_im]
      simp only [mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
      have hh : w.im-w.re*(τ*r)=τ*r := by rw [htr]; field_simp; ring
      nlinarith [hh]
  unfold mobius
  push_cast
  field_simp [hden]
  linear_combination he
theorem unit_circle_arc_parameter (A B : ℝ) (hA : 7/8≤A) (hB : 0<B)
    (hAB : A^2+B^2=1) (w : ℂ) (hw : ‖w‖=1) (hx : A≤w.re) :
    ∃ r : ℝ, |r|≤1 ∧
      w = 1+((2*(B/(1+A)):ℝ):ℂ)*I*mobius (((B/(1+A):ℝ):ℂ)*I) (r:ℂ) := by
  let τ := B/(1+A)
  have hτ : 0<τ := div_pos hB (by linarith)
  have hden : 0<τ*(1+w.re) := mul_pos hτ (by linarith)
  have htA : τ*(1+A)=B := div_mul_cancel₀ B (by linarith : (1+A:ℝ)≠0)
  let r := w.im/(τ*(1+w.re))
  have hwq := unit_norm_coordinates w hw
  have hy : |w.im|≤B := by
    apply (sq_le_sq₀ (abs_nonneg _) hB.le).mp
    rw [sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0≤w.re+A)]
  have hr : |r|≤1 := by
    dsimp only [r]
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    exact hy.trans (by nlinarith)
  refine ⟨r,hr,unit_circle_cayley_identity w hw (by linarith) τ r ?_⟩
  dsimp only [r]
  field_simp
theorem compact_unit_circle_mobius_arc (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0<diam S) (hsmall : diam S≤32/625) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ τ : ℝ, 0<τ ∧ τ≤1/72 ∧
      (∀ w∈S, ∃ r : ℝ, |r|≤1 ∧
        u*w=1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (r:ℂ)) ∧
      (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1)) ∈ (fun w => u*w) '' S ∧
      (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) ∈ (fun w => u*w) '' S := by
  obtain ⟨u,hu,A,B,hA,hB,hBs,hAB,hm,hp,hall⟩ :=
    compact_unit_circle_short_arc S hS hne hunit hpos hsmall
  let τ := B/(1+A)
  have hτ : 0<τ := div_pos hB (by linarith)
  have hτs : τ≤1/72 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<1+A)).mpr
    linarith
  have htA : τ*(1+A)=B := div_mul_cancel₀ B (by linarith : (1+A:ℝ)≠0)
  have hnorm (e : ℝ) (he : e=1 ∨ e= -1) : ‖(A:ℂ)+(e*B:ℝ)*I‖=1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1), one_pow, Complex.sq_norm]
    rcases he with rfl | rfl <;> simp [Complex.normSq_apply] <;> nlinarith
  have heq (e : ℝ) (he : e=1 ∨ e= -1) :
      (A:ℂ)+((e*B:ℝ):ℂ)*I =
        1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (e:ℂ) := by
    apply unit_circle_cayley_identity _ (hnorm e he)
    · simpa using (show (0:ℝ)<A by linarith)
    · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        mul_zero, mul_one, add_zero, zero_add, sub_zero]
      dsimp only [τ]
      field_simp [show (1+A:ℝ)≠0 by linarith]
  refine ⟨u,hu,τ,hτ,hτs,?_,?_,?_⟩
  · intro w hw
    exact unit_circle_arc_parameter A B hA hB hAB (u*w)
      (by rw [norm_mul,hu,hunit w hw,mul_one]) (hall w hw)
  · have he := heq (-1) (Or.inr rfl)
    simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg, ofReal_neg, ofReal_one, one_mul] at he
    rwa [← he]
  · have he := heq 1 (Or.inl rfl)
    simp only [one_mul, ofReal_one] at he
    rwa [← he]
end EHP
