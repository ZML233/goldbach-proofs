import Conjectures.Erdos.P114.M0704
import Conjectures.Erdos.P114.M0313
import Conjectures.Erdos.P114.M4485
import Conjectures.Erdos.P114.M0521
import Conjectures.Erdos.P114.M0679
import Conjectures.Erdos.P114.M4341
section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.ConditionalDescent
namespace EHP
theorem octic_coefficients_of_small_affine_deficit (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hsmall : affineLineDeficit p w u ≤ 39/50) :
    ∀ j, 2≤j → j≤8 → ‖p.coeff j‖ ≤ (octicDescentCaps j:ℝ) := by
  have hinit : CoefficientsWithin p 8 #[] := by intro j _ hj; simp at hj
  have hsmall' : affineLineDeficit p w u ≤ ((39/50:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hsmall
  have h3 := step8_3.propagate 8 #[] (39/50) (by norm_num) checked8_3 p hp hd hc w u hu hsmall' hinit
  have h2 : CoefficientsWithin p 8 bounds8_2 :=
    step8_2.propagate 8 bounds8_3 (39/50) (by norm_num) checked8_2 p hp hd hc w u hu hsmall' h3
  have hround : ∀ i : Fin 5, descentEntry bounds8_2 (8-(i.val+2)) ≤ octicDescentCaps (i.val+2) := by
    decide +kernel
  intro j hj hj'
  by_cases h7 : j≤6
  · have hsize : bounds8_2.size=7 := by decide
    have h := h2 (8-j) (by omega) (by rw [hsize]; omega)
    rw [show 8-(8-j)=j by omega] at h
    have hi := hround ⟨j-2,by omega⟩
    simp only [Nat.sub_add_cancel hj] at hi
    exact h.trans (Rat.cast_le.mpr hi)
  · have h₇ : p.coeff 7=0 := by simpa only [IsCentered,hd] using hc
    have h₈ : p.coeff 8=1 := hd ▸ hp.coeff_natDegree
    rcases (by omega : j=7 ∨ j=8) with rfl|rfl <;> norm_num [octicDescentCaps,h₇,h₈]
theorem octic_linear_coefficient_from_signed_variance (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2≤j → j≤6 → ‖p.coeff j‖ ≤ (octicDescentCaps j:ℝ)) :
    227/500 < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hc' : p.coeff 7=0 := by simpa only [IsCentered,hd] using hc
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 8 (by decide) hp hd hdiam v a ha hcol
  rw [SignedVariance.expansion8 p hc' S hS] at hV
  have hall (i : Fin 6) : ‖p.coeff (i.val+1)‖ ≤ (octicDescentCaps (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,octicDescentCaps] using h₁
    · exact hcap _ (by omega) (by omega)
  have hu := norm_variancePolynomialValue_le _ _ hall SignedVariance.terms8
  exact (not_lt_of_ge (hV.trans hu)) (by exact_mod_cast octic_descent_variance_lt_two)
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates
namespace EHP
theorem coefficient_bound_of_rescaled_deficit {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (M L : ℝ) (bound : ∀ q : ℂ[X], q.Monic → q.natDegree=n → IsCentered q →
      ∀ w u : ℂ, ‖u‖=1 → affineLineDeficit q w u ≤ L → ‖q.coeff j‖ ≤ M)
    (r : ℝ) (hr : 0 < r) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1) (hl : affineLineDeficit p w u ≤ r*L) :
    ‖p.coeff j‖ ≤ M*r^(n-j) := by
  let q := affineNormalizedPolynomial p (r:ℂ) 0
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrn : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hs := affineLineDeficit_normalized p hp (by omega) (r:ℂ) 0 w u hr' hu
  rw [hrn] at hs
  have hl' := hs.trans_le ((mul_le_mul_of_nonneg_left hl (inv_pos.mpr hr).le).trans_eq
    (by field_simp : r⁻¹*(r*L)=L))
  have hq := bound q (affineNormalizedPolynomial_monic p hp _ _ hr')
    ((affineNormalizedPolynomial_natDegree p _ _ hr').trans hd)
    (affineNormalizedPolynomial_centered_zero p hc _ hr') _ _
    (normalizedTargetDirection_norm _ _ _ hr' hu) hl'
  have he : q.coeff j=p.coeff j/(r:ℂ)^(n-j) := by
    simp only [q,affineNormalizedPolynomial,map_zero,add_zero,coeff_C_mul,comp_C_mul_X_coeff,hd]
    rw [show (r:ℂ)^n=(r:ℂ)^(n-j)*(r:ℂ)^j by rw [←pow_add,Nat.sub_add_cancel hj]]
    field_simp
  rw [he,norm_div,norm_pow,hrn] at hq
  exact (div_le_iff₀ (pow_pos hr _)).mp hq
namespace Certificates
theorem octic_rescaled_variance_lt_two :
    variancePolynomialMajorant (fun i : Fin 6 => octicStripCaps (i.val+1))
      SignedVariance.terms8 < 2 := by decide +kernel
end Certificates
theorem octic_rescaled_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hl : affineLineDeficit p w u ≤ 77/100) :
    ∀ j, 2 ≤ j → j ≤ 8 → ‖p.coeff j‖ ≤ (octicStripCaps j:ℝ) := by
  have roundUp : ∀ i : Fin 7,
      octicDescentCaps (i.val+2)*(77/78 : ℚ)^(8-(i.val+2)) ≤ octicStripCaps (i.val+2) := by
    decide +kernel
  intro j hj hj'
  have hb := coefficient_bound_of_rescaled_deficit (n:=8) (j:=j) (by decide) hj'
    (octicDescentCaps j) (39/50) (fun q hq hdq hcq v a ha h =>
      octic_coefficients_of_small_affine_deficit q hq hdq hcq v a ha h j hj hj')
    (77/78) (by norm_num) p hp hd hc w u hu (by norm_num; simpa using hl)
  have he := roundUp ⟨j-2,by omega⟩
  simp only [Nat.sub_add_cancel hj] at he
  apply hb.trans
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using
    (Rat.cast_le (K:=ℝ)).mpr he
theorem octic_linear_coefficient_for_strips (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2≤j → j≤6 → ‖p.coeff j‖ ≤ (octicStripCaps j:ℝ)) :
    271/500 < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hc' : p.coeff 7=0 := by simpa only [IsCentered,hd] using hc
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 8 (by decide) hp hd hdiam v a ha hcol
  rw [SignedVariance.expansion8 p hc' S hS] at hV
  have hall (i : Fin 6) : ‖p.coeff (i.val+1)‖ ≤ (octicStripCaps (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,octicStripCaps] using h₁
    · exact hcap _ (by omega) (by omega)
  have hu := norm_variancePolynomialValue_le _ _ hall SignedVariance.terms8
  exact (not_lt_of_ge (hV.trans hu)) (by exact_mod_cast octic_rescaled_variance_lt_two)
end EHP
end
end
