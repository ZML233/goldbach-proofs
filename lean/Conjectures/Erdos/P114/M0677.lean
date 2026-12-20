import Conjectures.Erdos.P114.M0506
import Conjectures.Erdos.P114.M0669
noncomputable section
open Complex Polynomial
namespace EHP
theorem reducedCriticalCoeff_norm (F : ℂ[X]) (n j : ℕ) (hn : 0<n) (hj : j≤n) :
    ‖reducedCriticalCoeff F n j‖ = (1-(j:ℝ)/(n:ℝ))*‖F.coeff j‖ := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  have hnon : 0≤1-(j:ℝ)/(n:ℝ) := sub_nonneg.mpr ((div_le_one hpos).mpr (by exact_mod_cast hj))
  have he : (1-(j:ℂ)/(n:ℂ))=(((1-(j:ℝ)/(n:ℝ)):ℝ):ℂ) := by push_cast; rfl
  rw [reducedCriticalCoeff,norm_mul,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon]
theorem first_monic_derivative_coeff_norm (F : ℂ[X]) (n j : ℕ) (hd : F.natDegree=n) :
    ‖(monicIteratedDerivative F 1).coeff j‖ = (((j+1:ℕ):ℝ)/(n:ℝ))*‖F.coeff (j+1)‖ := by
  simp only [monicIteratedDerivative,Nat.descFactorial_one,hd,Function.iterate_one,coeff_C_mul,
    coeff_derivative,norm_mul,norm_inv,Complex.norm_natCast,←Nat.cast_succ]
  ring
theorem affine_scale_coeff_div (F : ℂ[X]) (n : ℕ) (hd : F.natDegree=n)
    (a : ℂ) (ha : a≠0) (j : ℕ) (hj : j≤n) :
    (affineNormalizedPolynomial F a 0).coeff j = F.coeff j/a^(n-j) := by
  simp only [affineNormalizedPolynomial,map_zero,add_zero,coeff_C_mul,comp_C_mul_X_coeff,hd]
  have he : a^n=a^(n-j)*a^j := by rw [←pow_add,Nat.sub_add_cancel hj]
  rw [he]
  field_simp
theorem normalize_large_linear_coefficient (F : ℂ[X]) (n : ℕ) (hn : 2≤n)
    (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (s : ℝ) (hs : 0<s) (hlin : (n:ℝ)*s^(n-1)≤‖F.coeff 1‖) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree=n ∧ IsCentered G ∧ G.coeff 1=(n:ℂ) ∧
      (∃ v₁ u₁ : ℂ, criticalValues G ⊆ Set.range (fun t : ℝ => v₁+u₁*(t:ℂ))) ∧
      ∀ j, j≤n → ‖G.coeff j‖≤‖F.coeff j‖/s^(n-j) := by
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hnz : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hc₁ : F.coeff 1 ≠ 0 := norm_pos_iff.mp ((mul_pos hn₀ (pow_pos hs _)).trans_le hlin)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (F.coeff 1/(n:ℂ)) (by omega : 0<n-1)
  have ha₀ : a≠0 := by
    intro he
    rw [he,zero_pow (by omega : n-1≠0)] at ha
    exact (div_ne_zero hc₁ hnz) ha.symm
  let G := affineNormalizedPolynomial F a 0
  have hs' : s≤‖a‖ := by
    have he := congrArg norm ha
    simp only [norm_pow,norm_div,Complex.norm_natCast] at he
    by_contra! hh
    have hlt := pow_lt_pow_left₀ hh (norm_nonneg _) (by omega : n-1≠0)
    rw [he] at hlt
    exact hlin.not_gt (by simpa only [mul_comm] using (div_lt_iff₀ hn₀).mp hlt)
  refine ⟨G,affineNormalizedPolynomial_monic F hF a 0 ha₀,
    (affineNormalizedPolynomial_natDegree F a 0 ha₀).trans hd,
    affineNormalizedPolynomial_centered_zero F hc a ha₀,?_,?_,?_⟩
  · change (affineNormalizedPolynomial F a 0).coeff 1=_
    rw [affine_scale_coeff_div F n hd a ha₀ _ (by omega),ha]
    field_simp
  · refine ⟨(a^n)⁻¹*v₀,(a^n)⁻¹*u,?_⟩
    dsimp only [G]
    rw [criticalValues_affineNormalizedPolynomial F a 0 ha₀,hd]
    rintro w ⟨v,hv,rfl⟩
    obtain ⟨t,rfl⟩ := hcol hv
    exact ⟨t,by ring⟩
  · intro j hj
    change ‖(affineNormalizedPolynomial F a 0).coeff j‖≤_
    rw [affine_scale_coeff_div F n hd a ha₀ j hj,norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hs _)
      (pow_le_pow_left₀ hs.le hs' _)
end EHP
