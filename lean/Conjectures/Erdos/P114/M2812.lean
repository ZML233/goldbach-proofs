import Conjectures.Erdos.P114.M0677
import Conjectures.Erdos.P114.M0455
noncomputable section
open Complex Polynomial
namespace EHP
theorem normalize_line_at_coefficient (p : ℂ[X]) (n k : ℕ) (hk : k<n) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p) (v : ℝ) (hv : 0<v) (hsize : v≤‖p.coeff k‖)
    (w u : ℂ) (hu : ‖u‖=1) :
    ∃ (s : ℝ) (q : ℂ[X]) (w' u' : ℂ), 1≤s ∧ q.Monic ∧ q.natDegree=n ∧ IsCentered q ∧
      q.coeff k=(v:ℂ) ∧ (∀ j≤n, ‖q.coeff j‖=‖p.coeff j‖/s^(n-j)) ∧
      ‖u'‖=1 ∧ s*affineLineDeficit q w' u'=affineLineDeficit p w u := by
  have vk : (v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have pk : p.coeff k≠0 := norm_pos_iff.mp (hv.trans_le hsize)
  obtain ⟨a,power⟩ := IsAlgClosed.exists_pow_nat_eq (p.coeff k/(v:ℂ)) (by omega : 0<n-k)
  have ha : a≠0 := by
    intro h
    rw [h,zero_pow (by omega : n-k≠0)] at power
    exact div_ne_zero pk vk power.symm
  have hnorm := congrArg norm power
  simp only [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] at hnorm
  have ge : 1≤‖a‖ := by
    by_contra! smaller
    have lt := pow_lt_pow_left₀ smaller (norm_nonneg a) (by omega : n-k≠0)
    rw [one_pow,hnorm] at lt
    exact hsize.not_gt (by simpa only [one_mul] using (div_lt_iff₀ hv).mp lt)
  let q := affineNormalizedPolynomial p a 0
  let w' := (a^p.natDegree)⁻¹*w
  let u' := normalizedTargetDirection p.natDegree a u
  refine ⟨‖a‖,q,w',u',ge,affineNormalizedPolynomial_monic p hp a 0 ha,
    (affineNormalizedPolynomial_natDegree p a 0 ha).trans hd,
    affineNormalizedPolynomial_centered_zero p hc a ha,?_,?_,
    normalizedTargetDirection_norm p.natDegree a u ha hu,?_⟩
  · change (affineNormalizedPolynomial p a 0).coeff k=_
    rw [affine_scale_coeff_div p n hd a ha k hk.le,power]
    field_simp
  · intro j hj
    change ‖(affineNormalizedPolynomial p a 0).coeff j‖=_
    rw [affine_scale_coeff_div p n hd a ha j hj,norm_div,norm_pow]
  · have h := affineLineDeficit_normalized p hp (by omega) a 0 w u ha hu
    change ‖a‖ * affineLineDeficit (affineNormalizedPolynomial p a 0) _ _=_
    rw [h,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr ha)]
theorem exists_line_with_fixed_coefficient (p : ℂ[X]) (n k : ℕ) (hk : k<n) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p) (v : ℝ) (hv : 0<v) (hsize : v≤‖p.coeff k‖)
    (w u : ℂ) (hu : ‖u‖=1) :
    ∃ (q : ℂ[X]) (w' u' : ℂ), q.Monic ∧ q.natDegree=n ∧ IsCentered q ∧ ‖q.coeff k‖=v ∧
      (∀ j≤n, ‖q.coeff j‖≤‖p.coeff j‖) ∧ ‖u'‖=1 ∧
      affineLineDeficit q w' u' ≤ affineLineDeficit p w u := by
  obtain ⟨s,q,w',u',hs,hq,hdq,hcq,hkq,norms,hu',scale⟩ :=
    normalize_line_at_coefficient p n k hk hp hd hc v hv hsize w u hu
  refine ⟨q,w',u',hq,hdq,hcq,by rw [hkq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv],
    ?_,hu',?_⟩
  · intro j hj
    rw [norms j hj]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hs)
  · rw [←scale]
    exact le_mul_of_one_le_left (affineLineDeficit_nonneg q hq (by omega) w' u' hu') hs
end EHP
