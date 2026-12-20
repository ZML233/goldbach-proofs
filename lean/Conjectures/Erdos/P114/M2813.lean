import Conjectures.Erdos.P114.M2780
import Conjectures.Erdos.P114.M0677
import Conjectures.Erdos.P114.M0670
import Conjectures.Erdos.P114.M0374
noncomputable section
open Polynomial Complex Metric Set
namespace EHP.SexticSecondCoefficient
private theorem scalar_chord_lower (c d U V : ℂ) (δ : ℝ) (hd : ‖d‖^6 = δ)
    (hδ : δ ≤ 1/76) (hc : ‖c‖^2 + δ^2 = 1) (hU : ‖U‖ ≤ 2) (hV : ‖V‖ ≤ 59) :
    13/200 ≤ ‖(-7175/82944 : ℂ)*c^2 - (1435/3456:ℂ)*c*d^6*U + d^12*V‖ := by
  let A := (-7175/82944:ℂ)*c^2
  let B := (1435/3456:ℂ)*c*d^6*U
  let D := d^12*V
  have hδ₀ : 0 ≤ δ := hd ▸ pow_nonneg (norm_nonneg d) 6
  have hc₁ : ‖c‖ ≤ 1 := by nlinarith only [hc,sq_nonneg δ,sq_nonneg (‖c‖-1)]
  have hA : ‖A‖ = (7175/82944:ℝ) * (1-δ^2) := by
    dsimp [A]
    rw [norm_mul,norm_pow]
    norm_num [norm_div]
    linarith only [hc]
  have hB : ‖B‖ ≤ (1435/3456:ℝ)*1*(1/76)*2 := by
    dsimp [B]
    simp only [norm_mul,norm_pow,hd]
    rw [show ‖(1435/3456:ℂ)‖ = (1435/3456:ℝ) by norm_num [norm_div]]
    gcongr
  have hD : ‖D‖ ≤ (1/76:ℝ)^2*59 := by
    dsimp [D]
    rw [show 12=6*2 by decide,pow_mul,norm_mul,norm_pow,norm_pow,hd]
    gcongr
  have htri : ‖A‖ ≤ ‖A-B+D‖ + ‖B‖ + ‖D‖ := by
    calc
      ‖A‖ = ‖(A-B+D)+B+(-D)‖ := by congr 1; ring
      _ ≤ (‖A-B+D‖+‖B‖)+‖-D‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = _ := by rw [norm_neg]
  change 13/200 ≤ ‖A-B+D‖
  have hδ₂ := pow_le_pow_left₀ hδ₀ hδ 2
  linarith only [htri,hA,hB,hD,hδ₂]
theorem coefficient_lower_on_short_chord (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : 0 < diam (criticalValues p)/2) (hb : diam (criticalValues p)/2 ≤ 1/76) :
    13/200 ≤ ‖second (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)‖ := by
  let δ := diam (criticalValues p)/2
  change 0 < δ at hδ
  change δ ≤ 1/76 at hb
  obtain ⟨c,hmid,hball⟩ := unit_circle_diameter_disk_of_sq_lt_three (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact (criticalValues_nonempty_of_two_le p (by omega))
    (by rintro v ⟨ζ,hζ,rfl⟩; exact hu ζ hζ) (by
      have hdiam : diam (criticalValues p) = 2*δ := by dsimp [δ]; ring
      rw [hdiam,mul_pow]
      linarith only [pow_le_pow_left₀ hδ.le hb 2])
  change ‖c‖^2 + δ^2 = 1 at hmid
  obtain ⟨d,hed⟩ := IsAlgClosed.exists_pow_nat_eq (δ:ℂ) (by decide : 0<6)
  have hd₀ : d≠0 := by
    intro h
    rw [h,zero_pow (by decide : (6:ℕ)≠0)] at hed
    exact hδ.ne' (Complex.ofReal_eq_zero.mp hed.symm)
  have hand : ‖d‖^6=δ := by rw [←norm_pow,hed,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  let q := affineNormalizedPolynomial (p-C c) d 0
  have hsub : (p-C c).Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdsub : (p-C c).natDegree = 6 := natDegree_sub_C.trans hd
  have hdq : q.natDegree=6 := (affineNormalizedPolynomial_natDegree _ d 0 hd₀).trans hdsub
  have hq : q.Monic := affineNormalizedPolynomial_monic _ hsub d 0 hd₀
  have hcq : IsCentered q :=
    affineNormalizedPolynomial_centered_zero _ (isCentered_sub_C p (by omega) hc c) d hd₀
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖≤1 := by
    have hpζ : IsCriticalPoint p (d*ζ) := by
      have h := (affineNormalizedPolynomial_critical (p-C c) d 0 ζ hd₀).mp hζ
      simpa only [IsCriticalPoint,add_zero,derivative_sub,derivative_C,sub_zero] using h
    have hlocal := hball _ ⟨d*ζ,hpζ,rfl⟩
    change ‖p.eval (d*ζ)-c‖ ≤ δ at hlocal
    simp only [q,affineNormalizedPolynomial_eval,hdsub,eval_sub,eval_C,add_zero,norm_mul,
      norm_inv,norm_pow,hand]
    rw [←div_eq_inv_mul]
    exact (div_le_one hδ).mpr hlocal
  have ea (j : ℕ) (hj : j≤6) :
      d^(6-j)*q.coeff j = (p-C c).coeff j := by
    rw [show q.coeff j = _ from affine_scale_coeff_div (p-C c) 6 hdsub d hd₀ j hj]
    field_simp
  have e₀ : p.coeff 0=c+d^6*q.coeff 0 := by
    have h := ea 0 (by decide)
    simp only [Nat.sub_zero,coeff_sub,coeff_C_zero] at h
    linear_combination -h
  have ej (j : ℕ) (hj : 0<j) (hj' : j≤6) : p.coeff j=d^(6-j)*q.coeff j := by
    simpa [coeff_sub,coeff_C,hj.ne'] using (ea j hj').symm
  rw [e₀,ej 1 (by decide) (by decide),ej 2 (by decide) (by decide),
    ej 3 (by decide) (by decide),ej 4 (by decide) (by decide)]
  change 13/200 ≤ ‖second (c+d^6*q.coeff 0) (d^5*q.coeff 1) (d^4*q.coeff 2)
    (d^3*q.coeff 3) (d^2*q.coeff 4)‖
  rw [second_affine]
  obtain ⟨hf,hs⟩ := coefficient_bounds_on_disk q hq hdq hcq hcv
  exact scalar_chord_lower c d _ _ δ hand hb hmid hf hs
end EHP.SexticSecondCoefficient
