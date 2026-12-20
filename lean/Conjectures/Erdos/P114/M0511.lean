import Conjectures.Erdos.P114.M0495
import Conjectures.Erdos.P114.M0411
noncomputable section
open Complex Polynomial Metric
namespace EHP
theorem criticalValues_centeredPolynomial_eq (p : ℂ[X]) :
    criticalValues (centeredPolynomial p)=criticalValues p := by
  have he := criticalValues_affineNormalizedPolynomial p 1 (centeringShift p) one_ne_zero
  simpa [affineNormalizedPolynomial,centeredPolynomial] using he
theorem affine_line_deficit_of_normalized_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (hd : 0<diam (criticalValues p)) (L : ℝ)
    (hbase : ∀ F : ℂ[X], F.Monic → F.natDegree=p.natDegree → IsCentered F →
      diam (criticalValues F)=2 → L<lineDeficit F)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    L*(diam (criticalValues p)/2)^(p.natDegree:ℝ)⁻¹ < affineLineDeficit p w₀ u := by
  let d : ℝ := diam (criticalValues p)
  have hd2 : 0<d/2 := half_pos hd
  have hu0 : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (((d/2:ℝ):ℂ)*u) hn
  have hnorm : ‖a‖^p.natDegree=d/2 := by
    rw [←norm_pow,ha,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd2]
  have ha0 : a≠0 := by
    intro he
    rw [he,norm_zero,zero_pow hn.ne'] at hnorm
    linarith only [hnorm,hd2]
  let q := p-C w₀
  have hq : q.Monic := hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hqdeg : q.natDegree=p.natDegree := natDegree_sub_C
  let g := affineNormalizedPolynomial q a 0
  have hg := affineNormalizedPolynomial_monic q hq a 0 ha0
  have hgdeg : g.natDegree=p.natDegree := (affineNormalizedPolynomial_natDegree q a 0 ha0).trans hqdeg
  have hcd : diam (criticalValues q)=d := by
    simpa only [q,d,sub_eq_add_neg,←map_neg] using criticalValues_diam_add_C p (-w₀)
  have hdg : diam (criticalValues g)=2 := by
    rw [criticalValues_diam_affineNormalizedPolynomial q a 0 ha0,hqdeg,hnorm,hcd]
    field_simp [show d≠0 from hd.ne']
  obtain ⟨hmon,hdeg,hcent,_⟩ := centeredPolynomial_spec g hg (by rwa [hgdeg])
  have hb := hbase (centeredPolynomial g) hmon (hdeg.trans hgdeg) hcent
    (by rwa [criticalValues_centeredPolynomial_eq])
  rw [centeredPolynomial,lineDeficit_comp_translate,lineDeficit_eq_affine_zero_one] at hb
  have hdr : normalizedTargetDirection q.natDegree a u=1 := by
    rw [normalizedTargetDirection,hqdeg,ha,hnorm]
    rw [mul_assoc,mul_comm u,inv_mul_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hd2.ne') hu0)]
  have hline := affineLineDeficit_normalized q hq (by rwa [hqdeg]) a 0 0 u ha0 hu
  rw [mul_zero,hdr] at hline
  change affineLineDeficit g 0 1 = _ at hline
  rw [hline] at hb
  have hshift : affineLineDeficit q 0 u=affineLineDeficit p w₀ u := by
    simpa only [q,sub_eq_add_neg,←map_neg,add_neg_cancel] using affineLineDeficit_add_C p (-w₀) w₀ u
  rw [hshift,←div_eq_inv_mul] at hb
  change L*(d/2)^(p.natDegree:ℝ)⁻¹ < _
  rw [←hnorm,Real.pow_rpow_inv_natCast (norm_nonneg a) hn.ne']
  exact (lt_div_iff₀ (norm_pos_iff.mpr ha0)).mp hb
end EHP
