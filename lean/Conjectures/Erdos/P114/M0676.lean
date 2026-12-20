import Conjectures.Erdos.P114.M0511
import Conjectures.Erdos.P114.M0669
import Conjectures.Erdos.P114.M0634
noncomputable section
open Complex Polynomial Set Metric
open scoped ENNReal
namespace EHP
def CollinearLineBound (n : ℕ) (L : ℝ) : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree=n → IsCentered p → diam (criticalValues p)=2 →
    ∀ w₀ u : ℂ, ‖u‖=1 → criticalValues p ⊆ range (fun t : ℝ => w₀+u*(t:ℂ)) →
      L<affineLineDeficit p w₀ u
theorem collinear_line_deficit_of_diameter (n : ℕ) (hn : 0<n) (L : ℝ)
    (hb : CollinearLineBound n L) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (hpos : 0<diam (criticalValues p)) (w₀ u : ℂ) (hu : ‖u‖=1)
    (hcol : criticalValues p ⊆ range (fun t : ℝ => w₀+u*(t:ℂ))) :
    L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹ < affineLineDeficit p w₀ u := by
  let δ := diam (criticalValues p)/2
  have hδ : 0<δ := half_pos hpos
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (δ:ℂ) hn
  have han : ‖a‖^n=δ := by rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have ha₀ : a≠0 := by
    intro h
    rw [h,norm_zero,zero_pow hn.ne'] at han
    exact hδ.ne' han.symm
  let q := affineNormalizedPolynomial p a 0
  have hq := affineNormalizedPolynomial_monic p hp a 0 ha₀
  have hdq := (affineNormalizedPolynomial_natDegree p a 0 ha₀).trans hd
  have hcq := affineNormalizedPolynomial_centered_zero p hc a ha₀
  have hD : diam (criticalValues q)=2 := by
    rw [criticalValues_diam_affineNormalizedPolynomial p a 0 ha₀,hd,han]
    rw [show diam (criticalValues p)=2*δ by dsimp [δ]; ring]
    field_simp
  have hc' : criticalValues q ⊆ range (fun t : ℝ =>
      (a^p.natDegree)⁻¹*w₀ + normalizedTargetDirection p.natDegree a u*(t:ℂ)) := by
    rw [criticalValues_affineNormalizedPolynomial p a 0 ha₀]
    rintro v ⟨w,hw,rfl⟩
    obtain ⟨r,hr⟩ := hcol hw
    refine ⟨r/δ,?_⟩
    change (a^p.natDegree)⁻¹*w₀ + normalizedTargetDirection p.natDegree a u*((r/δ:ℝ):ℂ) =
      (a^p.natDegree)⁻¹*w
    rw [←hr, normalizedTargetDirection,hd,han,ofReal_div r δ]
    have hcancel : (δ:ℂ)*((r:ℂ)/(δ:ℂ))=(r:ℂ) := by
      rw [div_eq_mul_inv,mul_left_comm,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne'),mul_one]
    rw [mul_assoc ((a^n)⁻¹*u) (δ:ℂ) _,hcancel]
    ring
  have hh := hb q hq hdq hcq hD _ _ (normalizedTargetDirection_norm _ a u ha₀ hu) hc'
  rw [affineLineDeficit_normalized p hp (by omega) a 0 w₀ u ha₀ hu,←div_eq_inv_mul] at hh
  change L*δ^(n:ℝ)⁻¹ < _
  rw [←han,Real.pow_rpow_inv_natCast (norm_nonneg a) hn.ne']
  exact (lt_div_iff₀ (norm_pos_iff.mpr ha₀)).mp hh
theorem collinear_real_normalized_bound (n : ℕ) (hn : 0<n) (L : ℝ)
    (hb : CollinearLineBound n L) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hD : diam (criticalValues p)=2)
    (hreal : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) :
    L<lineDeficit p := by
  obtain ⟨hm,hdeg,hc,_⟩ := centeredPolynomial_spec p hp (by omega)
  have hh := hb (centeredPolynomial p) hm (hdeg.trans hd) hc
    (by rwa [criticalValues_centeredPolynomial_eq]) 0 1 (by simp) (by
      rw [criticalValues_centeredPolynomial_eq]
      rintro _ ⟨ζ,hζ,rfl⟩
      obtain ⟨r,_,hr⟩ := hreal ζ hζ
      exact ⟨r,by simpa using hr.symm⟩)
  rwa [←lineDeficit_eq_affine_zero_one,centeredPolynomial,lineDeficit_comp_translate] at hh
theorem collinear_circle_mass (n : ℕ) (hn : 2≤n) (L : ℝ) (hL : 0≤L)
    (hb : CollinearLineBound n L) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (hv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) :
    length p+ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1)+
      ENNReal.ofReal (L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹) ≤
        ENNReal.ofReal (mobiusUniversalBound n) := by
  apply length_add_first_excess_diameter_le_of_line_bound n hn L hL ?_ p hp hd hc hv
  rintro q hq hdq hcq ⟨v₁,h₁,v₂,h₂,hne⟩ w₀ u hu hcol
  exact (collinear_line_deficit_of_diameter n (by omega) L hb q hq hdq hcq
    ((dist_pos.mpr hne).trans_le (dist_le_diam_of_mem
      (criticalValues_finite q (by omega)).isCompact.isBounded h₁ h₂)) w₀ u hu hcol).le
end EHP
