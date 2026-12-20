import Conjectures.Erdos.P114.M0487
import Conjectures.Erdos.P114.M2498
import Conjectures.Erdos.P114.M0676
import Conjectures.Erdos.P114.M0437
import Conjectures.Erdos.P114.M2568
import Conjectures.Erdos.P114.M2575
section
noncomputable section
open Polynomial Metric Set
open scoped ENNReal
namespace EHP
theorem quintic_line_of_scaled_shape_deficit (t : ℝ) (ht : 0 < t)
    (hshape : ∀ u v, QuinticShapeData u v → QuinticShapeBoundAt u v)
    (hcoeff : ∀ q : ℂ[X], q.Monic → q.natDegree=5 → IsCentered q →
      ∀ w e : ℂ, ‖e‖=1 → 0<‖3*q.coeff 3/10‖+‖q.coeff 2/10‖ →
      t * max (7/4*Real.sqrt ‖3*q.coeff 3/10‖) (5/2*‖q.coeff 2/10‖^(1/3:ℝ)) <
        affineLineDeficit q w e) :
    CollinearLineBound 5 (t*(17/16)) := by
  intro p hp hd _ hdiam w e he hcol
  obtain ⟨a,b,u,v,ha,hq,hdq,roots,hunit,hsize⟩ :=
    quintic_farthest_pair_normalization p hp hd (by rw [hdiam]; norm_num)
  let q := affineNormalizedPolynomial p a b
  have hal : ∃ c m : ℂ, criticalValues q ⊆ range (fun t : ℝ => c+m*(t:ℂ)) := by
    refine ⟨(a^p.natDegree)⁻¹*w,(a^p.natDegree)⁻¹*e,?_⟩
    rw [show q=affineNormalizedPolynomial p a b from rfl, criticalValues_affineNormalizedPolynomial p a b ha]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,rfl⟩ := hcol hx
    exact ⟨t,by ring⟩
  have H := hshape u v (quintic_shape_data_of_marked q hq hdq u v roots hunit hal)
  unfold QuinticShapeBoundAt at H
  obtain ⟨hf,hg⟩ := quintic_shape_centered_coefficients q hq hdq u v roots
  rw [←hf,←hg] at H
  have hpos : 0<‖3*(centeredPolynomial q).coeff 3/10‖+‖(centeredPolynomial q).coeff 2/10‖ := by
    by_contra! hz
    have hz₁ : ‖3*(centeredPolynomial q).coeff 3/10‖=0 := by
      linarith only [hz,norm_nonneg (3*(centeredPolynomial q).coeff 3/10),
        norm_nonneg ((centeredPolynomial q).coeff 2/10)]
    have hz₂ : ‖(centeredPolynomial q).coeff 2/10‖=0 := by
      linarith only [hz,hz₁,norm_nonneg ((centeredPolynomial q).coeff 2/10)]
    rw [hz₁,hz₂,Real.sqrt_zero,Real.zero_rpow (by norm_num : (1/3:ℝ)≠0),
      mul_zero,mul_zero,max_self] at H
    exact (not_lt_of_ge (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg diam_nonneg (by norm_num)) _))) H
  obtain ⟨hm,deg,hc,_⟩ := centeredPolynomial_spec q hq (show 0<q.natDegree by rw [hdq]; decide)
  have hh := (mul_lt_mul_of_pos_left H ht).trans (hcoeff (centeredPolynomial q) hm
    (deg.trans hdq) hc ((a^p.natDegree)⁻¹*w) (normalizedTargetDirection p.natDegree a e)
    (normalizedTargetDirection_norm _ a e ha he) hpos)
  rw [centeredPolynomial,affineLineDeficit_comp_translate] at hh
  change _ < affineLineDeficit (affineNormalizedPolynomial p a b) _ _ at hh
  rw [affineLineDeficit_normalized p hp (by omega) a b w e ha he] at hh
  have hn : 0<‖a‖ := norm_pos_iff.mpr ha
  have hs : diam (quinticShapeValues u v)/2=(‖a‖⁻¹)^5 := by
    rw [hdiam] at hsize
    rw [inv_pow]
    field_simp
    nlinarith only [hsize]
  have hr : ((‖a‖⁻¹)^5)^(1/5:ℝ)=‖a‖⁻¹ := by
    simpa only [Nat.cast_ofNat,one_div] using
      (Real.pow_rpow_inv_natCast (inv_nonneg.mpr hn.le) (by decide : (5:ℕ)≠0))
  rw [hs,hr,show t*(17/16*‖a‖⁻¹)=‖a‖⁻¹*(t*(17/16)) by ring] at hh
  exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hn)).mp hh
theorem quintic_line_of_shape_and_phase
    (hshape : ∀ u v, QuinticShapeData u v → QuinticShapeBoundAt u v)
    (hA : ∀ α β q : ℝ, q∈Icc (0:ℝ) (11/32) → ENNReal.ofReal (7/4)<quinticPhaseArea α β 1 q)
    (hB : ∀ α β q : ℝ, q∈Icc (0:ℝ) (33/16) → ENNReal.ofReal (5/2)<quinticPhaseArea α β q 1) :
    CollinearLineBound 5 (17/16) := by
  simpa only [one_mul] using quintic_line_of_scaled_shape_deficit 1 zero_lt_one hshape
    (fun q hq hd hc w e he hpos => by
      simpa only [one_mul] using quintic_deficit_from_phase_areas hA hB q hq hd hc w e he hpos)
end EHP
end
end
section
noncomputable section
open Polynomial Set
open scoped ENNReal
namespace EHP
theorem quintic_comparison_and_equality_of_phase_areas
    (hA : ∀ α β q : ℝ, q∈Icc (0:ℝ) (11/32) → ENNReal.ofReal (7/4)<quinticPhaseArea α β 1 q)
    (hB : ∀ α β q : ℝ, q∈Icc (0:ℝ) (33/16) → ENNReal.ofReal (5/2)<quinticPhaseArea α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p≤length (model 5) ∧ (length p=length (model 5) ↔ IsExtremalForm 5 p) :=
  quintic_comparison_and_equality_of_line
    (quintic_line_of_shape_and_phase quintic_shape_bound hA hB) p hp hd
end EHP
end
end
