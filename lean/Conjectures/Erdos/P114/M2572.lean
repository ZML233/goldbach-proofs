import Conjectures.Erdos.P114.M0661
import Conjectures.Erdos.P114.M2569
import Conjectures.Erdos.P114.M2502
import Conjectures.Erdos.P114.M0239
import Conjectures.Erdos.P114.M0651
import Conjectures.Erdos.P114.M2504
import Conjectures.Erdos.P114.M0659
import Conjectures.Erdos.P114.M0250
import Conjectures.Erdos.P114.M0265
import Conjectures.Erdos.P114.M0672
import Conjectures.Erdos.P114.M0669
section
noncomputable section
open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal
namespace EHP
theorem quartic_short_arc_family_comparison (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ))
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72) :
    lineDeficit (F 0)-(281/200:ℝ) ≤
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  have hmoved (ζ : ℂ) (hζ : IsCriticalPoint (F ((τ:ℂ)*I)) ζ) :
      ∃ r : ℝ, |r| ≤ 1 ∧ (F ((τ:ℂ)*I)).eval ζ = mobius ((τ:ℂ)*I) (r:ℂ) := by
    obtain ⟨η, hη, he⟩ := critical_value_of_mobius_flow 4 (by norm_num) F
      (ball (0:ℂ) 1) isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected h0
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) (hF 0 h0).2.2 hder
      (by
        intro β hb η hη
        apply mobius_denominator_ne_zero (by simpa only [mem_ball, dist_zero_right] using hb)
        exact hunit η ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; norm_num))).mp hη))
      ((τ:ℂ)*I) hβ ζ hζ
    obtain ⟨r, hr, her⟩ := hcv η hη
    exact ⟨r, hr, by simpa only [her] using he⟩
  have hunitβ (ζ : ℂ) (hζ : IsCriticalPoint (F ((τ:ℂ)*I)) ζ) :
      ‖(F ((τ:ℂ)*I)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hmoved ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  have hs : 1 < curvedRayStart τ (5/2) :=
    lt_of_lt_of_le (by norm_num : (1:ℝ)<625/256) (quartic_curved_start_bounds τ hτ hsmall).1
  have hb := quartic_bounded_interval_comparison F hF hder hunit τ hτ.le hsmall
  have ht := quartic_straight_tail_comparison F hF hder hunit τ hτ.le hsmall
  have hc := quartic_curved_tail_bound (F ((τ:ℂ)*I)) (hF _ hβ).1
    (hF _ hβ).2.1 (hF _ hβ).2.2 τ hτ hsmall hmoved
  have hh := short_arc_comparison_from_errors (F 0) (F ((τ:ℂ)*I))
    (hF 0 h0).1 (hF _ hβ).1 (by rw [(hF 0 h0).2.1]; norm_num)
    ((hF _ hβ).2.1.trans (hF 0 h0).2.1.symm) hunit hunitβ τ (5/2)
    (3/5) (9/40) (29/50) hτ (by norm_num) hs
    (by simpa only [(hF 0 h0).2.1, neg_div] using hb) ht hc
  norm_num only [show (3/5:ℝ)+9/40+29/50 = 281/200 by norm_num,
    (hF 0 h0).2.1] at hh
  exact hh
theorem quartic_real_line_deficit_of_diameter_two (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hdiam : diam (criticalValues p) = 2)
    (hreal : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧ p.eval ζ = (r:ℂ)) :
    (29/20:ℝ) < lineDeficit p := by
  have hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y := by
    by_contra! hh
    have hz : diam (criticalValues p) = 0 := diam_subsingleton (by
      intro x hx y hy
      exact hh x hx y hy)
    linarith
  have hline : criticalValues p ⊆ range (fun t : ℝ => (0:ℂ)+1*(t:ℂ)) := by
    rintro w ⟨ζ, hζ, rfl⟩
    obtain ⟨r, hr, he⟩ := hreal ζ hζ
    exact ⟨r, by simpa using he.symm⟩
  have hb := quartic_line_comparison p hp hd hpair 0 1 (by simp) hline
  have he : affineLineDeficit p 0 1 = lineDeficit p := by
    simp only [affineLineDeficit, lineDeficit, affineLineTruncation,
      inverseLineTruncation, one_mul, zero_add]
  simpa only [hdiam, show (2:ℝ)/2=1 by norm_num, Real.sqrt_one, mul_one, he] using hb
theorem quartic_short_arc_family_circle_margin (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ))
    (hdiam : diam (criticalValues (F 0)) = 2)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72) :
    (9/200:ℝ) <
      (μH[1] ((fun z : ℂ => z^4) ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)))).toReal := by
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hb := quartic_short_arc_family_comparison F hF hder hcv τ hτ hsmall
  have hl := quartic_real_line_deficit_of_diameter_two (F 0) (hF 0 h0).1
    (hF 0 h0).2.1 hdiam hcv
  have hm := inverse_moved_real_length_eq_circle (X^4 : ℂ[X]) (by simp) τ hτ
  simp only [eval_pow, eval_X] at hm
  rw [hm, inverse_moved_real_length_eq_circle (F ((τ:ℂ)*I))
    (by rw [(hF _ hβ).2.1]; norm_num) τ hτ] at hb
  linarith
theorem quartic_short_arc_family_strict (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ))
    (hdiam : diam (criticalValues (F 0)) = 2)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (σ : ℂ) (hpow : σ^4 = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model 4) := by
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hσ : σ ≠ 0 := by
    intro he
    rw [he, zero_pow (by norm_num : 4≠0)] at hpow
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero) hpow.symm
  have hm := quartic_short_arc_family_circle_margin F hF hder hcv hdiam τ hτ hsmall
  have hh := shortArcNormalizedPolynomial_strict_of_circle (F ((τ:ℂ)*I)) (hF _ hβ).1
    (by rw [(hF _ hβ).2.1]; norm_num) τ hτ σ hσ
    (by rw [(hF _ hβ).2.1]; exact hpow) (by rw [(hF _ hβ).2.1]; linarith)
  simpa only [(hF _ hβ).2.1] using hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem quartic_moved_arc_normalized_strict (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = 4) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^4 = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model 4) := by
  let β : ℂ := (τ:ℂ)*I
  have hβ : ‖β‖ < 1 := by
    simp only [β, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hβneg : -β ∈ ball (0:ℂ) 1 := by simpa only [mem_ball, dist_zero_right, norm_neg] using hβ
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint G ζ) : ‖G.eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  obtain ⟨H, hH0, hH, hdH⟩ := exists_global_mobius_polynomial_flow 4 (by norm_num)
    G hG hd hc hunit
  have himage := unit_disk_mobius_critical_values_image 4 (by norm_num) H hH hdH
    (by simpa only [hH0] using hunit) (-β) (by simpa only [norm_neg] using hβ)
  rw [hH0] at himage
  have hreal (ζ : ℂ) (hζ : IsCriticalPoint (H (-β)) ζ) :
      ∃ r : ℝ, |r| ≤ 1 ∧ (H (-β)).eval ζ = (r:ℂ) := by
    have hw : (H (-β)).eval ζ ∈ criticalValues (H (-β)) := ⟨ζ, hζ, rfl⟩
    rw [himage] at hw
    obtain ⟨v, ⟨η, hη, hev⟩, he⟩ := hw
    obtain ⟨r, hr, her⟩ := hcv η hη
    have hv : v = mobius β (r:ℂ) := hev.symm.trans her
    rw [hv, mobius_inverse (imaginary_mobius_real_no_pole τ r)] at he
    exact ⟨r, hr, he.symm⟩
  have hepoints (r : ℝ) (hr : mobius β (r:ℂ) ∈ criticalValues G) :
      (r:ℂ) ∈ criticalValues (H (-β)) := by
    rw [himage]
    exact ⟨mobius β (r:ℂ), hr, mobius_inverse (imaginary_mobius_real_no_pole τ r)⟩
  have hdiam : diam (criticalValues (H (-β))) = 2 := by
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by norm_num)
      rintro x ⟨ζ, hζ, rfl⟩ y ⟨η, hη, rfl⟩
      obtain ⟨r, hr, her⟩ := hreal ζ hζ
      obtain ⟨s, hs, hes⟩ := hreal η hη
      dsimp only
      rw [her, hes, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub r s).trans (by linarith)
    · have hh := dist_le_diam_of_mem
        (criticalValues_finite (H (-β)) (by rw [(hH _ hβneg).2.1]; norm_num)).isCompact.isBounded
        (hepoints (-1) (by simpa [β] using hminus)) (hepoints 1 (by simpa [β] using hplus))
      norm_num [dist_eq_norm] at hh
      exact hh
  have hunit0 (ζ : ℂ) (hζ : IsCriticalPoint (H (-β)) ζ) : ‖(H (-β)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hreal ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  obtain ⟨F, hF0, hF, hdF⟩ := exists_global_mobius_polynomial_flow 4 (by norm_num)
    (H (-β)) (hH _ hβneg).1 (hH _ hβneg).2.1 (hH _ hβneg).2.2 hunit0
  have hback : F β = G := (mobius_flow_restart 4 (by norm_num) F H
    (fun z hz => ⟨(hF z hz).1, (hF z hz).2.1⟩)
    (fun z hz => ⟨(hH z hz).1, (hH z hz).2.1⟩) hdF hdH β hβ hF0).trans hH0
  have hh := quartic_short_arc_family_strict F hF hdF
    (by simpa only [hF0] using hreal) (by simpa only [hF0] using hdiam)
    τ hτ hsmall σ hpow
  change length (shortArcNormalizedPolynomial (F β) σ) < _ at hh
  rwa [hback] at hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology ENNReal
namespace EHP
theorem quartic_small_diameter_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)≤32/625) :
    length p < length (model 4) := by
  obtain ⟨u,hu,τ,hτ,hτs,hvals,hm,hplus⟩ :=
    compact_unit_circle_mobius_arc (criticalValues p)
      (criticalValues_finite p (by omega)).isCompact
      (criticalValues_nonempty_of_two_le p (by omega))
      (by rintro v ⟨ζ,hζ,rfl⟩; exact hcv ζ hζ) hpos hsmall
  have hu0 : u≠0 := by intro he; simp [he] at hu
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by norm_num : 0< (4:ℕ))
  have han : ‖a‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num : (4:ℕ)≠0)).mp
    rw [← norm_pow,ha,norm_inv,hu,inv_one]
  have ha0 : a≠0 := by intro he; simp [he] at han
  let q := affineNormalizedPolynomial p a 0
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a 0 ha0
  have hdq : q.natDegree=4 := (affineNormalizedPolynomial_natDegree p a 0 ha0).trans hd
  have hcq : IsCentered q := affineNormalizedPolynomial_centered_zero p hc a ha0
  have hlq : length q=length p := affineNormalizedPolynomial_unit_length p a han
  have hqimage : criticalValues q=(fun w=>u*w) '' criticalValues p := by
    rw [criticalValues_affineNormalizedPolynomial p a 0 ha0,hd,ha,inv_inv]
  have hqvals (v : ℂ) (hv : v∈criticalValues q) : ∃ r : ℝ, |r|≤1 ∧
      v=1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (r:ℂ) := by
    rw [hqimage] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact hvals w hw
  obtain ⟨σ,hpow⟩ := IsAlgClosed.exists_pow_nat_eq (((2*τ:ℝ):ℂ)*I)
    (by norm_num : 0<(4:ℕ))
  have hτC : ((2*τ:ℝ):ℂ)*I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero
  have hσ : σ≠0 := by intro he; rw [he,zero_pow (by norm_num : (4:ℕ)≠0)] at hpow; exact hτC hpow.symm
  let G := affineNormalizedPolynomial (q-1) σ 0
  have hdsub : (q-1).natDegree=q.natDegree := natDegree_sub_C
  have hG : G.Monic := affineNormalizedPolynomial_monic (q-1)
    (monic_sub_C_of_positive_degree q hq (by omega) 1) σ 0 hσ
  have hdG : G.natDegree=4 :=
    (affineNormalizedPolynomial_natDegree (q-1) σ 0 hσ).trans (hdsub.trans hdq)
  have hcG : IsCentered G := affineNormalizedPolynomial_centered_zero (q-1)
    (isCentered_sub_C q (by omega) hcq 1) σ hσ
  have hGimage := criticalValues_shortArc_inverse q σ hσ
  have hcancel (v : ℂ) :
      (σ^q.natDegree)⁻¹*((1+((2*τ:ℝ):ℂ)*I*v)-1)=v := by
    rw [hdq,hpow]
    have he : (1+((2*τ:ℝ):ℂ)*I*v)-1=(((2*τ:ℝ):ℂ)*I)*v := by ring
    rw [he,inv_mul_cancel_left₀ hτC]
  have hGcv (ζ : ℂ) (hζ : IsCriticalPoint G ζ) : ∃ r : ℝ, |r|≤1 ∧
      G.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ) := by
    have hh : G.eval ζ∈criticalValues G := ⟨ζ,hζ,rfl⟩
    rw [hGimage] at hh
    obtain ⟨v,hv,hev⟩ := hh
    obtain ⟨r,hr,her⟩ := hqvals v hv
    dsimp only at hev
    rw [her,hcancel] at hev
    exact ⟨r,hr,hev.symm⟩
  have hGminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G := by
    rw [hGimage]
    exact ⟨1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1),
      by rwa [hqimage], hcancel _⟩
  have hGplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G := by
    rw [hGimage]
    exact ⟨1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1,
      by rwa [hqimage], hcancel _⟩
  have hlt := quartic_moved_arc_normalized_strict G hG hdG hcG τ hτ hτs
    hGcv hGminus hGplus σ hpow
  rw [shortArcNormalizedPolynomial_inverse q σ hσ,hlq] at hlt
  exact hlt
end EHP
end
end
