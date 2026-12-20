import Conjectures.Erdos.P114.M0703
import Conjectures.Erdos.P114.M0250
import Conjectures.Erdos.P114.M0265
import Conjectures.Erdos.P114.M0672
import Conjectures.Erdos.P114.M0598
import Conjectures.Erdos.P114.M0669
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory
open scoped Topology ENNReal
namespace EHP
def ShortArcFamilyStrict (n : ℕ) (τ : ℝ) : Prop :=
  ∀ (F : ℂ → ℂ[X]),
    (∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β)) →
    (∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) →
    (∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ)) →
    diam (criticalValues (F 0))=2 → ∀ σ : ℂ, σ^n=((2*τ:ℝ):ℂ)*I →
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n)
theorem moved_arc_strict_of_real_family (n : ℕ) (hn : 2≤n)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (ht : τ < 1) (hfamily : ShortArcFamilyStrict n τ)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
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
  obtain ⟨H, hH0, hH, hdH⟩ := exists_global_mobius_polynomial_flow n (by omega)
    G hG hd hc hunit
  have himage := unit_disk_mobius_critical_values_image n (by omega) H hH hdH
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
        (criticalValues_finite (H (-β)) (by rw [(hH _ hβneg).2.1]; omega)).isCompact.isBounded
        (hepoints (-1) (by simpa [β] using hminus)) (hepoints 1 (by simpa [β] using hplus))
      norm_num [dist_eq_norm] at hh
      exact hh
  have hunit0 (ζ : ℂ) (hζ : IsCriticalPoint (H (-β)) ζ) : ‖(H (-β)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hreal ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  obtain ⟨F, hF0, hF, hdF⟩ := exists_global_mobius_polynomial_flow n (by omega)
    (H (-β)) (hH _ hβneg).1 (hH _ hβneg).2.1 (hH _ hβneg).2.2 hunit0
  have hback : F β = G := (mobius_flow_restart n (by omega) F H
    (fun z hz => ⟨(hF z hz).1, (hF z hz).2.1⟩)
    (fun z hz => ⟨(hH z hz).1, (hH z hz).2.1⟩) hdF hdH β hβ hF0).trans hH0
  have hh := hfamily F hF hdF (by simpa only [hF0] using hreal)
    (by simpa only [hF0] using hdiam) σ hpow
  change length (shortArcNormalizedPolynomial (F β) σ) < _ at hh
  rwa [hback] at hh
theorem moved_arc_strict_of_energy_error (n : ℕ) (hn : 6≤n)
    (L : ℝ) (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/1000)
    (hmargin : shortArcLengthError n τ ≤ L)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
  refine moved_arc_strict_of_real_family n (by omega) G hG hd hc τ hτ (by linarith)
    ?_ hcv hminus hplus σ hpow
  intro F hF hdF hreal hdiam a ha
  have hf := hF 0 (mem_ball_self zero_lt_one)
  exact short_arc_family_strict_of_energy_error n hn F hF hdF hreal L
    (hline (F 0) hf.1 hf.2.1 hdiam hreal) τ hτ ht hmargin a ha
theorem moved_arc_strict_of_error (n : ℕ) (hn : 6≤n)
    (L : ℝ) (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/1000)
    (hmargin : 64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt n*τ^(1-(n:ℝ)⁻¹) ≤ L)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
  exact moved_arc_strict_of_energy_error n hn L hline G hG hd hc τ hτ ht
    ((shortArcLengthError_le_large n hn τ hτ ht).trans hmargin) hcv hminus hplus σ hpow
theorem moved_arc_strict_of_normalized_line_bound (n : ℕ) (hn : 6≤n)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → 3/4<lineDeficit p)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/(128*(n:ℝ)^2))
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
  exact moved_arc_strict_of_error n hn (3/4) hline G hG hd hc τ hτ
    (hsmall.trans (degree_short_arc_cutoff_le n hn))
    (large_short_arc_error_cutoff n τ (by exact_mod_cast hn) hτ hsmall) hcv hminus hplus σ hpow
end EHP
end
end
section
noncomputable section
open Complex Metric Set
namespace EHP
theorem mobius_arc_endpoint_separation (τ : ℝ) (hτ : 0≤τ) :
    ‖(1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) -
      (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1))‖ = 4*τ/(1+τ^2) := by
  let β : ℂ := (τ:ℂ)*I
  let c : ℂ := ((2*τ:ℝ):ℂ)*I
  have hm : 1-β*(-1) ≠ 0 := by simpa [β] using imaginary_mobius_real_no_pole τ (-1)
  have hp : 1-β*1 ≠ 0 := by simpa [β] using imaginary_mobius_real_no_pole τ 1
  have hs₁ : ‖1-β*1‖^2 = 1+τ^2 := by simpa [β] using norm_imaginary_mobius_denominator_sq τ 1
  have hs₂ : ‖1-β*(-1)‖^2 = 1+τ^2 := by simpa [β] using norm_imaginary_mobius_denominator_sq τ (-1)
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs₂.trans hs₁.symm)
  have hprod : ‖1-β*1‖*‖1-β*(-1)‖ = 1+τ^2 := by rw [he, ← sq, hs₁]
  have hc : ‖c‖ = 2*τ := by simp [c, abs_of_nonneg hτ]
  have htwo : ‖(1:ℂ)-(-1)‖=(2:ℝ) := by norm_num
  change ‖(1+c*mobius β 1) - (1+c*mobius β (-1))‖=_
  calc
    _ = ‖c‖*‖mobius β 1-mobius β (-1)‖ := by rw [←norm_mul]; congr 1; ring
    _ = _ := by rw [hc,norm_mobius_sub β 1 (-1) hp hm,hprod,htwo]; ring
theorem mobius_arc_chord_le_diameter (S : Set ℂ) (hS : Bornology.IsBounded S)
    (u : ℂ) (hu : ‖u‖=1) (τ : ℝ) (hτ : 0<τ)
    (hminus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1)) ∈ (fun w => u*w) '' S)
    (hplus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) ∈ (fun w => u*w) '' S) :
    2*τ/(1+τ^2) ≤ diam S/2 := by
  obtain ⟨a,ha,hae⟩ := hplus
  obtain ⟨b,hb,hbe⟩ := hminus
  have hd : ‖u*a-u*b‖ ≤ diam S := by
    rw [←mul_sub,norm_mul,hu,one_mul]
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS ha hb
  change u*a=_ at hae
  change u*b=_ at hbe
  rw [hae,hbe,mobius_arc_endpoint_separation τ hτ.le] at hd
  convert div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ)≤2) using 1; ring
theorem mobius_arc_parameter_le_half_diameter (S : Set ℂ) (hS : Bornology.IsBounded S)
    (u : ℂ) (hu : ‖u‖=1) (τ : ℝ) (hτ : 0<τ) (hτ₁ : τ≤1)
    (hminus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1)) ∈ (fun w => u*w) '' S)
    (hplus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) ∈ (fun w => u*w) '' S) :
    τ ≤ diam S/2 := by
  have hd := mobius_arc_chord_le_diameter S hS u hu τ hτ hminus hplus
  have hh : 2*τ ≤ 4*τ/(1+τ^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hs : τ^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hτ₁) (show 0≤1+τ by linarith)]
    nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hs)]
  calc
    τ ≤ (4*τ/(1+τ^2))/2 := by linarith only [hh]
    _ = 2*τ/(1+τ^2) := by ring
    _ ≤ _ := hd
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology ENNReal
namespace EHP
theorem short_arc_strict_of_chord_family (n : ℕ) (hn : 2≤n)
    (D : ℝ) (hsize : 2*D ≤ 32/625)
    (hfamily : ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 → 2*τ/(1+τ^2) ≤ D → ShortArcFamilyStrict n τ)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤D) :
    length p < length (model n) := by
  obtain ⟨u,hu,τ,hτ,hτs,hvals,hm,hplus⟩ :=
    compact_unit_circle_mobius_arc (criticalValues p)
      (criticalValues_finite p (by omega)).isCompact
      (criticalValues_nonempty_of_two_le p (by omega))
      (by rintro v ⟨ζ,hζ,rfl⟩; exact hcv ζ hζ) hpos
      (by linarith only [hsmall,hsize])
  have hch := mobius_arc_chord_le_diameter (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact.isBounded u hu τ hτ hm hplus
  have hu0 : u≠0 := by intro he; simp [he] at hu
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by omega : 0<n)
  have han : ‖a‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by omega : n≠0)).mp
    rw [← norm_pow,ha,norm_inv,hu,inv_one]
  have ha0 : a≠0 := by intro he; simp [he] at han
  let q := affineNormalizedPolynomial p a 0
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a 0 ha0
  have hdq : q.natDegree=n := (affineNormalizedPolynomial_natDegree p a 0 ha0).trans hd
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
    (by omega : 0<n)
  have hτC : ((2*τ:ℝ):ℂ)*I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero
  have hσ : σ≠0 := by intro he; rw [he,zero_pow (by omega : n≠0)] at hpow; exact hτC hpow.symm
  let G := affineNormalizedPolynomial (q-1) σ 0
  have hdsub : (q-1).natDegree=q.natDegree := natDegree_sub_C
  have hG : G.Monic := affineNormalizedPolynomial_monic (q-1)
    (monic_sub_C_of_positive_degree q hq (by omega) 1) σ 0 hσ
  have hdG : G.natDegree=n :=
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
  have hlt := moved_arc_strict_of_real_family n hn G hG hdG hcG τ hτ (by linarith only [hτs])
    (hfamily τ hτ hτs (hch.trans hsmall)) hGcv hGminus hGplus σ hpow
  rw [shortArcNormalizedPolynomial_inverse q σ hσ,hlq] at hlt
  exact hlt
theorem short_arc_strict_of_chord_energy_error (n : ℕ) (hn : 6≤n)
    (D L : ℝ) (hsize : 2*D ≤ 32/625)
    (hcut : ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 → 2*τ/(1+τ^2) ≤ D →
      τ ≤ 1/1000 ∧ shortArcLengthError n τ ≤ L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤D) :
    length p < length (model n) := by
  refine short_arc_strict_of_chord_family n (by omega) D hsize ?_ p hp hd hc hcv hpos hsmall
  intro τ hτ ht hch F hF hdF hreal hdiam σ hpow
  obtain ⟨hτcut,hmargin⟩ := hcut τ hτ ht hch
  have hf := hF 0 (mem_ball_self zero_lt_one)
  exact short_arc_family_strict_of_energy_error n hn F hF hdF hreal L
    (hline (F 0) hf.1 hf.2.1 hdiam hreal) τ hτ hτcut hmargin σ hpow
theorem short_arc_strict_of_chord_cutoff (n : ℕ) (hn : 6≤n)
    (D L : ℝ) (hcut : ShortArcCutoff n D L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤D) :
    length p < length (model n) := by
  refine short_arc_strict_of_chord_energy_error n hn D L hcut.1 ?_ hline
    p hp hd hc hcv hpos hsmall
  intro τ hτ ht hch
  obtain ⟨hτcut,herr⟩ := hcut.2 τ hτ ht hch
  exact ⟨hτcut,(shortArcLengthError_le_large n hn τ hτ hτcut).trans herr⟩
theorem short_arc_strict_of_normalized_line_bound (n : ℕ) (hn : 6≤n)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → 3/4<lineDeficit p)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤1/(128*(n:ℝ)^2)) :
    length p < length (model n) := by
  exact short_arc_strict_of_chord_cutoff n hn _ (3/4)
    (shortArcCutoff_of_old_cutoff n hn _ _ le_rfl le_rfl) hline p hp hd hc hcv hpos hsmall
end EHP
end
end
