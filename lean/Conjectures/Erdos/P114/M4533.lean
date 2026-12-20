import Conjectures.Erdos.P114.M0663
import Conjectures.Erdos.P114.M0514
import Conjectures.Erdos.P114.M0708
import Conjectures.Erdos.P114.M4520
import Conjectures.Erdos.P114.M4530
import Conjectures.Erdos.P114.M0715
import Conjectures.Erdos.P114.M4365
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem octic_curved_tail_to_middle (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/790) : curvedTailRelativeChange p τ 3 ≤ 1/2 := by
  have hn : 2≤p.natDegree := by omega
  let : NeZero p.natDegree := ⟨by omega⟩
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hu
  have hg (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (hgp t ht).1
  obtain ⟨H,hH0,hH1,hHa,hHp⟩ := exists_exterior_jacobian_square_root p (by omega) g hg0 hga hg
  have hH (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (hHp t ht).1
  obtain ⟨hs,hs'⟩ := octic_curved_start_bounds τ hτ ht
  obtain ⟨hrow,hT⟩ := finite_high_pair_rows p.natDegree hn (by omega) _ hs
  obtain ⟨hW,hA⟩ := large_curved_linear_square (p.natDegree:ℝ)⁻¹ (curvedRayStart τ 3)
    (by rw [hd]; norm_num) (by linarith only [hs])
  have hE : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ (3/2:ℝ)^2 := by
    rw [hd]; exact octic_universal_energy.trans (by norm_num)
  have hm := exterior_curved_tail_bound p hp hn hu g H hg0 hga hg hH0 hH1 hHa hH
    τ 3 (41/3) (3/2) (8/5) hτ (by norm_num) (by linarith only [hs])
    (by linarith only [ht]) (by norm_num) (by norm_num) (by norm_num) hE hrow hT hW hA
  let a := fun j => iteratedDeriv j H 0/(j.factorial:ℂ)
  obtain ⟨hsum,hcap⟩ := exterior_coefficient_square_sum_bound p hp hn hu g H hg0 hga hg hH0 hH1 hHa hH
  have htail : Summable (fun j => ‖a (j+2)‖^2) := (summable_nat_add_iff 2).mpr hsum
  have hc := (htail.le_tsum (p.natDegree-2) (fun j _ => sq_nonneg ‖a (j+2)‖)).trans (hcap.trans hE)
  rw [Nat.sub_add_cancel hn] at hc
  have him : (a p.natDegree).im ≤ 3/2 :=
    (Complex.im_le_norm _).trans ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hc)
  change (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)).im ≤ 3/2 at him
  rw [hd] at hm him
  norm_num only [Nat.cast_ofNat,show (8:ℝ)⁻¹/2=1/16 by norm_num,
    show 1-(8:ℝ)⁻¹=7/8 by norm_num,show 1+(8:ℝ)⁻¹=9/8 by norm_num] at hm
  apply hm.trans
  convert octic_curved_error_endpoint τ _ _ hτ.le ht (by linarith only [hs]) hs' him using 1; norm_num
theorem octic_short_arc_family_to_middle (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/790) :
    ShortArcFamilyStrict 8 τ := by
  intro F hF hdF hreal hdiam σ hpow
  have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  let β : ℂ := (τ:ℂ)*I
  have hnorm : ‖β‖=τ := by simp [β,abs_of_pos hτ]
  have hβ : β∈ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hnorm]; linarith
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖≤1 := by
    obtain ⟨r,hr,he⟩ := hreal ζ hζ
    simpa only [he,Complex.norm_real,Real.norm_eq_abs] using hr
  have hunitβ (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) : ‖(F β).eval ζ‖≤1 := by
    have hw : (F β).eval ζ∈criticalValues (F β) := ⟨ζ,hζ,rfl⟩
    rw [unit_disk_mobius_critical_values_image 8 (by decide) F hF hdF hunit β
      (by rw [hnorm]; linarith)] at hw
    obtain ⟨_,⟨η,hη,rfl⟩,he⟩ := hw
    obtain ⟨r,hr,her⟩ := hreal η hη
    rw [←he]
    change ‖mobius β ((F 0).eval η)‖ ≤ 1
    rw [her]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  have hf0 := hF 0 h0
  have hfβ := hF β hβ
  have hd0 := hf0.2.1
  have hdβ := hfβ.2.1
  have hbound := bounded_interval_relative_length_comparison 8 (by decide) F hF hdF hunit
    3 τ (by norm_num) hτ.le (by linarith)
  have hb := octic_bounded_error_endpoint τ hτ.le ht
  have hcore := hbound.trans (show _ ≤ (1/8:ℝ) by
    convert hb using 1; norm_num)
  have hsub : ball (0:ℂ) (1/3:ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  let : NeZero (2*8) := ⟨by decide⟩
  have htail := mobius_straight_tail_comparison 8 (by decide) F (1/3) 3
    (by norm_num) (by norm_num) (by norm_num)
    (fun β hβ => ⟨(hF β (hsub hβ)).1,(hF β (hsub hβ)).2.1⟩) hf0.2.2
    (fun j β hβ => hdF j β (hsub hβ)) hunit β (by rw [hnorm]; linarith)
  dsimp only at htail
  rw [hnorm] at htail
  have he := octic_straight_error_endpoint τ _ hτ.le ht (mobius_energy_bounds 8 (by decide)).1
    (octic_universal_energy.trans (by norm_num))
  have hstraight := htail.trans (show _ ≤ (1/8:ℝ) by
    convert he using 1; norm_num)
  have hcurve := octic_curved_tail_to_middle (F β) hfβ.1 hdβ hunitβ τ hτ ht
  have hs := (octic_curved_start_bounds τ hτ ht).1
  have hcomp := short_arc_comparison_from_errors (F 0) (F β) hf0.1 hfβ.1
    (by omega) (hdβ.trans hd0.symm) hunit hunitβ τ 3 (1/8) (1/8) (1/2) hτ (by norm_num)
    (by linarith only [hs]) (by simpa only [hd0] using hcore) hstraight hcurve
  rw [hd0] at hcomp
  have hline := collinear_real_normalized_bound 8 (by decide) _ collinear_line_bound_eight
    (F 0) hf0.1 hd0 hdiam hreal
  have hmodel := inverse_moved_real_length_eq_circle (X^8:ℂ[X]) (by rw [natDegree_X_pow]; decide) τ hτ
  simp only [eval_pow,eval_X] at hmodel
  rw [hmodel,inverse_moved_real_length_eq_circle (F β) (by omega) τ hτ] at hcomp
  have hσ : σ≠0 := by
    intro hh
    rw [hh,zero_pow (by decide : 8≠0)] at hpow
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero) hpow.symm
  have h := shortArcNormalizedPolynomial_strict_of_circle (F β) hfβ.1 (by omega)
    τ hτ σ hσ (by rwa [hdβ]) (by rw [hdβ]; linarith only [hcomp,hline])
  simpa only [hdβ] using h
theorem octic_short_arc_strict_to_middle (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hs : diam (criticalValues p)/2≤1/400) :
    length p < length (model 8) := by
  refine short_arc_strict_of_chord_family 8 (by decide) (1/400) (by norm_num) ?_ p hp hd hc hu hpos hs
  intro τ hτ ht hch
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hch' := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hch
  exact octic_short_arc_family_to_middle τ hτ (by linarith only [hsq,hch'])
end EHP
end
end
section
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
open Certificates
theorem octic_not_maximizing_middle (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hlo : 1/400≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤3/25) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean 8 (by decide) 8
    FiniteCircle.octicMiddleCells FiniteCircle.octicMiddleCells_checked
    (1589/1000) (21263/10000) (77/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) octic_universal_energy ?_ ?_ collinear_line_bound_eight
    ?_ ?_ p hp hd hc (by linarith only [hlo]) ?_ ?_
  · apply chordExteriorCoefficientBound_of_energy 8 (by decide) _ (by norm_num)
    exact octic_universal_energy.trans (by norm_num)
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · intro δ _ hδ hδ₀ _
    have hδ' : δ≤3/25 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hδ
    have hs := pow_le_pow_left₀ hδ₀ hδ' 2
    norm_num [chordMeanFactor] at hs ⊢
    linarith only [hs]
  · convert octic_universal_gap using 1; norm_num
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hhi
theorem octic_maximizer_diameter_alternatives (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p)
    (hpos : 0<diam (criticalValues p)) :
    let δ := diam (criticalValues p)/2
    (1/1445<δ ∧ δ<1/400) ∨ (3/25<δ ∧ δ<7/12) := by
  let δ := diam (criticalValues p)/2
  have hcrit := critical_values_on_unit_circle_of_maximal 8 (by decide) p hp hd hm
  have hu (ζ : ℂ) (hz : IsCriticalPoint p ζ) := hcrit _ ⟨ζ,hz,rfl⟩
  have hmod := hm (model 8) (monic_X_pow_sub_C 1 (by decide : 8≠0)) (natDegree_X_pow_sub_C (1 : ℂ))
  have hs : 1/1445 < δ := by
    by_contra! h
    exact (octic_short_arc_strict_to_1445 p hp hd hc hu hpos h).not_ge hmod
  have hl : δ < 7/12 := by
    by_contra! h
    exact (octic_large_diameter_strict_from_seven_twelfths p hp hd hc hu h).not_ge hmod
  by_cases h : δ < 1/400
  · exact Or.inl ⟨hs,h⟩
  · refine Or.inr ⟨?_,hl⟩
    by_contra! hhi
    exact octic_not_maximizing_middle p hp hd hc (le_of_not_gt h) hhi hm
theorem octic_maximizer_diameter_interval (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p)
    (hpos : 0<diam (criticalValues p)) :
    3/25 < diam (criticalValues p)/2 ∧ diam (criticalValues p)/2 < 7/12 := by
  rcases octic_maximizer_diameter_alternatives p hp hd hc hm hpos with h | h
  · have hv := critical_values_on_unit_circle_of_maximal 8 (by decide) p hp hd hm
    have hshort := octic_short_arc_strict_to_middle p hp hd hc
      (fun ζ hζ => hv _ ⟨ζ,hζ,rfl⟩) hpos h.2.le
    exact False.elim (hshort.not_ge
      (hm (model 8) (monic_X_pow_sub_C 1 (by decide : 8≠0)) (natDegree_X_pow_sub_C (1 : ℂ))))
  · exact h
end EHP
end
end
