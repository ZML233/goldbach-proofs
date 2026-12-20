import Conjectures.Erdos.P114.M0655
import Conjectures.Erdos.P114.M0662
import Conjectures.Erdos.P114.M0661
import Conjectures.Erdos.P114.M0667
import Conjectures.Erdos.P114.M0699
import Conjectures.Erdos.P114.M0250
import Conjectures.Erdos.P114.M0659
import Conjectures.Erdos.P114.M0651
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
def shortArcLengthError (n : ℕ) (τ : ℝ) : ℝ :=
  (41*(n:ℝ) + (3*(n:ℝ)^2+4*(n:ℝ)))*τ +
    curvedTailEnergyError n τ (curvedRayStart τ 3)
theorem shortArcLengthError_le_large (n : ℕ) (hn : 6 ≤ n) (τ : ℝ)
    (hτ : 0 < τ) (ht : τ ≤ 1/1000) :
    shortArcLengthError n τ ≤ 64*(n:ℝ)^2*τ +
      8*(n:ℝ)*Real.sqrt (n:ℝ)*τ^(1-(n:ℝ)⁻¹) := by
  have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hs₁,hs₂⟩ := large_curved_start_bounds τ hτ ht
  have hcurve := large_curved_error (n:ℝ) τ (Real.sqrt ((n:ℝ)/3)) _
    hnR hτ.le le_rfl (by linarith only [hs₁] : 0 ≤ curvedRayStart τ 3) hs₂
  rw [max_eq_right (Real.sqrt_nonneg _)] at hcurve
  have hc : 41*(n:ℝ)+(3*(n:ℝ)^2+4*(n:ℝ)) ≤ 25*(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤(n:ℝ)-6 by linarith),
      sq_nonneg (n:ℝ)]
  unfold shortArcLengthError curvedTailEnergyError
  linarith only [hcurve,mul_le_mul_of_nonneg_right hc hτ.le]
theorem short_arc_family_comparison_by_energy (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/1000) :
    lineDeficit (F 0) - shortArcLengthError n τ ≤
      (μH[1] ((fun z : ℂ => z^n) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
  have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  let β : ℂ := (τ:ℂ)*I
  have hnorm : ‖β‖=τ := by simp [β,abs_of_pos hτ]
  have hβ : β∈ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hnorm]; linarith
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖≤1 := by
    obtain ⟨r,hr,he⟩ := hcv ζ hζ
    simpa only [he,Complex.norm_real,Real.norm_eq_abs] using hr
  have hunitβ (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) : ‖(F β).eval ζ‖≤1 := by
    have hw : (F β).eval ζ ∈ criticalValues (F β) := ⟨ζ,hζ,rfl⟩
    rw [unit_disk_mobius_critical_values_image n (by omega) F hF hder hunit β (by rw [hnorm]; linarith)] at hw
    obtain ⟨v,⟨η,hη,rfl⟩,he⟩ := hw
    obtain ⟨r,hr,her⟩ := hcv η hη
    rw [←he]
    change ‖mobius β ((F 0).eval η)‖≤1
    rw [her]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  have hd₀ := (hF 0 h0).2.1
  have hdβ := (hF β hβ).2.1
  have hc := (bounded_interval_relative_length_comparison n (by omega) F hF hder hunit
    3 τ (by norm_num) hτ.le (by linarith)).trans (large_bounded_interval_error n hn τ hτ.le ht)
  let : NeZero (2*n) := ⟨by omega⟩
  have hsub : ball (0:ℂ) (1/3:ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have ht' := mobius_straight_tail_comparison n (by omega) F (1/3) 3
    (by norm_num) (by norm_num) (by norm_num)
    (fun β hβ => ⟨(hF β (hsub hβ)).1,(hF β (hsub hβ)).2.1⟩) (hF 0 h0).2.2
    (fun j β hβ => hder j β (hsub hβ)) hunit β (by rw [hnorm]; linarith)
  dsimp only at ht'
  rw [hnorm] at ht'
  norm_num only [show 1/(1-(1/3:ℝ)) = 3/2 by norm_num,show (3/2:ℝ)/3=1/2 by norm_num] at ht'
  have henergy := mobius_energy_bounds n (by omega)
  have hE : mobiusUniversalBound n/(2*Real.pi)-1 ≤ (n:ℝ)/3 :=
    henergy.2.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) Real.pi_gt_three.le)
  have herr := short_arc_straight_error n hn τ _ hτ.le ht henergy.1 hE
  norm_num only [] at herr
  have hstraight := ht'.trans herr
  have hcurve := curved_tail_bound_by_energy (F β) (hF β hβ).1 (by omega) hunitβ τ hτ ht
  rw [hdβ] at hcurve
  have hs := (large_curved_start_bounds τ hτ ht).1
  have hh := short_arc_comparison_from_errors (F 0) (F β) (hF 0 h0).1 (hF β hβ).1
    (by omega) (hdβ.trans hd₀.symm) hunit hunitβ τ 3 (41*(n:ℝ)*τ) ((3*(n:ℝ)^2+4*(n:ℝ))*τ) _
    hτ (by norm_num) (by linarith only [hs]) (by simpa only [hd₀] using hc) hstraight hcurve
  rw [hd₀] at hh
  unfold shortArcLengthError
  linarith only [hh]
theorem large_short_arc_family_comparison (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/1000) :
    lineDeficit (F 0) - (64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt (n:ℝ)*τ^(1-(n:ℝ)⁻¹)) ≤
      (μH[1] ((fun z : ℂ => z^n) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
  have h := short_arc_family_comparison_by_energy n hn F hF hder hcv τ hτ ht
  linarith only [h,shortArcLengthError_le_large n hn τ hτ ht]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem degree_short_arc_cutoff_le (n : ℕ) (hn : 6≤n) :
    1/(128*(n:ℝ)^2) ≤ 1/1000 := by
  have hnR : (6:ℝ)≤n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<1000)).mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤(n:ℝ)-6 by linarith)]
def ShortArcCutoff (n : ℕ) (D L : ℝ) : Prop :=
  2*D≤32/625 ∧ ∀ τ : ℝ, 0<τ → τ≤1/72 → 2*τ/(1+τ^2)≤D →
    τ≤1/1000 ∧ 64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt n*τ^(1-(n:ℝ)⁻¹)≤L
theorem shortArcCutoff_of_chord (n : ℕ) (hn : 6≤n) (D L : ℝ)
    (hD : D≤2/(129*(n:ℝ)^2)) (hL : 3/4≤L) : ShortArcCutoff n D L := by
  have hnR : (6:ℝ)≤n := by exact_mod_cast hn
  have hs := (le_div_iff₀ (by positivity : (0:ℝ)<129*(n:ℝ)^2)).mp hD
  have hn2 : 36≤(n:ℝ)^2 := by nlinarith only [sq_nonneg ((n:ℝ)-6),hnR]
  constructor
  · by_cases hd : 0≤D
    · nlinarith only [hs,mul_le_mul_of_nonneg_right hn2 hd]
    · linarith
  · intro τ hτ h₇₂ hch
    have hsq : τ^2≤(1/72:ℝ)^2 := pow_le_pow_left₀ hτ.le h₇₂ _
    have htD := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp (hch.trans hD)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<129*(n:ℝ)^2)] at htD
    have ht : τ≤1/(128*(n:ℝ)^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [htD,hsq]
    exact ⟨ht.trans (degree_short_arc_cutoff_le n hn),
      (large_short_arc_error_cutoff n τ hnR hτ ht).trans hL⟩
theorem shortArcCutoff_of_old_cutoff (n : ℕ) (hn : 6≤n) (D L : ℝ)
    (hD : D≤1/(128*(n:ℝ)^2)) (hL : 3/4≤L) : ShortArcCutoff n D L := by
  apply shortArcCutoff_of_chord n hn D L (hD.trans _) hL
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (n:ℝ)]
theorem short_arc_family_strict_of_energy_error (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (L : ℝ) (hline : L < lineDeficit (F 0))
    (τ : ℝ) (hτ : 0<τ) (ht' : τ≤1/1000)
    (hmargin : shortArcLengthError n τ ≤ L)
    (σ : ℂ) (hpow : σ^n=((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n) := by
  let β : ℂ := (τ:ℂ)*I
  have hnorm : ‖β‖=τ := by simp [β,abs_of_pos hτ]
  have hβ : β∈ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hnorm]; linarith
  have hd := (hF β hβ).2.1
  have hcomp := short_arc_family_comparison_by_energy n hn F hF hder hcv τ hτ ht'
  have hmodel := inverse_moved_real_length_eq_circle (X^n : ℂ[X])
    (by rw [natDegree_X_pow]; omega) τ hτ
  simp only [eval_pow,eval_X] at hmodel
  rw [hmodel,inverse_moved_real_length_eq_circle (F β) (by omega) τ hτ] at hcomp
  have hσ : σ≠0 := by
    intro he
    rw [he,zero_pow (by omega : n≠0)] at hpow
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero) hpow.symm
  have h := shortArcNormalizedPolynomial_strict_of_circle (F β) (hF β hβ).1 (by omega)
    τ hτ σ hσ (by rwa [hd]) (by rw [hd]; linarith only [hcomp,hline,hmargin])
  simpa only [hd] using h
theorem short_arc_family_strict_of_error (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (L : ℝ) (hline : L < lineDeficit (F 0))
    (τ : ℝ) (hτ : 0<τ) (ht' : τ≤1/1000)
    (hmargin : 64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt n*τ^(1-(n:ℝ)⁻¹) ≤ L)
    (σ : ℂ) (hpow : σ^n=((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n) := by
  exact short_arc_family_strict_of_energy_error n hn F hF hder hcv L hline τ hτ ht'
    ((shortArcLengthError_le_large n hn τ hτ ht').trans hmargin) σ hpow
theorem short_arc_family_strict_of_line_bound (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (hline : 3/4 < lineDeficit (F 0))
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/(128*(n:ℝ)^2))
    (σ : ℂ) (hpow : σ^n=((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n) := by
  exact short_arc_family_strict_of_error n hn F hF hder hcv (3/4) hline τ hτ
    (ht.trans (degree_short_arc_cutoff_le n hn))
    (large_short_arc_error_cutoff n τ (by exact_mod_cast hn) hτ ht) σ hpow
end EHP
end
end
