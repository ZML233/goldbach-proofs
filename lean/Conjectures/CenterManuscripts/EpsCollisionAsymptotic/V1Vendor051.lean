import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor049
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor050
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor048
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor039

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.DivisionBudget =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.DivisionBudget with local module paths and explicit expressions.

namespace AllScalesEPSElliott
open Real
noncomputable section

theorem moving_centering_budget {L X W : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W) (hLX : L ≤ X)
    {h l J : ℕ} (hh : (h:ℝ) ≤ L^(1/100:ℝ)) (hl : (l:ℝ) ≤ L^(1/100:ℝ))
    (hJ : J = ⌊log L/(2400*W)⌋₊) :
    let a := 1/(2400*W)
    let η := exp (-(J:ℝ))
    η + X⁻¹ + L^(-98:ℝ) + (l:ℝ)/η*2^J*(L^(-(1/20):ℝ)+(h:ℝ)*L^(-(11/20):ℝ)) ≤
      (exp 1 + 4)*L^(-a) := by
  intro a η
  have hLp := zero_lt_one.trans_le hL
  have hWp : 0 < 2400*W := by linarith
  have ha : a ≤ 1/1000 := by
    dsimp [a]
    rw [div_le_div_iff₀ hWp (by norm_num)]
    linarith
  have hfloor : (J:ℝ) ≤ a*log L := by
    rw [hJ,mul_comm a,← div_eq_mul_one_div]
    exact Nat.floor_le (div_nonneg (log_nonneg hL) hWp.le)
  have hfloor' : a*log L < (J:ℝ) + 1 := by
    rw [hJ,mul_comm a,← div_eq_mul_one_div]
    exact Nat.lt_floor_add_one _
  have hη : η ≤ exp 1*L^(-a) := by
    rw [rpow_def_of_pos hLp,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hfloor'])
  have hη' : η⁻¹ ≤ L^a := by
    rw [show η⁻¹ = exp J by simp [η,exp_neg],rpow_def_of_pos hLp]
    exact exp_le_exp.mpr (by linarith only [hfloor])
  have htwo : (2:ℝ)^J ≤ L^a := by
    apply le_trans _ hη'
    rw [show η⁻¹ = (exp 1)^J by simp [η,exp_neg]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _
  have hsmall : (h:ℝ)*L^(-(11/20):ℝ) ≤ L^(-(1/20):ℝ) := by
    calc
      _ ≤ L^(1/100:ℝ)*L^(-(11/20):ℝ) := by gcongr
      _ ≤ _ := by rw [← rpow_add hLp]; exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hcost : (l:ℝ)/η*2^J*L^(-(1/20):ℝ) ≤ L^(-a) := by
    calc
      _ ≤ L^(1/100:ℝ) * L^a * L^a * L^(-(1/20):ℝ) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ _ := by
        rw [← rpow_add hLp,← rpow_add hLp,← rpow_add hLp]
        exact rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have h98 : L^(-98:ℝ) ≤ L^(-a) := rpow_le_rpow_of_exponent_le hL (by linarith only [ha])
  have hX : X⁻¹ ≤ L^(-a) := (inv_anti₀ hLp hLX).trans (by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hL (by linarith only [ha]))
  have hw : 0 ≤ (l:ℝ)/η*2^J := by dsimp [η]; positivity
  have h2 := mul_le_mul_of_nonneg_left hsmall hw
  rw [mul_add]
  linarith only [hη,hX,h98,hcost,h2]

theorem case2_divide_mass {W L S V mass C₁ C₂ : ℝ} (hW : 10 ≤ W) (hL : 1 ≤ L)
    (hSV : 0 < S*V) (z b : ℂ)
    (hm : L^(-11*(1/(200000*W))) * (S*V)/2 ≤ mass)
    (he : ‖z-(mass:ℂ)*b‖ ≤ C₁*(S*V)*L^(-(1/(2400*W))))
    (hs : ‖z‖ ≤ C₂*(S*V)*L^(-(1/(2400*W))))
    (hC : 0 ≤ C₁ + C₂) :
    ‖b‖ ≤ (2*(C₁+C₂))*L^(-(1/(200000*W))) := by
  let lam := 1/(200000*W)
  let a := 1/(2400*W)
  have hLp := zero_lt_one.trans_le hL
  have hWp : 0 < W := by linarith
  have hmass : 0 < mass := lt_of_lt_of_le (div_pos (mul_pos (rpow_pos_of_pos hLp _) hSV)
    (by norm_num)) hm
  have h := norm_le_norm_add_norm_sub' ((mass:ℂ)*b) z
  rw [norm_sub_rev] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmass] at h
  have hh := (mul_le_mul_of_nonneg_right hm (norm_nonneg b)).trans (h.trans (add_le_add hs he))
  change L^(-11*lam)*(S*V)/2 * ‖b‖ ≤ C₂*(S*V)*L^(-a) + C₁*(S*V)*L^(-a) at hh
  have hv : ‖b‖ ≤ (2*(C₁+C₂))*L^(-a+11*lam) := by
    apply le_of_mul_le_mul_left (a := L^(-11*lam)*(S*V)/2) _ (by positivity)
    refine hh.trans_eq ?_
    rw [rpow_add hLp, show -11*lam = -(11*lam) by ring, rpow_neg hLp.le (11*lam)]
    field_simp [(rpow_pos_of_pos hLp (11*lam)).ne']
    ring
  exact hv.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by
    dsimp [a,lam]
    field_simp
    linarith)) (by positivity))

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.SmallDefectRate =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.SmallDefectRate with local module paths and explicit expressions.

namespace AllScalesEPSElliott

open Finset Filter Real Stage2Graph
noncomputable section

theorem small_defect_elliott_estimate (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ lam > (0:ℝ), ∃ K > (0:ℝ), lam ≤ 1/100 ∧
      ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1/40) f X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) < L^lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam*log L →
      (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ K*L^(-lam) := by
  obtain ⟨A,hA,W,hW,Cspec,hSpec,hSpectral⟩ := Data.directed_graph_correlation h007
  obtain ⟨C,hC,hcent⟩ := Data.moving_centering_transfer hM hMRT
  let lam := 1/(200000*W)
  let E := C*(exp 1+4)
  have hE : 0 < E := by dsimp [E]; positivity
  have hw : 0 < W := by linarith only [hW]
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam' : lam ≤ 1/100 := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hW]
  refine ⟨A,hA,lam,hlam,2*(E+Cspec),by positivity,hlam',?_⟩
  filter_upwards [hSpectral,hcent,exists_selected_graph_mass hθ hW] with L hsp hce hsup
  intro X f g h l b hscale hX hf hg hh hh' hl hl' hsmall
  have hA1 : 1 ≤ A := by linarith only [hA]
  obtain ⟨hL,hLX,hcap⟩ := elliott_scale_range hX hA1 (by norm_num : (0:ℝ)≤1/40)
    (fun p hp => hf.2.1 p hp.pos)
  rw [← hscale] at hL hLX hcap
  have hl'' := hl'.le.trans (rpow_le_rpow_of_exponent_le hL hlam')
  obtain ⟨s,_,hJ,ha,_,hm⟩ := hsup A X h l b f g hA1 hcap hh hh' hl hl'' hf hg hsmall.le
  let G := selectedGraph X L W h l b s
  have hG : G.Admissible A := ha
  have hGJ : G.J = ⌊log L/(2400*W)⌋₊ := hJ
  have hs := hsp G rfl rfl hG hGJ (Data.graphPhase f g) f g (fun d q => by
    simpa only [Data.graphPhase,Data.extractionPhase,norm_star] using norm_sgn0_le_one (f (d*q)*g (d*q)))
    hf.2.1 hg.2.1
  have hdist : L ≤ exp (elliottMStar f X/40) := hscale ▸ (by
    change min _ (exp ((1/40)*elliottMStar f X)) ≤ exp (elliottMStar f X/40)
    rw [show elliottMStar f X/40=(1/40)*elliottMStar f X by ring]
    exact
      (min_le_right ((log X)^(1/A)) (exp ((1/40)*elliottMStar f X))))
  have he := hce G rfl hG hA (by change 1 ≤ W; linarith only [hW]) f g hf hg hdist
  have hbudget := moving_centering_budget hL hW hLX hh' hl'' hGJ
  obtain ⟨hS,_,hV,_,_⟩ := G.spectral_supply_bounds hG (by change 1 ≤ W; linarith only [hW])
  have hpSV := mul_pos (zero_lt_one.trans_le hS) (zero_lt_one.trans_le hV)
  have he' : ‖(∑ j ∈ G.bins,G.binCorrelation j (Data.graphPhase f g) f g false) -
      (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤ E*(G.S*G.V)*L^(-(1/(2400*W))) :=
    he.trans ((mul_le_mul_of_nonneg_left hbudget (show 0 ≤ C*G.S*G.V by
      have hS' := zero_le_one.trans hS; have hV' := zero_le_one.trans hV; positivity)).trans_eq (by
        dsimp only [E]; ring))
  have hs' : ‖∑ j ∈ G.bins,G.binCorrelation j (Data.graphPhase f g) f g false‖ ≤
        Cspec*(G.S*G.V)*L^(-(1/(2400*W))) := hs.trans_eq (by ring)
  have hdiv := case2_divide_mass hW hL hpSV _ _ hm he' hs'
    (add_nonneg hE.le hSpec.le)
  change ‖elliottProgressionSum f g X h l b/(X:ℂ)‖ ≤ _ at hdiv
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hX] : 0 ≤ X)] at hdiv
  rw [one_div,inv_mul_eq_div]
  exact hdiv

end
end AllScalesEPSElliott
