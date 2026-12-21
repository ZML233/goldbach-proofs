import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Stages
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Back
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Ratio
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Approx
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Paley
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Gap
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace SM4

lemma sampling_done : Sampling := by
  refine ⟨eventually_fine,?_,?_,?_⟩
  · intro K m l hk hf hl hm x
    exact sample_bessel hk hf hl hm x
  · intro K m hk hf x a ha
    exact sample_real_le hk hf x a ha
  · intro K m s hk hf hs
    exact test_sub_sample_moment hk hf hs (fun n hn => testCoeff_sub_sampleCoeff hk hf hn hs)

lemma zeta_done : ZetaEst := prime_exp_log
lemma dist_done : DistEst := distEst_of_zetaEst zeta_done

lemma back_target (hker : ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, KernelGoal K C)
    (htail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, TailGoal K C) (hdiv : Divergence) :
    target := by
  obtain ⟨A,ha,h1⟩ := hker
  obtain ⟨B,hb,h2⟩ := htail
  obtain ⟨C,hc,h3⟩ := ratio_goal
  let W := 1000+A+B+C
  have hw : 1000 ≤ W := by unfold W; linarith
  intro δ hδ N₀
  let t := 1 + 40*(6+4*W)/(δ*Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw' : 0 < W := by linarith
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := by linarith
  have hbnd : 4*(10*((6+4*W)/t / Real.log 2)) ≤ δ := by
    have he : 40*(6+4*W) ≤ t * (δ*Real.log 2) :=
      (div_le_iff₀ (by positivity)).mp (le_add_of_nonneg_left zero_le_one)
    field_simp
    linarith
  have hev : ∀ᶠ K in atTop, N₀ ≤ K ∧ 2 ≤ K ∧ KernelGoal K W ∧ TailGoal K W ∧
      RatioGoal K W ∧ (μ K).real {x | Real.exp (-4*t) ≤ Dratio K x} ≤ 1/t^2 := by
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2,h1,h2,h3,hdiv t ht]
      with K hn hk hker htail hratio hd
    obtain ⟨M,hi,he,hm⟩ := hker
    obtain ⟨hdm,hdi,hde⟩ := htail
    obtain ⟨hS,hf,hxi,hxe⟩ := hratio
    refine ⟨hn,hk,⟨M,hi,he.trans ?_,hm⟩,⟨hdm,hdi,hde.trans ?_⟩,⟨hS,hf,hxi,hxe.trans ?_⟩,hd⟩
      <;> unfold W <;> linarith
  obtain ⟨K,hn,hk,hker,htail,hratio,hd⟩ := hev.exists
  have hne : ∀ᵐ x ∂μ K, H K x 0 ≠ 0 := by simpa only [back_H0] using hratio.2.1
  have hf := fatou_meshSpeed (f := H K) (C := 10*((6+4*W)/t / Real.log 2))
    (Eventually.of_forall fun x => (back_H_analytic K x 0).differentiableAt) hne
    (fun n _ => meshSpeed_integrable K n)
    (fun _ hn => back_mesh hk hn hw ht hker hratio htail hd)
  simp only [back_H0] at hf
  exact ⟨K,hn,hf.1,hf.2.trans hbnd⟩

lemma finish_sm4 (hker : ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, KernelGoal K C)
    (htail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, TailGoal K C) (hdiv : Divergence) :
    ¬ SM4Check.Original :=
  refute_of_target centered_integral centered_measurable (back_target hker htail hdiv)

end SM4
end
