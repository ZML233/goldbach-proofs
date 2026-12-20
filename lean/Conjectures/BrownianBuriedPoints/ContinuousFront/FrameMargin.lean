import Conjectures.BrownianBuriedPoints.ContinuousFront.DiskBound

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {r ε p : ℝ} {f : Ω} {B : Set ℝ}

def framed := trial (present (barrier (1/2) 2)) 1 (-1)

def clearFrame (B : Set ℝ) (ε : ℝ) :=
  {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ present (barrier (1/2) 2) (trace (-1) f t) ∧
    ∀ s ∈ Icc 0 t, ∀ r : ℝ, 0 < r → (r ∈ Icc (1/4:ℝ) 4 → r ∈ B) →
      ε * (1+r) < dist (-1+X f s) (-(r:ℂ))}

lemma framed_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Lock (P.prod P)) : 0 < (P.prod P).real framed := by
  have h : (-1:ℂ) ∈ band := by change 1/2 < ‖(-1:ℂ)‖ ∧ ‖(-1:ℂ)‖ < 2; norm_num
  obtain ⟨p,hp,hp'⟩ := perform hB _ (frame_plan L) _ h
  exact hp.trans_le hp'.self_of_nhds

lemma far_ratio {w : ℂ} (hw : 1/2 < ‖w‖ ∧ ‖w‖ < 2)
    (hε : ε ≤ 1/32) (hr : 0 < r) (h : r ∉ Icc (1/4:ℝ) 4) :
    ε * (1+r) < dist w (-(r:ℂ)) := by
  have h₁ := norm_sub_norm_le w (-(r:ℂ))
  have h₂ := norm_sub_norm_le (-(r:ℂ)) w
  rw [norm_sub_rev] at h₂
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.le] at h₁ h₂
  rw [dist_eq_norm]
  have hle := mul_le_mul_of_nonneg_right hε (show 0 ≤ 1+r by positivity)
  rw [mem_Icc,not_and_or] at h
  rcases h with h|h <;> push Not at h <;> linarith [hw.1,hw.2]

lemma frame_eventually (hf : f ∈ framed) (hb : B.Finite)
    (ha : ∀ r ∈ B, ∀ s : ℝ, 0 ≤ s → -1 + X f s ≠ -(r:ℂ)) :
    ∀ᶠ n : ℕ in atTop, f ∈ clearFrame B (1/(n+1:ℝ)) := by
  obtain ⟨_,t,ht,hstay,hpre,_⟩ := hf
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ B, ∀ s ∈ Icc 0 t,
      1/(n+1:ℝ)*(1+r) < dist (-1+X f s) (-(r:ℂ)) := by
    rw [eventually_all_finite hb]
    intro r hr
    have hc : Continuous (fun s => dist (-1+X f s) (-(r:ℂ))) :=
      (continuous_const.add (continuous_X _)).dist continuous_const
    obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc.continuousOn
    have hlim : Tendsto (fun n : ℕ => 1/(n+1:ℝ)*(1+r)) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hl.mul_const (1+r)
    filter_upwards [hlim.eventually (gt_mem_nhds (dist_pos.mpr (ha r hr s hs.1)))] with n hn v hv
    exact hn.trans_le (hm hv)
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),hsmall] with n hn h
  refine ⟨t,ht,hpre,fun s hs r hr hmem => ?_⟩
  by_cases hd : r ∈ Icc (1/4:ℝ) 4
  · exact h r (hmem hd) s hs
  exact far_ratio ⟨(hstay s hs).1,by simpa using (hstay s hs).2⟩ hn.le hr hd

lemma clearFrame_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : p < (P.prod P).real framed) (hb : B.Finite) (hne : (1:ℝ) ∉ B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/32 ∧ p ≤ (P.prod P).real (clearFrame B ε) := by
  let A := {f : Ω | ∀ r ∈ B, ∀ s : ℝ, 0 ≤ s → -1 + X f s ≠ -(r:ℂ)}
  have ha : ∀ᵐ f ∂P.prod P, f ∈ A := by
    let _ : Countable B := hb.countable.to_subtype
    have h : ∀ᵐ f ∂P.prod P, ∀ r : B, avoidsLabel 0 (fun _ => 1-(r.val:ℂ)) f :=
      ae_all_iff.mpr fun _ => avoidsLabel_ae hB measurable_const le_rfl
    filter_upwards [h,ae_X_zero hB.toIsPreBrownianReal] with f hf h0 r hr s hs he
    rcases hs.eq_or_lt with rfl|hs'
    · rw [h0,add_zero,neg_inj] at he
      exact hne ((show (1:ℝ) = r from by exact_mod_cast he).symm ▸ hr)
    apply hf ⟨r,hr⟩ s hs'
    change X f s = 1 - (r:ℂ)
    rw [← neg_add_cancel_left (1:ℂ) (X f s),add_comm 1 (X f s),← add_assoc,he]
    ring
  have hle := hp.trans_le (outer_mono (ha.mono fun f hf (h : f ∈ framed) =>
    (show f ∈ framed ∩ A from ⟨h,hf⟩)))
  have he := eventually_large (A := fun n => clearFrame B (1/(n+1:ℝ))) hle
    (fun _ hf => frame_eventually hf.1 hb hf.2)
  obtain ⟨n,hn,hn'⟩ := (he.and ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)))).exists
  exact ⟨_,by positivity,hn'.le,hn.le⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
