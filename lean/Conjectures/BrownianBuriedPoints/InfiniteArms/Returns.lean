import Conjectures.BrownianBuriedPoints.InfiniteArms.Prefix

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Real

lemma section_minorant {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω × Ω → Ω}
    (h : MeasurePreserving G (μ.prod μ) μ) {E : Set Ω} (hE : NullMeasurableSet E μ) :
    ∃ v : Ω → ℝ, Measurable v ∧ Integrable v μ ∧
    (∀ f, v f ≤ μ.real {g | G (f,g) ∈ E}) ∧ (∫ f, v f ∂μ) = μ.real E := by
  obtain ⟨R,hm,hi,hR,he⟩ := outer_sections h Eᶜ
  refine ⟨fun f => 1-R f,measurable_const.sub hm,(integrable_const _).sub hi,?_,?_⟩
  · intro f
    let A := {g | G (f,g) ∈ E}
    have h1 : 1 ≤ μ.real A + μ.real Aᶜ := by
      simpa only [union_compl_self,probReal_univ] using (measureReal_union_le (μ := μ) A Aᶜ)
    exact sub_le_iff_le_add.mpr (h1.trans (add_le_add_right (hR f) _))
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he,
    probReal_compl_eq_one_sub₀ hE,sub_sub_cancel]

variable {P : Measure F} [IsProbabilityMeasure P] {r k j : ℝ} {n : ℕ}

def continueAt (s r : ℝ) (n : ℕ) (f : Ω) :=
  {g : Ω | paste (first (rim s) 0 f) f g ∈ arms r n}

lemma outer_cost (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) (hr : r ≤ s) (n : ℕ) :
    ∀ᵐ f ∂(P.prod P), (P.prod P).real (continueAt s r n f) ≤ (P.prod P).real (arms s n) := by
  have h0 : ‖(0:ℂ)‖ < s := by simpa
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB h0] with f hf hh
  let w := (0:ℂ) + X f (first (rim s) 0 f)
  have hw : ‖w‖ = s := (first_mem (rim_closed s) hh).2
  refine le_trans (outer_mono ?_) (suffix_le hB hs hs' hw)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB (show ‖w‖ < 1 by linarith)]
    with g hg hh'
  intro h
  exact outer_part hf h0 hh hs' hg hh' hr (by rwa [goal_unit])

/-- A path failing the inner test can succeed only by returning below the
test radius. No regularity of the inner event is required. -/
lemma return_cost (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hk : 0 < k) (hs : exp (-k) < 1/2) (hkj : k < j) (hn : 2 ≤ n) (r : ℝ) :
    ∀ᵐ f ∂(P.prod P), k/j < (P.prod P).real (continueAt (exp (-k)) r n f) →
        f ∈ prefixEvent r (exp (-k)) j := by
  let s := exp (-k)
  let b := exp (-j)
  have hb : b < s := exp_lt_exp.mpr (neg_lt_neg hkj)
  have h0 : ‖(0:ℂ)‖ < s := by rw [norm_zero]; exact exp_pos _
  have hs' : s < 1 := hs.trans (by norm_num)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB h0] with f hf hh
  let t := first (rim s) 0 f
  let w := (0:ℂ) + X f t
  have hw : ‖w‖ = s := (first_mem (rim_closed s) hh).2
  have hw' := hw.trans_lt hs'
  have he : (P.prod P).real (AnnulusHitOuter b 1 w)ᶜ = k/j := by
    rw [escape_prob hB (exp_pos _) (hb.trans_eq hw.symm) hw',hw,log_one]
    unfold s
    rw [log_exp,log_exp,zero_sub,neg_neg]
    have hj := hk.trans hkj
    field_simp
    ring
  intro h hsmall
  change cross r b 2 (run 0 s f)
  by_contra hno
  apply h.not_ge
  rw [← he]
  refine outer_mono ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hw'] with g hg hg'
  intro hg1 hg2
  apply hno
  change paste t f g ∈ arms r n at hg1
  rw [← goal_unit] at hg1
  change cross r (1/2) n (run 0 1 (paste t f g)) at hg1
  rw [split_run (fun u hu => (before_rim hf h0 u hu).trans hs') hg hg'] at hg1
  refine (hg1.less hn).clip le_rfl hsmall (hb.trans hs).le ?_
  exact fun x hx _ hle => hx.resolve_right fun h' => (trace_away hg2 x h').not_ge hle

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
