import Conjectures.BrownianBuriedPoints.Avoidance.AnnulusExit
import Conjectures.BrownianBuriedPoints.FrozenTargets.BorelMeas
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

def graft (t : ℝ≥0) (f g : F) : F :=
  ⟨fun u => f (min u t) + (g (u - t) - g 0), by fun_prop⟩
def paste (t : ℝ≥0) (f g : Ω) : Ω := (graft t f.1 g.1, graft t f.2 g.2)

lemma graft_cont : Continuous (fun a : ℝ≥0 × F × F => graft a.1 a.2.1 a.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun b : (ℝ≥0 × F × F) × ℝ≥0 =>
    b.1.2.1 (min b.2 b.1.1) + (b.1.2.2 (b.2 - b.1.1) - b.1.2.2 0))
  fun_prop

lemma paste_cont : Continuous (fun a : ℝ≥0 × Ω × Ω => paste a.1 a.2.1 a.2.2) :=
  (graft_cont.comp (show Continuous (fun a : ℝ≥0 × Ω × Ω =>
    (a.1,a.2.1.1,a.2.2.1)) by fun_prop)).prodMk
    (graft_cont.comp (show Continuous (fun a : ℝ≥0 × Ω × Ω =>
      (a.1,a.2.1.2,a.2.2.2)) by fun_prop))

lemma paste_meas {t : Ω → ℝ≥0} (ht : Measurable t) :
    Measurable (fun a : Ω × Ω => paste (t a.1) a.1 a.2) :=
  paste_cont.measurable.comp ((ht.comp measurable_fst).prodMk measurable_id)

lemma X_paste_before {u : ℝ} {t : ℝ≥0} (hu : u ≤ t) (f g : Ω) :
    X (paste t f g) u = X f u := by
  have h := Real.toNNReal_le_iff_le_coe.mpr hu
  simp [X,paste,graft,min_eq_left h,tsub_eq_zero_of_le h]

lemma X_paste_after {u : ℝ} {t : ℝ≥0} (hu : 0 ≤ u) (f g : Ω) (hg : X g 0 = 0) :
    X (paste t f g) (t+u) = X f t + X g u := by
  have he : ((t:ℝ)+u).toNNReal = t + u.toNNReal := by
    ext; simp [Real.coe_toNNReal _ hu]; exact add_nonneg t.2 hu
  have h : X (paste t f g) (t+u) = X f t + X g u - X g 0 := by
    simp [X,paste,graft,he]
    ring
  rwa [hg,sub_zero] at h

private lemma graft_stop (t : ℝ≥0) (f g : F) : graft t (stopMap t f) g = graft t f g := by
  ext u
  simp [stopMap,graft]

private lemma graft_id (t : ℝ≥0) (f : F) : graft t (stopMap t f) (shiftMap t f) = f := by
  rw [graft_stop]
  ext u
  rcases le_total u t with h | h
  · simp [graft,shiftMap,min_eq_left h,tsub_eq_zero_of_le h]
  · simp [graft,shiftMap,min_eq_right h,add_tsub_cancel_of_le h]

lemma deterministic_paste (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (t : ℝ≥0) {A E : Set Ω} (ha : MeasurableSet A) (he : MeasurableSet E)
    (hstop : stopMap2 t ⁻¹' A = A) :
    let μ := P.prod P
    μ (A ∩ E) = (μ.prod μ) {a | a.1 ∈ A ∧ paste t a.1 a.2 ∈ E} := by
  let μ := P.prod P
  let H := {a : Ω × Ω | a.1 ∈ A ∧ paste t a.1 a.2 ∈ E}
  have hm : MeasurableSet H :=
    (ha.preimage measurable_fst).inter (he.preimage (paste_meas (t := fun _ => t) measurable_const))
  let Φ (f : Ω) := (stopMap2 t f, shiftMap2 t f)
  let Ψ := Prod.map (stopMap2 t) (id : Ω → Ω)
  have hφ : Measurable Φ := (measurable_stopMap2 t).prodMk (measurable_shiftMap2 t)
  have hψ : Measurable Ψ := (measurable_stopMap2 t).prodMap measurable_id
  have h1 (f : Ω) : stopMap2 t f ∈ A ↔ f ∈ A := by rw [← mem_preimage,hstop]
  have hi : Φ ⁻¹' H = A ∩ E := by
    ext f
    have h' : paste t (stopMap2 t f) (shiftMap2 t f) = f := Prod.ext (graft_id _ _) (graft_id _ _)
    change (_ ∈ A ∧ _ ∈ E) ↔ _
    simp only [Φ,h1,h',mem_inter_iff]
  have hj : Ψ ⁻¹' H = H := by
    ext a
    have h' : paste t (stopMap2 t a.1) a.2 = paste t a.1 a.2 :=
      Prod.ext (graft_stop _ _ _) (graft_stop _ _ _)
    change (stopMap2 t a.1 ∈ A ∧ paste t (stopMap2 t a.1) a.2 ∈ E) ↔ _
    rw [h1,h']
    rfl
  have hm' : μ.map Φ = (μ.prod μ).map Ψ := by
    rw [show μ.map Φ = _ from map_stopMap2_shiftMap2 hB t,
      ← Measure.map_prod_map μ μ (measurable_stopMap2 t) measurable_id, Measure.map_id]
  change μ (A ∩ E) = (μ.prod μ) H
  calc
    _ = μ.map Φ H := by rw [Measure.map_apply hφ hm,hi]
    _ = _ := by rw [hm',Measure.map_apply hψ hm,hj]

theorem paste_preserving (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t : ℝ≥0) :
    MeasurePreserving (fun a : Ω × Ω => paste t a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  have hm := paste_meas (t := fun _ => t) measurable_const
  refine ⟨hm, ?_⟩
  ext E he
  rw [Measure.map_apply hm he]
  change ((P.prod P).prod (P.prod P)) {a | paste t a.1 a.2 ∈ E} = (P.prod P) E
  simpa only [univ_inter, mem_univ,true_and] using
    (deterministic_paste hB t MeasurableSet.univ he (preimage_univ)).symm

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
