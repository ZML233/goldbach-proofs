import Conjectures.BrownianBuriedPoints.FiniteContact.Outer
import Conjectures.BrownianBuriedPoints.FiniteContact.Renewal

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

def trace (z : ℂ) (f : Ω) (t : ℝ) := (fun s => z + X f s) '' Icc (0:ℝ) t

abbrev Marks := ℕ → Set ℂ → Prop
def ticket (M : Marks) (D : Finset ℕ) (z : ℂ) : Set Ω :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ (∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < 1) ∧
    ∀ i ∈ D, M i (trace z f t)}

def payoff (μ : Measure Ω) (M : Marks) (D : Finset ℕ) (r : ℝ) :=
  sInf ((fun z => μ.real (ticket M D z)) '' Metric.sphere (0:ℂ) r)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Marks} {D : Finset ℕ}
  {z : ℂ} {r : ℝ} {t : ℝ≥0} {f g : Ω}

lemma pay_le (μ : Measure Ω) (M : Marks) (D : Finset ℕ) (hz : ‖z‖ = r) :
    payoff μ M D r ≤ μ.real (ticket M D z) := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨_,_,rfl⟩; exact measureReal_nonneg⟩
  · exact ⟨z,by simpa only [Metric.mem_sphere,dist_zero_right] using hz,rfl⟩

omit [IsProbabilityMeasure μ] in
lemma le_pay {c : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : ℂ, ‖w‖ = r → c ≤ μ.real (ticket M D w)) :
    c ≤ payoff μ M D r := by
  apply le_csInf
  · refine ⟨_,(r:ℂ),?_,rfl⟩
    simp [Complex.norm_real,abs_of_nonneg hr]
  · rintro _ ⟨w,hw,rfl⟩
    exact h _ (by simpa only [Metric.mem_sphere,dist_zero_right] using hw)

lemma pay_erase (hr : 0 ≤ r) (i : ℕ) :
    payoff μ M D r ≤ payoff μ M (D.erase i) r := by
  refine le_pay hr fun w hw => (pay_le μ M D hw).trans (measureReal_mono ?_)
  rintro g ⟨a,ha,hs,h⟩
  exact ⟨a,ha,hs,fun j hj => h j (Finset.erase_subset _ _ hj)⟩

lemma pay_top (hr : 0 ≤ r) : Walk.delta D ≤ payoff μ M D r := by
  refine le_pay hr fun w _ => ?_
  by_cases he : D = ∅
  · have h : ticket M D w = univ := by
      subst D
      exact eq_univ_of_forall fun _ => ⟨0,le_rfl,by simp,by simp⟩
    rw [h,probReal_univ]
    simp [Walk.delta,he]
  · rw [Walk.delta,ite_eq_right he]
    exact measureReal_nonneg

lemma prefix_trace {u : ℝ} (hu : (t:ℝ) ≤ u) :
    trace z f t ⊆ trace z (paste t f g) u := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,⟨hs.1,hs.2.trans hu⟩,by dsimp only; rw [X_paste_before hs.2]⟩

lemma suffix_trace {u : ℝ} (hg : X g 0 = 0) :
    trace (z + X f t) g u ⊆ trace z (paste t f g) (t+u) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨t+s,⟨add_nonneg t.2 hs.1,add_le_add_right hs.2 _⟩,by dsimp only; rw [X_paste_after hs.1 f g hg,add_assoc]⟩

lemma paste_ticket (hm : ∀ i, Monotone (M i))
    (hs : ∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < 1)
    {D' : Finset ℕ} (hh : ∀ i ∈ D, i ∉ D' → M i (trace z f t))
    (hg : X g 0 = 0) (h : g ∈ ticket M D' (z + X f t)) :
    paste t f g ∈ ticket M D z := by
  obtain ⟨u,hu,hs',hD'⟩ := h
  refine ⟨t+u,add_nonneg t.2 hu,?_,?_⟩
  · intro s hst
    rcases lt_or_ge s t with hlt | hge
    · rw [X_paste_before hlt.le]
      exact hs s ⟨hst.1,hlt⟩
    · have heq : (t:ℝ) + (s-t) = s := by ring
      have h1 := X_paste_after (t := t) (sub_nonneg.mpr hge) f g hg
      rw [heq] at h1
      rw [h1,← add_assoc]
      exact hs' _ ⟨sub_nonneg.mpr hge, by linarith [hst.2]⟩
  · intro i hi
    by_cases hi' : i ∈ D'
    · exact hm i (suffix_trace hg) (hD' i hi')
    · exact hm i (prefix_trace (le_add_of_nonneg_right hu)) (hh i hi hi')

set_option maxHeartbeats 500000 in
lemma ticket_section {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (hs : ∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < 1)
    {D' : Finset ℕ} (hh : ∀ i ∈ D, i ∉ D' → M i (trace z f t))
    (hz : ‖z + X f t‖ = r) :
    payoff (P.prod P) M D' r ≤ (P.prod P).real {g | paste t f g ∈ ticket M D z} :=
  (pay_le (P.prod P) M D' hz).trans
    (outer_mono (s := ticket M D' (z + X f t)) (t := {g | paste t f g ∈ ticket M D z})
      ((ae_X_zero hB).mono fun _ hg h => paste_ticket (f := f) (t := t) (z := z) (D := D) (D' := D') hm hs hh hg h))

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
