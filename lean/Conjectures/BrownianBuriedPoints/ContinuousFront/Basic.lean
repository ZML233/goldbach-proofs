import Conjectures.BrownianBuriedPoints.FrozenTargets.PeanoMenger
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.LeftRight

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules FrozenTargets.PeanoMenger and
Excursions.BrownianBase (Apache-2.0).
-/

open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def bank (b : ℝ) : Set ℂ := {z | b ≤ z.re}

def reach (S A : Set ℂ) : Set ℂ :=
  A ∪ {p : ℂ | ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S A (Metric.closedBall p r) n}

def front (f : Ω) (b t : ℝ) := sInf (Complex.re '' reach (T f t) (bank b))

variable {A B B' S S' : Set ℂ} {b r t u : ℝ} {p : ℂ} {f : Ω}

lemma arcs_mono {n : ℕ} (hs : S ⊆ S') (hb : B ⊆ B') (h : arc S A B n) :
    arc S' A B' n := by
  obtain ⟨g,hg,hd⟩ := h
  exact ⟨g,fun i => ⟨(hg i).1,(hg i).2.1,fun _ ht => hs ((hg i).2.2.1 ht),
    (hg i).2.2.2.1,hb (hg i).2.2.2.2⟩,hd⟩

lemma increasing (hs : S ⊆ S') : reach S A ⊆ reach S' A :=
  fun _ h => Or.imp_right (fun h' r hr n => arcs_mono hs Subset.rfl (h' r hr n)) h

lemma closed_bank (b : ℝ) : IsClosed (bank b) :=
  isClosed_le continuous_const Complex.continuous_re

lemma closed_reach (S : Set ℂ) (ha : IsClosed A) : IsClosed (reach S A) := by
  apply ha.union
  apply isClosed_of_closure_subset
  intro p hp r hr n
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hp (r/2) (half_pos hr)
  apply arcs_mono Subset.rfl _ (hq (r/2) (half_pos hr) n)
  apply Metric.closedBall_subset_closedBall'
  rw [dist_comm]
  linarith

lemma in_trace (hs : IsClosed S) (h : p ∈ reach S A) (ha : p ∉ A) : p ∈ S := by
  apply hs.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,hg,_⟩ := h.resolve_left ha (ε/2) (half_pos hε) 1
  refine ⟨g 0 1, (hg 0).2.2.1 one_mem_I_unit, ?_⟩
  rw [dist_comm]
  exact (Metric.mem_closedBall.mp (hg 0).2.2.2.2).trans_lt (half_lt_self hε)

lemma compact_trace (f : Ω) (t : ℝ) : IsCompact (T f t) :=
  isCompact_Icc.image (continuous_X f)

lemma bank_point (f : Ω) (b t : ℝ) : b ∈ Complex.re '' reach (T f t) (bank b) :=
  ⟨b, Or.inl (show b ≤ (b : ℂ).re by simp), by simp⟩

lemma bounded (f : Ω) (b t : ℝ) : BddBelow (Complex.re '' reach (T f t) (bank b)) := by
  obtain ⟨a,ha⟩ := (compact_trace f t).bddBelow_image Complex.continuous_re.continuousOn
  refine ⟨min a b, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  by_cases h : p ∈ bank b
  · exact (min_le_right a b).trans h
  exact (min_le_left a b).trans (ha (mem_image_of_mem _
    (in_trace (compact_trace f t).isClosed hp h)))

lemma front_le (hp : p ∈ reach (T f t) (bank b)) : front f b t ≤ p.re :=
  csInf_le (bounded f b t) (mem_image_of_mem _ hp)

lemma front_le_bank (f : Ω) (b t : ℝ) : front f b t ≤ b :=
  csInf_le (bounded f b t) (bank_point f b t)

lemma decreasing (f : Ω) (b : ℝ) : Antitone (front f b) := by
  intro t u htu
  apply le_csInf ⟨_,bank_point f b t⟩
  rintro _ ⟨p,hp,rfl⟩
  exact front_le (increasing (image_mono (Icc_subset_Icc_right htu)) hp)

lemma initial (f : Ω) (b : ℝ) (ht : t ≤ 0) : front f b t = b := by
  refine le_antisymm (front_le_bank f b t) (le_csInf ⟨_,bank_point f b t⟩ ?_)
  rintro _ ⟨p,hp,rfl⟩
  rcases hp with h | h
  · exact h
  obtain ⟨g,hg,_⟩ := h 1 zero_lt_one 1
  have hs : (T f t).Subsingleton := by
    apply Set.Subsingleton.image
    exact (subsingleton_singleton.anti (show Icc 0 t ⊆ ({0} : Set ℝ) from
      fun _ hx => le_antisymm (hx.2.trans ht) hx.1))
  exact (zero_ne_one ((hg 0).2.1 zero_mem_I_unit one_mem_I_unit
    (hs ((hg 0).2.2.1 zero_mem_I_unit) ((hg 0).2.2.1 one_mem_I_unit)))).elim

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
