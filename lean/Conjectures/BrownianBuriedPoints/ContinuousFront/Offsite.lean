import Conjectures.BrownianBuriedPoints.ContinuousFront.Labels
import Conjectures.BrownianBuriedPoints.ContinuousFront.Records
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets, Excursions, Splice and Intersection (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

lemma attained (f : Ω) (b t : ℝ) :
    ∃ p ∈ reach (T f t) (bank b), p.re = front f b t := by
  have he : Complex.re '' reach (T f t) (bank b) =
      Ici b ∪ Complex.re '' (T f t ∩ reach (T f t) (bank b)) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      by_cases h : p ∈ bank b
      · exact .inl h
      exact .inr ⟨p,⟨in_trace (compact_trace f t).isClosed hp h,hp⟩,rfl⟩
    rintro (hx | ⟨p,⟨_,hp⟩,rfl⟩)
    · exact ⟨x,.inl (show b ≤ (x : ℂ).re from hx),rfl⟩
    exact ⟨p,hp,rfl⟩
  have hc : IsClosed (Complex.re '' reach (T f t) (bank b)) := by
    rw [he]
    exact isClosed_Ici.union (((compact_trace f t).inter_right
      (closed_reach _ (closed_bank b))).image Complex.continuous_re).isClosed
  exact hc.csInf_mem ⟨_,bank_point f b t⟩ (bounded f b t)

lemma trace_property (f : Ω) {q : ℝ} (hq : 0 ≤ q) : LocalAccessMain.PropertyS (T f q) := by
  let g := X f ∘ (fun x : ℝ => x*q)
  have hcont : Continuous g := (continuous_X f).comp (continuous_id.mul continuous_const)
  have h := LocalAccessMain.propertyS_of_two_intervals hcont zero_le_one zero_le_one
  simpa only [union_self,g,image_comp,image_mul_right_Icc zero_le_one hq, zero_mul,one_mul,T] using h

def offsite (f : Ω) (b : ℝ) := {t | 0 < t ∧ (X f t).re ≠ front f b t ∧
  ∀ s < t, front f b t < front f b s}

theorem countable_offsite {f : Ω} (b : ℝ)
    (hf : ∀ q : ℚ, 0 < q → finite_exposed f q)
    (hthin : ∀ q : ℚ, 0 < q → thin (KSet (T f q))) :
    (offsite f b).Countable := by
  classical
  have ha (q : ℚ) (hq : 0 < q) : ∃ D : Set ℂ, D.Countable ∧ Pierces (T f q) D :=
    piercing_thin (compact_trace f q) (trace_property f (by exact_mod_cast hq.le)) (hthin q hq)
  choose D hd hp using ha
  let E := ⋃ q : ℚ, ⋃ (hq : 0 < q), ⋃ d ∈ D q hq, assigned f q b d
  have he : E.Countable := countable_iUnion fun q => countable_iUnion fun hq =>
    (hd q hq).biUnion fun d _ => assigned_countable (by exact_mod_cast hq.le) (hf q hq) b d
  apply he.mono
  rintro t ⟨ht,hne,hrec⟩
  obtain ⟨p,hp',hpe⟩ := attained f b t
  have hnb : p ∉ bank b := fun h =>
    ((hrec 0 ht).trans_le (front_le_bank f b 0)).not_ge (hpe ▸ (show b ≤ p.re from h))
  have hnt : p ≠ X f t := fun e => hne (e ▸ hpe)
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (((closed_bank b).union (isClosed_singleton (x := X f t))).isOpen_compl.mem_nhds
      (show p ∉ bank b ∪ {X f t} from fun h => h.elim hnb hnt))
  have htip : X f t ∉ closedBall p R := fun h => hsub h (.inr rfl)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_closedBall.isOpen_compl.preimage (continuous_X f)).mem_nhds htip)
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (show max 0 (t-δ) < t from max_lt ht (by linarith))
  have hq' : 0 < q := by exact_mod_cast (max_lt_iff.mp hq).1
  have hold : T f t ∩ closedBall p R ⊆ T f q := by
    rintro _ ⟨⟨u,⟨hu,hut⟩,rfl⟩,hub⟩
    refine ⟨u,⟨hu,?_⟩,rfl⟩
    by_contra! hqu
    exact hs (show u ∈ ball t δ by rw [Real.ball_eq_Ioo]; constructor <;>
      linarith [(max_lt_iff.mp hq).2]) hub
  obtain ⟨d,hd',hh⟩ := persistent_link (compact_trace f q) (hp q hq') hR
    (disjoint_right.mpr fun _ h h' => hsub h (.inl h')) hold (hp'.resolve_left hnb)
  obtain ⟨u,hu,i,hi⟩ := locate_visit hh
  refine mem_iUnion₂.mpr ⟨q,hq',mem_iUnion₂.mpr ⟨d,hd',mem_iUnion₂.mpr
    ⟨u,hu,mem_iUnion.mpr ⟨i,hqt.le,p,?_,hi⟩⟩⟩⟩
  exact fun s _ hst hreach => (hrec s hst).not_ge ((front_le hreach).trans_eq hpe)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
