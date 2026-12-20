import Conjectures.BrownianBuriedPoints.ContinuousFront.FrontBorel
import Conjectures.BrownianBuriedPoints.ContinuousFront.Reduction

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets and Excursions modules (Apache-2.0).
-/
open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase
noncomputable section

/-- Strict first passage at a continuous time with the path tip on the line. -/
def passage (f : Ω) (b x t : ℝ) := 0 < t ∧ (X f t).re = x ∧
    (∀ s < t, x < front f b s) ∧ Tendsto (front f b) (𝓝 t) (𝓝 x)

variable {f : Ω} {b x t : ℝ}

lemma passage.value (h : passage f b x t) : front f b t = x :=
  tendsto_nhds_unique (tendsto_pure_nhds _ _) (h.2.2.2.mono_left (pure_le_nhds _))

lemma passage_iff : passage f b x t ↔ 0 < t ∧ (X f t).re = x ∧
    (∀ q : ℚ, (q : ℝ) < t → x < front f b q) ∧
    ∀ n : ℕ, ∃ a c : ℚ, (a : ℝ) < t ∧ t < (c : ℝ) ∧
      front f b a < x + 1 / (n+1 : ℝ) ∧ x - 1 / (n+1 : ℝ) < front f b c := by
  constructor
  · rintro ⟨ht,hx,hs,hl⟩
    refine ⟨ht,hx,fun q => hs q,?_⟩
    intro n
    let r := 1 / (n+1 : ℝ)
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨l,u,⟨hlt,htu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hl (Ioo_mem_nhds (sub_lt_self x hr) (lt_add_of_pos_right x hr)))
    obtain ⟨a,hla,hat⟩ := exists_rat_btwn hlt
    obtain ⟨c,htc,hcu⟩ := exists_rat_btwn htu
    exact ⟨a,c,hat,htc,(hlu ⟨hla,hat.trans htu⟩).2,(hlu ⟨hlt.trans htc,hcu⟩).1⟩
  rintro ⟨ht,hx,hs,hc⟩
  refine ⟨ht,hx,?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro s hst
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hst
    exact (hs q hq').trans_le (decreasing f b hq.le)
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨a,c,hat,htc,ha,hc'⟩ := hc n
  filter_upwards [Ioo_mem_nhds hat htc] with u hu
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [decreasing f b hu.1.le,decreasing f b hu.2.le]

def candidate (b : ℝ) (N : ℕ) (z : Ω × ℝ) : ℝ :=
  ⨅ q : ℚ, if front z.1 b q ≤ z.2 then (q : ℝ) else (N : ℝ)

lemma candidate_meas (b : ℝ) (N : ℕ) : Measurable (candidate b N) := by
  unfold candidate
  exact Measurable.iInf fun q => Measurable.ite (measurableSet_le
    ((measurable_front q b).comp measurable_fst) measurable_snd) measurable_const measurable_const

lemma candidate_eq (h : passage f b x t) {N : ℕ} (ht : t < N) :
    candidate b N (f,x) = t := by
  let v (q : ℚ) := if front f b q ≤ x then (q : ℝ) else (N : ℝ)
  have hl (q : ℚ) : t ≤ v q := by
    unfold v
    split
    · next hq => exact not_lt.mp fun h' => hq.not_gt (h.2.2.1 q h')
    exact ht.le
  have hb : BddBelow (range v) := ⟨t,by rintro _ ⟨q,rfl⟩; exact hl q⟩
  change (⨅ q, v q) = t
  refine le_antisymm ?_ (le_ciInf hl)
  by_contra! hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
  have hh : front f b q ≤ x := (decreasing f b hq.le).trans_eq h.value
  exact hq'.not_ge (by simpa [v,hh] using ciInf_le hb q)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
