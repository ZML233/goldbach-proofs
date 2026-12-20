import Conjectures.BrownianBuriedPoints.ContinuousFront.Records
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-
SPDX-License-Identifier: Apache-2.0
Uses Mathlib's Stieltjes measure and Goldbach community FrozenTargets (Apache-2.0).
-/

open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux

lemma interval_bound {μ : Measure ℝ} {S : Set ℝ} {r : ENNReal}
    (h : ∀ x ∈ S, ∀ y ∈ S, μ (Icc x y) ≤ r) : μ S ≤ r := by
  obtain ⟨L,hl,lc,hL⟩ := exists_countable_subset_mem_closure_inter_Iic S
  obtain ⟨U,hu,uc,hU⟩ := exists_countable_subset_mem_closure_inter_Ici S
  have := lc.to_subtype
  have := uc.to_subtype
  let I (i : L × U) := Icc i.1.val i.2.val
  have hd : Directed (· ⊆ ·) I := by
    intro i j
    refine ⟨(min i.1 j.1, max i.2 j.2), Icc_subset_Icc ?_ ?_, Icc_subset_Icc ?_ ?_⟩
    · exact min_le_left i.1 j.1
    · exact le_max_left i.2 j.2
    · exact min_le_right i.1 j.1
    exact le_max_right i.2 j.2
  have he : S ⊆ ⋃ i, I i := by
    intro x hx
    obtain ⟨a,⟨ha,hax⟩,_⟩ := Metric.mem_closure_iff.mp (hL x hx) 1 zero_lt_one
    obtain ⟨b,⟨hb,hxb⟩,_⟩ := Metric.mem_closure_iff.mp (hU x hx) 1 zero_lt_one
    exact mem_iUnion.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩),hax,hxb⟩
  refine (measure_mono he).trans ?_
  rw [hd.measure_iUnion]
  exact iSup_le fun i => h _ (hl i.1.property) _ (hu i.2.property)

/-- The diffuse mass is dominated by Lebesgue outer measure of the corresponding
levels. The set of times need not be measurable. -/
lemma diffuse_le_volume (g : StieltjesFunction ℝ) (b : ℝ) {S : Set ℝ}
    (h : ∀ x ∈ S, g.measure {x} = 0) :
    g.measure S ≤ volume ((fun x => b - g x) '' S) := by
  let m (x : ℝ) := b - g x
  let outer₀ := OuterMeasure.map m (OuterMeasure.restrict S g.measure.toOuterMeasure)
  have hle : outer₀ ≤ StieltjesFunction.id.outer := by
    apply OuterMeasure.le_ofFunction.mpr
    intro E
    rw [StieltjesFunction.length_eq]
    refine le_iInf fun a => le_iInf fun c => le_iInf fun he => ?_
    have hbound (x : ℝ) (hx : x ∈ m ⁻¹' E ∩ S) : b - g x ∈ Ioc a c := by
      refine he ⟨hx.1,?_⟩
      intro hx'
      exact (sub_one_lt (m x)).not_ge (hx' (m x - 1))
    simp only [outer₀, OuterMeasure.map_apply, OuterMeasure.restrict_apply, Measure.toOuterMeasure_apply, StieltjesFunction.id_apply, id_eq]
    refine interval_bound fun x hx y hy => ?_
    have hx0 := h x hx.2
    rw [g.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hx0
    rw [g.measure_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith [(hbound x hx).2, (hbound y hy).1]
  rw [Real.volume_val]
  have hspec := hle (m '' S)
  simp only [outer₀, OuterMeasure.map_apply, OuterMeasure.restrict_apply, Measure.toOuterMeasure_apply] at hspec
  exact (measure_mono (show S ⊆ m ⁻¹' (m '' S) ∩ S from fun _ hx =>
    ⟨mem_image_of_mem _ hx,hx⟩) (μ := g.measure)).trans hspec

end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
