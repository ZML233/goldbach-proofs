import Conjectures.BrownianBuriedPoints.ContinuousFront.EnterHole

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
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} {h : ℝ}

def joinSpot (h : ℝ) := ((1-20*h:ℝ):ℂ)
def farSpot (h : ℝ) := ((1+20*h:ℝ):ℂ)
def shortRun (L : Links μ (h/10)) (a : ℝ≥0) :=
  {f | f ∈ entered h a ∧ present (L.line (joinSpot h) (farSpot h)) (T f a)}
def turned (L : Links μ (h/10)) (a : ℝ≥0) :=
  {f | isolated h f a ∧ present (L.line (joinSpot h) (farSpot h)) (T f a) ∧
    X f a ∈ closedBall (joinSpot h) h}

lemma join_dist (hh : 0 < h) : dist (joinSpot h) 1 = 20*h := by
  rw [joinSpot,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  ring

lemma far_dist (hh : 0 < h) : dist (farSpot h) 1 = 20*h := by
  rw [farSpot,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  ring

lemma short_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Links (P.prod P) (h/10)) (hh : 0 < h) (hh' : h ≤ 1/64000) :
    staged (P.prod P) (shortRun L) := by
  have hplay := L.play (c := 1) (ρ := 30*h) (ε := 10*h) (x := joinSpot h) (y := farSpot h)
    hB (by linarith) (by positivity) (by rw [join_dist hh]; linarith)
    (by rw [far_dist hh]; linarith)
  rw [show 30*h + 10*h = 40*h by ring] at hplay
  refine staged.run hB (entered_pos hB hh hh') hplay (fun _ _ hf => hf.2) ?_
  intro a b f g hf hg ha
  refine ⟨⟨isolated.extend hh hf.1 hg ha.1,?_⟩,
    present_mono _ (trace_extension hg a b) ha.2.2⟩
  rw [NNReal.coe_add,paste_end hg]
  exact ha.2.1

lemma turn_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Links (P.prod P) (h/10)) (hh : 0 < h) (hh' : h ≤ 1/64000) :
    staged (P.prod P) (turned L) := by
  have hj : joinSpot h ∈ closedBall 1 (30*h) := mem_closedBall.mpr (by rw [join_dist hh]; linarith)
  refine staged.move hB (short_pos hB L hh hh') (joinSpot h) hh
    (fun _ _ hf => dist_bounded hf.1.2 hj (by linarith)) ?_
  intro a b f g hf hg ht
  have hseg (s : ℝ) (hs : s ∈ Icc (0:ℝ) b) : X f a + X g s ∈ closedBall 1 (40*h) :=
    closedBall_subset_closedBall (by linarith : 30*h+h ≤ 40*h) (travel_in ht hf.1.2 hj hs)
  refine ⟨isolated.extend hh hf.1.1 hg hseg,
    present_mono _ (trace_prefix f g a b) hf.2,?_⟩
  rw [NNReal.coe_add,paste_end hg]
  exact travel_end ht

def corridorCenter (h : ℝ) := (((1-20*h)/2:ℝ):ℂ)
def corridorRadius (h : ℝ) := (1-20*h)/2 + 5*h
def corridor (h : ℝ) := closedBall (corridorCenter h) (corridorRadius h)
def wider (h : ℝ) := closedBall (corridorCenter h) (corridorRadius h+h)

lemma corridor_le (hh : 0 < h) : corridorRadius h ≤ 1 := by
  unfold corridorRadius
  linarith

lemma start_inside (hh' : h ≤ 1/64000) :
    dist 0 (corridorCenter h) = (1-20*h)/2 := by
  rw [dist_zero_left,corridorCenter,Complex.norm_real,Real.norm_of_nonneg (by linarith)]

lemma end_inside (hh' : h ≤ 1/64000) :
    dist (joinSpot h) (corridorCenter h) = (1-20*h)/2 := by
  rw [dist_eq_norm,joinSpot,corridorCenter,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  ring

lemma turn_inside (hh : 0 < h) (hh' : h ≤ 1/64000) : closedBall (joinSpot h) h ⊆ corridor h := by
  apply closedBall_subset_closedBall'
  rw [end_inside hh',corridorRadius]
  linarith

lemma norm_inside (hh : 0 < h) (hh' : h ≤ 1/64000) : closedBall (0:ℂ) (4*h) ⊆ corridor h := by
  apply closedBall_subset_closedBall'
  rw [start_inside hh',corridorRadius]
  linarith

lemma wider_re (hh : 0 < h) {z : ℂ} (hz : z ∈ wider h) : z.re < 1 := by
  have he := (re_le_dist z (corridorCenter h)).trans (mem_closedBall.mp hz)
  rw [corridorCenter,Complex.ofReal_re,corridorRadius] at he
  linarith

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
