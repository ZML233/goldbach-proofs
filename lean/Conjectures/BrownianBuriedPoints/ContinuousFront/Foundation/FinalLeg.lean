import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Narrow

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]
  {f g : Ω} {a b : ℝ≥0} {s t u r ε : ℝ} {z : ℂ}

/-- A cut between the initial and terminal portions of a path of fixed duration. -/
def approach (t : ℝ) := {f : Ω | ∃ u ∈ Icc (0:ℝ) t, bottleneck f 0 u t ∧
  (∀ x ∈ Icc 0 u, ‖X f x‖ ≤ 3/4) ∧ (∀ y ∈ Icc u t, ‖X f y-1‖ ≤ 4/5) ∧
  ‖X f t-1‖ < 1/50000}

lemma last_stage (hz : ‖z-1‖ ≤ 3/4) (hg : g ∈ travel (1-z) ε b)
    (he : ε ≤ 1/100000) (hy : s ∈ Icc (0:ℝ) b) :
    ‖z + X g s-1‖ ≤ 4/5 ∧ min z.re 1 - ε ≤ (z + X g s).re := by
  obtain ⟨d,hd,hd'⟩ := hg.2 s hy
  have eq : z + X g s - 1 = (X g s - (d:ℂ)*(1-z)) + ((1-d:ℝ):ℂ)*(z-1) := by
    push_cast; ring
  constructor
  · rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hd.2)]
    linarith [mul_le_of_le_one_left (norm_nonneg (z-1)) (sub_le_self 1 hd.1)]
  have h := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hd')
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  rw [Complex.add_re]
  rcases le_total z.re 1 with hle|hle
  · rw [min_eq_left hle]; nlinarith [hd.1]
  rw [min_eq_right hle]; nlinarith [hd.2]

set_option maxHeartbeats 500000 in
lemma final_leg (hf : f ∈ ramped ε a) (he : ε ≤ 1/100000)
    (hp : 0 < ε) (hg : X g 0 = 0) (ht : g ∈ travel (1-X f a) ε b) :
    paste a f g ∈ approach (a+b) := by
  obtain ⟨u,hu,hc,hl,hr⟩ := hf
  have hn := hr a (right_mem_Icc.mpr hu.2)
  have he' : (a:ℝ) ≤ (a:ℝ) + b := le_add_of_nonneg_right b.2
  have hfinal (s : ℝ) (hs : (a:ℝ) ≤ s) (hs' : s ≤ (a:ℝ) + b) :=
    last_stage hn ht he (s := s-a) ⟨sub_nonneg.mpr hs,by linarith⟩
  refine ⟨u,⟨hu.1,hu.2.trans he'⟩,?_,?_,?_,?_⟩
  · intro x hx y hy heq
    rw [X_paste_before (hx.2.trans hu.2)] at heq
    rcases le_total y (a:ℝ) with h|h
    · rw [X_paste_before h] at heq
      exact hc x hx y ⟨hy.1,h⟩ heq
    rw [paste_value hg h] at heq
    have hz := (hl _ hx).2
    rw [heq] at hz
    have hh := (hfinal y h hy.2).2
    rcases le_total (X f a).re 1 with hle|hle
    · rw [min_eq_left hle] at hh; linarith
    rw [min_eq_right hle] at hh
    have hh' := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hl _ hx).1)
    rw [heq] at hh'
    linarith
  · intro x hx
    rw [X_paste_before (hx.2.trans hu.2)]
    exact (hl _ hx).1
  · intro y hy
    rcases le_total y (a:ℝ) with h|h
    · rw [X_paste_before h]
      exact (hr _ ⟨hy.1,h⟩).trans (by norm_num)
    rw [paste_value hg h]
    exact (hfinal y h hy.2).1
  erw [X_paste_after (t := a) b.2 f g hg]
  erw [show X f a + X g b - 1 = X g b - (1-X f a) by abel]
  exact ht.1.trans_lt (by linarith)

theorem approach_pos (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ t : ℝ≥0, 0 < (P.prod P).real (approach t) := by
  obtain ⟨r,hr,b,hb⟩ := smallBlock_pos hB
  let ε := min (r/4) (1/100000)
  have hp : 0 < ε := lt_min (by positivity) (by norm_num)
  have he : ε ≤ 1/100000 := min_le_right _ _
  have hb' := hB.toIsPreBrownianReal
  obtain ⟨a,p,hp',ht⟩ := travel_pos hb' hp
  have hl : 0 < (P.prod P).real (ramped ε (a+b)) := by
    have hw := hp'.trans_le (ht (1/2) (by norm_num))
    refine (mul_pos hw hb).trans_le (outer_single (paste_preserving hb' a) _ _ hb.le ?_)
    refine Eventually.of_forall fun f hf => outer_mono ?_
    filter_upwards [ae_X_zero hb'] with g hg hs
    exact add_block hf he (by linarith [show ε ≤ r/4 from min_le_left _ _]) hg hs hp
  refine ⟨a+b+a,(mul_pos hl hp').trans_le (outer_single (paste_preserving hb' (a+b)) _ _ hp'.le ?_)⟩
  refine Eventually.of_forall fun f hf => ?_
  have hnorm : ‖1-X f (a+b)‖ ≤ 2 := by
    obtain ⟨_,hu,_,_,h⟩ := hf
    rw [norm_sub_rev]
    exact (h _ (right_mem_Icc.mpr hu.2)).trans (by norm_num)
  refine (ht _ hnorm).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hb'] with g hg ht'
  exact final_leg (a := a+b) hf he hp hg ht'

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
