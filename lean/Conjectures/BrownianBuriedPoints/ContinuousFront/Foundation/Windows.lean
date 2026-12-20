import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Bands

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

variable {P : Measure F} [IsProbabilityMeasure P] {a b r R : ℝ} {x : ℂ}
    {f g : Ω} {B : Set Ω} {σ : Ω → ℝ}

/-- A visit to a small ball, followed by escape, still leaving access through the
complement of the entire trace so far. -/
def pass (x : ℂ) (r R a b : ℝ) :=
  scan (sensor x (r/2)) a b ∩ {f | R ≤ dist (X f b) x} ∩ accessible x r R b

lemma pass_observed (x : ℂ) (r R : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Observed b (pass x r R a b) := by
  have ho := (gauge_sensor x (r/2) ha).observed b
  refine ⟨(ho.1.inter (measurableSet_le measurable_const
    ((measurable_X_eval b).dist measurable_const))).inter (accessible_open _ _ _ _).measurableSet,
    fun f g he => ?_⟩
  have he' := he (show b ∈ Icc 0 b from ⟨ha.trans hab,le_rfl⟩)
  simp only [pass,mem_inter_iff,mem_ofPred_eq,ho.2 f g he,he',accessible,T,he.image_eq]

lemma pass_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hab : a ≤ b) (ho : Observed a B)
    (x : ℂ) (hr : 0 < r) (n : ℕ) (he : R = 5000^(n+1)*r) :
    (P.prod P).real (B ∩ pass x r R a b) ≤ miss (P.prod P)^(n+1) * (P.prod P).real B := by
  let H := sensor x (r/2)
  let σ := alarm H a b
  have h : Gauge a H := gauge_sensor x (r/2) ha
  have hs : Past σ B := h.past ha hab ho
  refine hs.cost hB (ho.1.inter (pass_observed x r R ha hab).1) inter_subset_left ?_
  intro f _
  by_cases hf : f ∈ scan H a b
  · let z := tip σ f - x
    have hz : ‖z‖ < r := by
      rw [show z = X f (alarm H a b f)-x from rfl,← dist_eq_norm]
      exact (sub_nonpos.mp (h.hits hab hf)).trans_lt (half_lt_self hr)
    have hz' : ‖z‖ < R := by
      rw [he]
      exact hz.trans (lt_mul_of_one_lt_left hr (one_lt_pow₀ (by norm_num) (by omega)))
    refine (repeat_inside hB hr hz n he).trans (outer_mono ?_)
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hgood hbad
    exact blocked hs hg (h.bounds hab f).2 rfl hz' hgood hbad.2.1.2 hbad.2.2
  refine (sub_le_self _ (pow_nonneg (miss_nonneg _) (n+1))).trans ?_
  rw [← probReal_univ (μ := P.prod P)]
  have he' : σ f = b := ((h.least hab f).1).resolve_right fun h' =>
    hf ⟨_,h.bounds hab f,h'.2⟩
  refine measureReal_mono fun g _ hbad => hf (((h.observed b).2 _ _ ?_).mpr hbad.2.1.1)
  exact (hs.before f g).mono (Icc_subset_Icc_right he'.ge)

def lastRead : List ℚ → ℝ
  | [] => 0
  | b::_ => b

def ordered : List ℚ → Prop
  | [] => True
  | b::l => ordered l ∧ lastRead l ≤ b

def passes (x : ℂ) (r R : ℝ) : List ℚ → Set Ω
  | [] => univ
  | b::l => passes x r R l ∩ pass x r R (lastRead l) b

variable {l : List ℚ}

lemma ordered.nonneg (h : ordered l) : 0 ≤ lastRead l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => exact (ih h.1).trans h.2

lemma ordered.observed (h : ordered l) (x : ℂ) (r R : ℝ) :
    Observed (lastRead l) (passes x r R l) := by
  induction l with
  | nil => exact Observed.univ _
  | cons b l ih =>
    have hl := ih h.1
    have hp := pass_observed x r R (ordered.nonneg h.1) h.2
    exact ⟨hl.1.inter hp.1,fun f g he => and_congr
      (hl.2 f g (he.mono (Icc_subset_Icc_right h.2))) (hp.2 f g he)⟩

theorem ordered.bound (h : ordered l) (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (x : ℂ) (hr : 0 < r) (n : ℕ) (he : R = 5000^(n+1)*r) :
    (P.prod P).real (passes x r R l) ≤ (miss (P.prod P)^l.length)^(n+1) := by
  induction l with
  | nil => simp [passes]
  | cons b l ih =>
    have ho : ordered l := h.1
    refine (pass_bound hB ho.nonneg h.2 (ho.observed x r R) x hr n he).trans ?_
    rw [List.length_cons,pow_succ _ l.length,mul_comm (_ ^ l.length),mul_pow]
    exact mul_le_mul_of_nonneg_left (ih ho) (pow_nonneg (miss_nonneg _) _)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
