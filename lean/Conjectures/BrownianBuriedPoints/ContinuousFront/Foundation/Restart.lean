import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Events
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Gaussian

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

variable {P : Measure F} [IsProbabilityMeasure P] {σ : Ω → ℝ} {B E : Set Ω}
    {f g : Ω} {a b M c δ t : ℝ}

def spliceAt (σ : Ω → ℝ) (f g : Ω) := paste (epoch σ f) f g

lemma Past.before (h : Past σ B) (f g : Ω) :
    EqOn (X f) (X (spliceAt σ f g)) (Icc 0 (σ f)) :=
  fun _ hu => (X_paste_before (hu.2.trans_eq (h.coe f).symm) f g).symm

lemma Past.prefix_eq (h : Past σ B) (f g : Ω) :
    σ (spliceAt σ f g) = σ f ∧ (f ∈ B ↔ spliceAt σ f g ∈ B) ∧
    tip σ (spliceAt σ f g) = tip σ f ∧
    T (spliceAt σ f g) (σ (spliceAt σ f g)) = T f (σ f) := by
  obtain ⟨he,he'⟩ := h.same (h.before f g)
  refine ⟨he,he',?_,?_⟩
  · rw [tip,he]
    exact (h.before f g ⟨h.1 f,le_rfl⟩).symm
  rw [he]
  exact EqOn.image_eq (h.before f g).symm

lemma Past.height_eq (h : Past σ B) (f g : Ω) (a b : ℝ) :
    heightAt a b σ (spliceAt σ f g) = heightAt a b σ f := by
  obtain ⟨_,_,ht,hT⟩ := h.prefix_eq f g
  rw [heightAt,hT,ht]
  rfl

lemma Past.after (h : Past σ B) (f : Ω) (hg : X g 0 = 0) (ht : 0 ≤ t) :
    X (spliceAt σ f g) (σ f + t) = tip σ f + X g t := by
  have he := X_paste_after (t := epoch σ f) ht f g hg
  rw [h.coe] at he
  exact he

lemma Past.cost (h : Past σ B) (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : MeasurableSet E) (hs : E ⊆ B)
    (hc : ∀ f ∈ B, 1-c ≤ (P.prod P).real {g | spliceAt σ f g ∉ E}) :
    (P.prod P).real E ≤ c * (P.prod P).real B := by
  rcases le_total 1 c with hl|hl
  · exact (measureReal_mono hs).trans (le_mul_of_one_le_left measureReal_nonneg hl)
  have hle := outer_single (Past.law hB.toIsPreBrownianReal h) (B \ E) B (sub_nonneg.mpr hl)
    (Eventually.of_forall (fun f hf => (hc f hf).trans
      (measureReal_mono fun g hg => ⟨(h.prefix_eq f g).2.1.mp hf,hg⟩)))
  rw [measureReal_sdiff hs he] at hle
  linarith

def escaped (a b : ℝ) (σ : Ω → ℝ) (B : Set Ω) (M δ : ℝ) :=
  {f | f ∈ B ∧ ∃ t, σ f ≤ t ∧ prior a b f t ∧
    M*(heightAt a b σ f+δ) < dist (X f t) (tip σ f)}

def slow (a b : ℝ) (σ : Ω → ℝ) (B : Set Ω) (M : ℝ) :=
  {f | f ∈ B ∧ 0 < heightAt a b σ f ∧
    dist (X f (σ f + M^4*(heightAt a b σ f)^2)) (tip σ f) ≤ M*heightAt a b σ f}

lemma Past.slow_meas (h : Past σ B) (a b M : ℝ) : MeasurableSet (slow a b σ B M) := by
  have hm := h.height_meas a b
  have ht : Measurable (fun f => σ f + M^4*(heightAt a b σ f)^2) :=
    h.meas.add (measurable_const.mul (hm.pow_const (2:ℕ)))
  exact h.2.1.inter ((measurableSet_lt (measurable_const (a := (0:ℝ))) hm).inter
    (measurableSet_le ((path_joint.measurable.comp (measurable_id.prodMk ht)).dist h.tip_meas)
      ((measurable_const (a := M)).mul hm)))

lemma Past.escape_meas (h : Past σ B) (hab : a < b) (hm : 0 < M) (hd : 0 ≤ δ) :
    MeasurableSet (escaped a b σ B M δ) := by
  let L (f : Ω) := M*(heightAt a b σ f + δ)
  have hl : Measurable L := measurable_const.mul ((h.height_meas a b).add_const δ)
  have he : escaped a b σ B M δ = B ∩ ⋃ q : ℚ, ⋃ (_ : (0:ℝ) ≤ q),
      {f | σ f ≤ q} ∩ {f | active a b f q}ᶜ ∩ {f | L f < dist (X f q) (tip σ f)} := by
    ext f
    constructor
    · rintro ⟨hf,t,ht,hp,hlt⟩
      have hst : σ f < t := ht.lt_of_ne (by
        rintro rfl
        exact hlt.not_ge ((dist_self _).trans_le (mul_nonneg hm.le (add_nonneg gap_nonneg hd))))
      have ho : IsOpen {s | L f < dist (X f s) (tip σ f)} :=
        isOpen_lt continuous_const ((continuous_X f).dist continuous_const)
      obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho t hlt
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hst (show t-r < t by linarith))
      obtain ⟨hs,hr'⟩ := max_lt_iff.mp hq
      have hq₀ := (h.1 f).trans hs.le
      exact ⟨hf,mem_iUnion₂.mpr ⟨q,hq₀,⟨hs.le,hp q ⟨hq₀,hq'.le⟩⟩,
        hsub (by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)⟩⟩
    rintro ⟨hf,hq⟩
    obtain ⟨q,hq₀,⟨hs,hp⟩,hl'⟩ := mem_iUnion₂.mp hq
    exact ⟨hf,q,hs,(prior_iff hq₀).mpr hp,hl'⟩
  rw [he]
  refine h.2.1.inter (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_)
  exact (((h.2.2 _ hq).1).inter (measurable_all hq (closed_west a) (closed_bank b)
    (shores hab)).compl).inter (measurableSet_lt hl ((measurable_X_eval _).dist h.tip_meas))

lemma Past.slow_bound (h : Past σ B) (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (a b : ℝ) (hm : 0 < M) :
    (P.prod P).real (slow a b σ B M) ≤ 1/(2*M^2)*(P.prod P).real B := by
  refine h.cost hB (h.slow_meas a b M) (fun _ he => he.1) ?_
  intro f _
  let d := heightAt a b σ f
  let S := {g : Ω | ‖X g (M^4*d^2)‖ ≤ M*d}
  by_cases hd : 0 < d
  · have hs : MeasurableSet S := measurableSet_le (measurable_X_eval _).norm measurable_const
    have hle : 1-1/(2*M^2) ≤ (P.prod P).real Sᶜ := by
      rw [probReal_compl_eq_one_sub hs]
      exact sub_le_sub_left (gaussian_disk hB.toIsPreBrownianReal hd hm) _
    refine hle.trans (outer_mono ?_)
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hng hh
    obtain ⟨he,_,ht,_⟩ := h.prefix_eq f g
    have h' := hh.2.2
    rw [h.height_eq,he,ht,h.after f hg (by positivity),dist_self_add_left] at h'
    exact hng h'
  refine (show 1-1/(2*M^2) ≤ 1 by exact sub_le_self _ (by positivity)).trans ?_
  rw [← probReal_univ (μ := P.prod P)]
  exact measureReal_mono fun g _ he => hd (he.2.1.trans_eq (h.height_eq f g a b))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
