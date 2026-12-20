import Conjectures.BrownianBuriedPoints.Clock.Decay
import Conjectures.BrownianBuriedPoints.Clock.Series
import Conjectures.BrownianBuriedPoints.Clock.Quiet

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

def back (f : Ω) := revFull2 1 f

def tame (f : Ω) := ∀ᶠ j in atTop, ∀ i : Cell j, quiet f (left i) (right i) (dy j)

def passesAll (f : Ω) (s c : ℝ) (M : ℕ) := ∀ e : Option Route, ∀ N : ℕ,
  ∀ᶠ j in atTop, ∀ i : Cell j,
    ¬bad f s e (left i) (right i) (dy j) (c*(dy j)^(2*M)) N

def valid (f : Ω) (s c : ℝ) (M : ℕ) :=
  passesAll f s c M ∧ passesAll (back f) (1-s) c M

variable {P : Measure F} [IsProbabilityMeasure P] {c : ℝ} {M : ℕ}

lemma ae_tame (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, tame f := by
  have hc : 0 ≤ fourth P := ENNReal.toReal_nonneg
  have h := grid_ae (μ := P.prod P)
    (fun j i => {f | ¬quiet f (left i) (right i) (dy j)})
    (by positivity : 0 ≤ 2*(fourth P*256^4))
    (fun j i => quiet_bound hB (left_nonneg i) (dy_pos j) (cell_len i))
  filter_upwards [h] with f hf
  exact hf.mono fun _ hj i => not_not.mp (hj i)

lemma ae_pass (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : abundant (P.prod P) c M) :
    ∀ᵐ p ∂(P.prod P).prod uni, passesAll p.1 p.2 c M := by
  have := uni_prob
  refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun N => ?_
  exact grid_ae (μ := (P.prod P).prod uni) (fun j i => {p |
    bad p.1 p.2 e (left i) (right i) (dy j) (c*(dy j)^(2*M)) N})
    (by positivity : 0 ≤ 6*(N:ℝ)^2) (price_cell hB hc (Nat.cast_nonneg N) e)

lemma reflect_uni : MeasurePreserving (fun t => 1-t) uni uni := by
  have hm : MeasurePreserving (fun t : ℝ => 1-t) volume volume := by
    rw [show (fun t : ℝ => 1-t) = (fun t => 1+t) ∘ Neg.neg by funext t; simp [sub_eq_add_neg]]
    exact (measurePreserving_add_left (volume : Measure ℝ) 1).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he : (fun t : ℝ => 1-t) ⁻¹' I_unit = I_unit := by
    ext t; simp only [mem_preimage,I_unit,mem_Icc]; constructor <;> rintro ⟨h,h'⟩ <;>
      constructor <;> linarith
  have h := hm.restrict_preimage (show MeasurableSet I_unit from measurableSet_Icc)
  rwa [he] at h

lemma ae_valid (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : abundant (P.prod P) c M) :
    ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂volume, s ∈ I_unit → valid f s c M := by
  have := uni_prob
  have hp := ae_pass hB hc
  have hb := (measurePreserving_revFull2 hB.toIsPreBrownianReal 1).prod reflect_uni
  have hv : ∀ᵐ p ∂(P.prod P).prod uni, valid p.1 p.2 c M :=
    hp.and (hb.quasiMeasurePreserving.ae hp)
  exact (Measure.ae_ae_of_ae_prod hv).mono fun _ h =>
    (ae_restrict_iff' measurableSet_Icc).mp h

end
end Conjectures.BrownianBuriedPoints.ClockAux
