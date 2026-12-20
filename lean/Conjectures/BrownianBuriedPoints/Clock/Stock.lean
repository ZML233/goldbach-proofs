import Conjectures.BrownianBuriedPoints.Clock.Seal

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

def stock (z : ℂ) (ρ L m : ℝ) := {f : Ω |
  (∀ s ∈ I_unit, ‖X f s‖ ≤ L) ∧ ∃ x : ℂ, 5*ρ ≤ dist x z ∧
    m ≤ (occMass f 1 (RClass (T f 1) x ∩ ball z (ρ/16))).toReal}

def vacant (f : Ω) := ∀ x ∈ T f 1, occMass f 1 (RClass (T f 1) x) = 0

variable {f : Ω} {x z : ℂ} {ρ m L : ℝ} {P : Measure F} [IsProbabilityMeasure P]

lemma radius_bound (f : Ω) : ∃ n : ℕ, ∀ s ∈ I_unit, ‖X f s‖ ≤ n := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (continuous_X f).norm.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt ‖X f t‖
  exact ⟨n,fun _ hs => (ht hs).trans hn.le⟩

def center := TopologicalSpace.denseSeq ℂ

lemma spot {y : ℂ} (h : y ≠ x) :
    ∃ i k : ℕ, 5 * eps k ≤ dist x (center i) ∧ y ∈ ball (center i) (eps k/16) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < dist x y/6 by
    have := dist_pos.mpr (Ne.symm h); positivity)
  change eps k < _ at hk
  have hp := eps_pos k
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open isOpen_ball
    (show (ball y (eps k/16)).Nonempty from ⟨y,mem_ball_self (by positivity)⟩)
  change center i ∈ ball y _ at hi
  have h' := mem_ball.mp hi
  exact ⟨i,k,by linarith [dist_triangle x (center i) y],mem_ball.mpr (by rw [dist_comm]; exact h')⟩

lemma has_stock (hd : diffuse f) (hv : ¬vacant f) :
    ∃ i k n l : ℕ, f ∈ stock (center i) (eps k) l (eps n) := by
  unfold vacant at hv
  push Not at hv
  obtain ⟨x,_,he⟩ := hv
  obtain ⟨l,hl⟩ := radius_bound f
  by_contra! hn
  let C (i k : ℕ) := RClass (T f 1) x ∩ ball (center i) (eps k/16)
  let A (i k : ℕ) := {s | (s ∈ I_unit ∧ X f s ∈ C i k) ∧ 5 * eps k ≤ dist x (center i)}
  have hz (i k : ℕ) : volume (A i k) = 0 := by
    by_contra hne
    have hm : 0 < (occMass f 1 (C i k)).toReal :=
      ENNReal.toReal_pos (((pos_iff_ne_zero.mpr hne).trans_le (measure_mono fun _ h => h.1)).ne')
        (occ_finite _ _)
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hm
    obtain ⟨s,hs⟩ := nonempty_of_measure_ne_zero hne
    exact hn i k n l ⟨hl,x,hs.2,hn'.le⟩
  apply he
  refine measure_mono_null ?_ (measure_union_null (hd {x} (countable_singleton x))
    (measure_iUnion_null fun i => measure_iUnion_null (hz i)))
  intro s hs
  by_cases e : X f s = x
  · exact .inl ⟨hs.1,e⟩
  obtain ⟨i,k,hx,h⟩ := spot e
  exact .inr (mem_iUnion₂.mpr ⟨i,k,⟨hs.1,hs.2,h⟩,hx⟩)

lemma stock_exists (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hn : ¬∀ᵐ f ∂P.prod P, vacant f) :
    ∃ z : ℂ, ∃ ρ L m : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 < m ∧ 0 < (P.prod P).real (stock z ρ L m) := by
  by_contra! h
  have he (i k n l : ℕ) : ∀ᵐ f ∂P.prod P, f ∉ stock (center i) (eps k) l (eps n) := by
    rw [ae_iff]
    simp only [not_not]
    rw [← measureReal_eq_zero_iff]
    exact le_antisymm (h _ _ _ _ (eps_pos k) (Nat.cast_nonneg l) (eps_pos n)) measureReal_nonneg
  apply hn
  filter_upwards [diffuse_ae hB,ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun l => he i k n l] with f hf h'
  by_contra hv
  obtain ⟨i,k,n,l,hf'⟩ := has_stock hf hv
  exact h' i k n l hf'

lemma stock_lock (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hr : 0 < ρ) (hm : 0 < m) (hs : 0 < (P.prod P).real (stock z ρ L m)) :
    Nonempty (Lock (P.prod P)) := by
  apply lock_exists hB
  refine (ENNReal.toReal_pos_iff.mp hs).1.trans_le (measure_mono ?_)
  rintro f ⟨_,x,hx,hx'⟩ h
  obtain ⟨s,_,hy,hz⟩ := nonempty_of_measure_ne_zero
    (ENNReal.toReal_pos_iff.mp (hm.trans_le hx')).1.ne'
  have he : x = X f s := h _ _ hy
  rw [he] at hx
  linarith [mem_ball.mp hz]

end
end Conjectures.BrownianBuriedPoints.ClockAux
