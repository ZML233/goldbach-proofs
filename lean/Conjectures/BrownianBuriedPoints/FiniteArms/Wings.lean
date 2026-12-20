import Conjectures.BrownianBuriedPoints.FiniteArms.Box

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ)
  {c ε a b d : ℝ} {f g : Ω} {P : Measure F} [IsProbabilityMeasure P]
def side (c : ℝ) (j : ι) (f : Ω) : Prop :=
  (∀ i, 4 ≤ p i (X f 1)) ∧ ∀ x ∈ I_unit,
    -c ≤ p j (X f x) ∧ ∀ i, -1 ≤ p i (X f x)

def pair (c : ℝ) := {q : Ω × Ω | ∃ j, side p c j q.1 ∧ side p c j q.2}

lemma pair_meas [Fintype ι] (c : ℝ) : MeasurableSet (pair p c) := by
  have hh (j : ι) : IsClosed {f | side p c j f} := by
    have h (t : ℝ) (i : ι) : Continuous (fun f => p i (X f t)) :=
      (p i).continuous.comp (continuous_X_uncurry.comp (continuous_id.prodMk continuous_const))
    simp only [side,ofPred_and,ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (h 1 i)).inter
      (isClosed_iInter fun t => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (h t j)).inter
          (isClosed_iInter fun i => isClosed_le continuous_const (h t i)))
  rw [pair,ofPred_exists]
  exact MeasurableSet.iUnion fun j => (hh j).measurableSet.prod (hh j).measurableSet

def normpair (a b : ℝ) :=
  Prod.map (scaleMap2 a.toNNReal ∘ revFull2 a.toNNReal) (scaleMap2 (1-b).toNNReal)

lemma normlaw (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (hb : b < 1) :
    let μ := P.prod P
    MeasurePreserving (normpair a b) (μ.prod μ) (μ.prod μ) :=
  ((measurePreserving_scaleMap2 hB (Real.toNNReal_pos.mpr ha).ne').comp
    (measurePreserving_revFull2 hB _)).prod
      (measurePreserving_scaleMap2 hB (Real.toNNReal_pos.mpr (sub_pos.mpr hb)).ne')

def triple (a b : ℝ) (q : (Ω × Ω) × Ω) :=
  paste b.toNNReal (paste a.toNNReal q.1.1 q.2) q.1.2

lemma triplelaw (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (a b : ℝ) :
    let μ := P.prod P
    MeasurePreserving (triple a b) ((μ.prod μ).prod μ) μ := by
  let μ := P.prod P
  have hass := measurePreserving_prodAssoc μ μ μ
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  exact (paste_preserving hB b.toNNReal).comp
    (((paste_preserving hB a.toNNReal).prod (MeasurePreserving.id μ)).comp
      ((hass.symm _).comp (((MeasurePreserving.id μ).prod hs).comp hass)))

lemma side_back {j : ι} (hc : 0 < c) (ha : 1/4 ≤ a) (ha' : a ≤ 1)
    (h : side p c j (scaleMap2 a.toNNReal f)) :
    (∀ i, 2 ≤ p i (X f a)) ∧ ∀ x ∈ Icc 0 a,
      -c ≤ p j (X f x) ∧ ∀ i, -1 ≤ p i (X f x) := by
  have hap : 0 < a := by linarith
  have hs := Real.sqrt_pos.mpr hap
  have he := Real.sq_sqrt hap.le
  have h1 : Real.sqrt a ≤ 1 := by nlinarith
  have h2 : 1/2 ≤ Real.sqrt a := by nlinarith
  have eq (t : ℝ) (ht : 0 ≤ t) (i) : p i (X (scaleMap2 a.toNNReal f) t) =
      p i (X f (a*t)) / Real.sqrt a := by
    rw [X_scaleMap2 _ _ ht,Real.coe_toNNReal _ hap.le,← Complex.ofReal_inv,← Complex.real_smul,
      map_smul,smul_eq_mul,inv_mul_eq_div]
  constructor
  · intro i
    have h' := h.1 i
    rw [eq 1 zero_le_one,mul_one,le_div_iff₀ hs] at h'
    linarith
  intro x hx
  have hx' := div_nonneg hx.1 hap.le
  have h' := h.2 _ ⟨hx',(div_le_one hap).mpr hx.2⟩
  constructor
  · have h'' := h'.1
    rw [eq _ hx',mul_div_cancel₀ _ hap.ne',le_div_iff₀ hs] at h''
    nlinarith
  intro i
  have h'' := h'.2 i
  rw [eq _ hx',mul_div_cancel₀ _ hap.ne',le_div_iff₀ hs] at h''
  linarith

lemma triple_cover (hc : 0 < c) (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/4)
    {q : (Ω × Ω) × Ω} (h0 : X q.1.2 0 = 0)
    (h : normpair a b q.1 ∈ pair p c) : cover p a b c (triple a b q) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 := ha0.trans hab
  obtain ⟨j,hj,hj'⟩ := h
  have hl := side_back p hc ha (by linarith) (f := revFull2 a.toNNReal q.1.1) (j := j) hj
  have hr := side_back p hc (a := 1-b) (by linarith) (by linarith) (f := q.1.2) (j := j) hj'
  have left (x : ℝ) (hx : x ∈ Icc 0 a) :
      X (triple a b q) a - X (triple a b q) x =
        X (revFull2 a.toNNReal q.1.1) (a-x) := by
    have e := Real.coe_toNNReal a ha0
    have e' := Real.coe_toNNReal b hb0
    rw [triple,X_paste_before (hab.trans_eq e'.symm),X_paste_before e.ge,
      X_paste_before (hx.2.trans (hab.trans_eq e'.symm)),X_paste_before (hx.2.trans_eq e.symm),
      X_revFull2_of_le _ _ (sub_nonneg.mpr hx.2) (by rw [e]; linarith [hx.1]),
      e,sub_sub_cancel]
  have right (y : ℝ) (hy : b ≤ y) :
      X (triple a b q) y - X (triple a b q) b = X q.1.2 (y-b) := by
    have e := Real.coe_toNNReal b hb0
    have he := X_paste_after (t := b.toNNReal) (sub_nonneg.mpr hy)
      (paste a.toNNReal q.1.1 q.2) q.1.2 h0
    rw [e,add_sub_cancel] at he
    rw [triple,he,X_paste_before e.ge,add_sub_cancel_left]
  refine ⟨j,fun i => ?_,fun x hx => ?_,fun y hy => ?_⟩
  · rw [left 0 ⟨le_rfl,ha0⟩,sub_zero,right 1 (by linarith)]
    exact ⟨hl.1 i,hr.1 i⟩
  · rw [left x hx]
    exact hl.2 _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  rw [right y hy.1]
  exact hr.2 _ ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
