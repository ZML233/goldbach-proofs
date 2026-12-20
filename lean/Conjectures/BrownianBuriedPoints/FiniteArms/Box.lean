import Conjectures.BrownianBuriedPoints.FiniteArms.Span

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

def box (a d : ℝ) := scaleMap2 d.toNNReal ∘ shiftMap2 a.toNNReal

lemma boxlaw (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (a : ℝ) (hd : 0 < d) :
    MeasurePreserving (box a d) (P.prod P) (P.prod P) :=
  (measurePreserving_scaleMap2 hB (Real.toNNReal_pos.mpr hd).ne').comp
    (measurePreserving_shiftMap2 hB _)

lemma Xbox (ha : 0 ≤ a) (hd : 0 < d) (f : Ω) {u : ℝ} (hu : 0 ≤ u) :
    X (box a d f) u = (Real.sqrt d)⁻¹ • (X f (a+d*u) - X f a) := by
  rw [box,Function.comp_apply,X_scaleMap2 _ _ hu,Real.coe_toNNReal _ hd.le,
    X_shiftMap2 _ _ (mul_nonneg hd.le hu),Real.coe_toNNReal _ ha,Complex.real_smul,
    Complex.ofReal_inv]

lemma near_congr (h : ∀ x ∈ I_unit, X f x = X g x) :
    f ∈ near p c ε ↔ g ∈ near p c ε := by
  have hh (z : ℝ) (hz : z ∈ I_unit) : spans p c ε f z ↔ spans p c ε g z := by
    unfold spans
    refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun y =>
      forall_congr' fun hy => ?_
    rw [h x ⟨hx.1,hx.2.trans hz.2⟩,h y ⟨hz.1.trans hy.1,hy.2⟩,h 0 ⟨le_rfl,zero_le_one⟩,
      h 1 ⟨zero_le_one,le_rfl⟩]
  exact exists_congr fun z => and_congr_right (hh z)

def cover (a b c : ℝ) (f : Ω) : Prop :=
  ∃ j, (∀ i, 2 ≤ p i (X f a - X f 0) ∧ 2 ≤ p i (X f 1 - X f b)) ∧
    (∀ x ∈ Icc 0 a, -c ≤ p j (X f a - X f x) ∧ ∀ i, -1 ≤ p i (X f a - X f x)) ∧
    (∀ y ∈ Icc b 1, -c ≤ p j (X f y - X f b) ∧ ∀ i, -1 ≤ p i (X f y - X f b))

set_option maxHeartbeats 800000 in
lemma fit (ha : 0 ≤ a) (hd : 0 < d) (hd' : d ≤ 1/2) (hb : a+d ≤ 1)
    (hc : 0 < c) (hcd : 3*c ≤ Real.sqrt d) (he : 0 < ε)
    (h : box a d f ∈ near p c ε) (hcv : cover p a (a+d) c f) :
    f ∈ near p c (ε/2) := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨j,hj,hl,hr⟩ := hcv
  have hd0 := Real.sqrt_pos.mpr hd
  have hd1 : d ≤ Real.sqrt d := by nlinarith [Real.sq_sqrt hd.le]
  let t := a+d*z
  have hat : a ≤ t := le_add_of_nonneg_right (mul_nonneg hd.le hz.1)
  have htb : t ≤ a+d := add_le_add_right (mul_le_of_le_one_right hd.le hz.2) a
  have core (x y : ℝ) (hx : x ∈ Icc a t) (hy : y ∈ Icc t (a+d)) :
      (∀ i, Real.sqrt d ≤ p i (X f y - X f a) ∧ Real.sqrt d ≤ p i (X f (a+d) - X f x)) ∧
      (ε/2 < y-x → ∃ i, c*(y-x) ≤ p i (X f y - X f x)) := by
    have xx : (x-a)/d ∈ Icc 0 z := ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
      (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact sub_le_iff_le_add'.mpr hx.2)⟩
    have yy : (y-a)/d ∈ Icc z 1 := ⟨(le_div_iff₀ hd).mpr
      (by rw [mul_comm]; exact le_sub_iff_add_le'.mpr hy.1),
      (div_le_iff₀ hd).mpr (by linarith [hy.2])⟩
    have hh := hz' _ xx _ yy
    rw [Xbox ha hd _ (hz.1.trans yy.1),Xbox ha hd _ xx.1,Xbox ha hd _ le_rfl,
      Xbox ha hd _ zero_le_one,mul_zero,add_zero,mul_one,mul_div_cancel₀ _ hd.ne',
      mul_div_cancel₀ _ hd.ne',add_sub_cancel,add_sub_cancel,sub_self,smul_zero,sub_zero,
      ← smul_sub,sub_sub_sub_cancel_right,← smul_sub,sub_sub_sub_cancel_right] at hh
    simp only [map_smul,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ hd0,one_mul] at hh
    refine ⟨hh.1,fun hyx => ?_⟩
    obtain ⟨i,hi⟩ := hh.2 (by rw [← sub_div,sub_sub_sub_cancel_right,lt_div_iff₀ hd]; nlinarith)
    refine ⟨i,le_trans ?_ hi⟩
    rw [← sub_div,sub_sub_sub_cancel_right,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hd]
    exact mul_le_mul_of_nonneg_left hd1 (mul_nonneg hc.le (by linarith))
  have tall (i) : Real.sqrt d ≤ p i (X f (a+d) - X f a) :=
    ((core a (a+d) ⟨le_rfl,hat⟩ ⟨htb,le_rfl⟩).1 i).1
  refine ⟨t,⟨ha.trans hat,htb.trans hb⟩,?_⟩
  intro x hx y hy
  have hub := mul_le_of_le_one_right hc.le (show y-x ≤ 1 by linarith [hy.2,hx.1])
  have left (i) : (if x ≤ a then -1 else Real.sqrt d) ≤ p i (X f (a+d) - X f x) := by
    split_ifs with h'
    · have h1 := (hl x ⟨hx.1,h'⟩).2 i
      have h2 := tall i
      simp only [map_sub] at h1 h2 ⊢
      linarith
    exact ((core x (a+d) ⟨(not_le.mp h').le,hx.2⟩ ⟨htb,le_rfl⟩).1 i).2
  have right (i) : (if a+d ≤ y then -1 else Real.sqrt d) ≤ p i (X f y - X f a) := by
    split_ifs with h'
    · have h1 := (hr y ⟨h',hy.2⟩).2 i
      have h2 := tall i
      simp only [map_sub] at h1 h2 ⊢
      linarith
    exact ((core a y ⟨le_rfl,hat⟩ ⟨hy.1,(not_le.mp h').le⟩).1 i).1
  constructor
  · intro i
    have hl' := left i
    have hr' := right i
    have hh := hj i
    simp only [map_sub] at hl' hr' hh ⊢
    constructor
    · split_ifs at hr' <;> linarith
    split_ifs at hl' <;> linarith
  intro he'
  by_cases hx' : x ≤ a
  · refine ⟨j,?_⟩
    have h1 := (hl x ⟨hx.1,hx'⟩).1
    by_cases hy' : a+d ≤ y
    · have h2 := (hr y ⟨hy',hy.2⟩).1
      have h3 := tall j
      simp only [map_sub] at h1 h2 h3 ⊢
      linarith
    have h2 := right j
    rw [ite_eq_right hy'] at h2
    simp only [map_sub] at h1 h2 ⊢
    linarith
  by_cases hy' : a+d ≤ y
  · refine ⟨j,?_⟩
    have h1 := (hr y ⟨hy',hy.2⟩).1
    have h2 := left j
    rw [ite_eq_right hx'] at h2
    simp only [map_sub] at h1 h2 ⊢
    linarith
  exact (core x y ⟨(not_le.mp hx').le,hx.2⟩ ⟨hy.1,(not_le.mp hy').le⟩).2 he'

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
