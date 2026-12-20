import Conjectures.BrownianBuriedPoints.FirstMerger.Window

/-
SPDX-License-Identifier: Apache-2.0
Uses the community BrownianBuriedPoints modules under Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FirstMergerAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux DoubleApproachAux AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {f g : Ω} {s t a b u v w q d m r h : ℝ}

variable {A B p : ℝ}

lemma visit_before (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ A)
    (hs : X f s ∈ KSet (T f v)) (ht : X f t ∈ KSet (T f v))
    (hn : HClass f u s ≠ HClass f u t)
    (he : ∀ y > A, ∃ x, A ≤ x ∧ x < y ∧ HClass f x s = HClass f x t) :
    (HClass f u s ∩ (X f '' Icc u A)).Nonempty := by
  by_contra h
  have hx : X f A ∉ HClass f u s := fun ha => h ⟨_,ha,A,⟨hu,le_rfl⟩,rfl⟩
  have hc : IsClosed (HClass f u s) := (isCompact_RClass (continuous_X f) (hv.trans hvu) _).isClosed
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp
    (hc.isOpen_compl.preimage (continuous_X f)) A hx
  obtain ⟨x,hx',hy,he'⟩ := he (A+δ) (by linarith)
  obtain ⟨_,hz,t,ht,rfl⟩ := must_visit hv hvu (hu.trans hx') le_rfl hs ht hn he'
  rcases le_total t A with hl|hl
  · exact h ⟨_,hz,t,⟨ht.1,hl⟩,rfl⟩
  exact hsub (mem_ball.mpr (show dist t A < δ by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith [ht.2])) hz

def stations (a b h v w d m r : ℝ) :=
  ⋃ i ∈ Finset.range (gridCount a b h), approachAt (tick a h i)
    (tick a h i*v) (tick a h i*w) d m r

lemma choose_station (ha : 0 ≤ a) (hab : a ≤ b) (hv : 0 < v) (hv' : v ≤ 1)
    (hh : 0 < h) (he : f ∈ phase a b v w d m) :
    ∃ i ∈ Finset.range (gridCount a b h), let u := tick a h i;
      ∀ R : ℝ, f ∉ fast u h R → f ∈ approachAt u (u*v) (u*w) d m R := by
  obtain ⟨s,t,A,ha₁,hb₁,hmark,hne,heq⟩ := he
  obtain ⟨i,hi,hn,hm⟩ := changes (fun x => x < A) ha₁ (not_lt.mpr hb₁.le) hab hh
  let u := tick a h i
  have hu : u ∈ Icc a b := tick_bound hab hh hi
  have hw : A ≤ u+h := (not_lt.mp hm).trans (min_le_left _ _)
  have hu₀ := ha.trans hu.1
  have hj := mul_nonneg hu₀ hv.le
  have hj' := mul_le_of_le_one_right hu₀ hv'
  obtain ⟨hs,ht,hsep⟩ := hmark u hu
  obtain ⟨hne',hc⟩ := hne u ⟨hu.1,hn⟩
  obtain ⟨_,hp,x,hx,rfl⟩ := visit_before hj hj' hn.le hs.2.1 ht.2.1 hne' heq
  have heq' : ∀ y > A, ∃ z, A ≤ z ∧ z < y ∧ HClass f z t = HClass f z s := by
    intro y hy
    obtain ⟨z,hz,hz',he⟩ := heq y hy
    exact ⟨z,hz,hz',he.symm⟩
  obtain ⟨_,hq,y,hy,rfl⟩ := visit_before hj hj' hn.le ht.2.1 hs.2.1 (Ne.symm hne') heq'
  refine ⟨i,hi,fun R hf => ⟨s,t,hs,ht,hsep,⟨_,hp,mem_closedBall.mpr ?_⟩,
    ⟨_,hq,mem_closedBall.mpr ?_⟩,hne',hc⟩⟩
  · exact le_of_not_gt fun h => hf ⟨x,Icc_subset_Icc_right hw hx,h⟩
  exact le_of_not_gt fun h => hf ⟨y,Icc_subset_Icc_right hw hy,h⟩

lemma station_split (ha : 0 ≤ a) (hab : a ≤ b) (hv : 0 < v) (hv' : v ≤ 1)
    (hb : b*v ≤ 2) (hh : 0 < h) (hr : 0 < r) (w d m : ℝ) :
    phase a b v w d m ⊆ stations a b h v w d m r ∪ ⋃ k : ℕ, lost a b h d m (bandRadius r k) := by
  intro f he
  obtain ⟨i,hi,hstat⟩ := choose_station ha hab hv hv' hh he
  rcases first_quiet f (tick a h i) hh hr with hf|⟨k,hf,hn⟩
  · exact .inl (mem_biUnion hi (hstat _ hf))
  have hu := tick_bound hab hh hi
  have hv₁ := mul_le_of_le_one_right (ha.trans hu.1) hv'
  have hv₂ := (mul_le_mul_of_nonneg_right hu.2 hv.le).trans hb
  exact .inr (mem_iUnion.mpr ⟨k,mem_biUnion hi
    ⟨pair_near hv₁ hv₂ (approach_pair (hstat _ hn)),hf⟩⟩)

-- Adapted lower estimate from DoubleApproach.Ratio, retaining the frozen side.
lemma shrink_approach (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : 1 ≤ u) (hb : u ≤ b) (v : ℝ) (hw : 0 ≤ w) (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) :
    (P.prod P).real (approachAt u (u*v) (u*w) d m r) ≤ (P.prod P).real (approachAt 1 v w (d/b) (m/b) r) := by
  have hu₀ := zero_lt_one.trans_le hu
  have hu₁ := inv_pos.mpr hu₀
  have hu₂ : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have h₁ := (inv_le_inv₀ (hu₀.trans_le hb) hu₀).mpr hb
  have h₂ := (Real.le_sqrt hu₁.le hu₁.le).mpr (by nlinarith)
  have h₃ := Real.sqrt_le_one.mpr hu₂
  obtain ⟨φ,e,hφ,he⟩ := rescaling hB hu₁
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))
  refine measureReal_mono ?_
  intro f hf
  have hp := scale_approach (he f) hu₀.le (mul_nonneg hu₀.le hw) hf
    (show d/b ≤ Real.sqrt u⁻¹*d by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (h₁.trans h₂) hd.le)
    (show m/b ≤ u⁻¹*m by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h₁ hm.le)
    (mul_le_of_le_one_left hr.le h₃)
  simp only [← mul_assoc,inv_mul_cancel₀ hu₀.ne',one_mul] at hp
  exact hp

lemma stations_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 1 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hh' : h ≤ 1)
    (v : ℝ) (hw : 0 ≤ w) (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) :
    (P.prod P).real (stations a b h v w d m r) ≤
      ((b+1)/h)*(P.prod P).real (approachAt 1 v w (d/b) (m/b) r) := by
  unfold stations
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i (hi : i ∈ Finset.range (gridCount a b h)) =>
    shrink_approach hB (ha.trans (tick_ge hh a i)) (tick_bound hab hh hi).2 v hw hd hm hr)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (gridCount_le (zero_le_one.trans ha) hab hh hh') measureReal_nonneg



lemma from_phase (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (ha : 1 ≤ a) (hab : a ≤ b)
    (hv : 0 < v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hb : b*v ≤ 2) (hd : 0 < d) (hm : 0 < m)
    (he : 0 < (P.prod P).real (phase a b v w d m)) :
    ∃ d₁ m₁ : ℝ, 0 < d₁ ∧ 0 < m₁ ∧ positiveRatio (pFun (P.prod P) v w d₁ m₁ 1) := by
  let z := (P.prod P).real (phase a b v w d m)
  have h₀ := zero_le_one.trans ha
  have hb' := (zero_lt_one.trans_le ha).trans_le hab
  have hd' := div_pos hd hb'
  have hm' := div_pos hm hb'
  have h₁ := gridRate_pos hb'.le hd hm hs.1 hs.2.1
  have h₂ := moment_nn P
  let M := 8*gridRate b d m B p*moment P
  obtain ⟨x,hx,hx',hx''⟩ := fine_mesh he (show 0 ≤ M by unfold M; positivity)
  refine ⟨d/b,m/b,hd',hm',x*z/(2*(b+1)),upperConst B p (m/b),min 1 (d/b/40),
    by unfold z; positivity,by positivity,?_⟩
  intro r hr hδ
  simp only [pFun,approach_unit]
  refine ⟨?_,(div_le_div_of_nonneg_right (measureReal_mono approach_pair) (sq_nonneg _)).trans
    (uniform_upper hB hs hv' hd' hm' hr (lt_min_iff.mp hδ).2)⟩
  let h := x*r^2
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ r^2 := mul_le_of_le_one_left (sq_nonneg _) hx'
  have hh' : h ≤ 1 := hle.trans (by nlinarith [(lt_min_iff.mp hδ).1])
  let y := (P.prod P).real (approachAt 1 v w (d/b) (m/b) r)
  have hcost : z ≤ (b+1)/h*y + M*h/r^2 := by
    refine (measureReal_mono (station_split h₀ hab hv hv' hb hh hr w d m)).trans ?_
    exact (measureReal_union_le _ _).trans (add_le_add
      (stations_bound hB.toIsPreBrownianReal ha hab hh hh' v hw hd hm hr)
      (lost_all hB hs h₀ hab hh hh' hd hm hr hle))
  rw [show M*h/r^2 = M*x by unfold h;field_simp] at hcost
  change M*x ≤ z/2 at hx''
  have hz : z/2 ≤ (b+1)/h*y := by linarith
  change x*z/(2*(b+1)) ≤ y/r^2
  unfold h at hz
  field_simp at hz ⊢
  linarith


theorem forward (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : (P.prod P) sourceEvent = 1) (hr : 0 < ((P.prod P).prod sample) recordEvent) :
    critical (P.prod P) := by
  obtain ⟨⟨a,b,v,w,d,m⟩,hp⟩ := choose_positive hB he hr
  obtain ⟨_,⟨ha,hab,hb,hv,hvw,hw,hd,hm,_⟩,_⟩ := sample_pos hp (ae_X_zero hB.toIsPreBrownianReal)
  obtain ⟨B,p,hs⟩ := get_supply hB (show 0 < (P.prod P) sourceEvent by rw [he];exact zero_lt_one)
  have ht : 0 < (P.prod P) (phase a b v w d m) :=
    hp.trans_le (measure_mono (fun _ hx => hx.2.2.2.2.2.2.2.2))
  have hv' := (hvw.trans hw).le
  refine ⟨v,w,by exact_mod_cast hv,by exact_mod_cast hvw,by exact_mod_cast hw,?_⟩
  exact from_phase hB hs ha.le hab.le hv hv' (hv.trans hvw).le
    ((mul_le_of_le_one_right (zero_le_one.trans (ha.trans hab).le) hv').trans hb.le) hd hm
    (ENNReal.toReal_pos ht.ne' (measure_ne_top _ _))

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
