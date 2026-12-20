import Conjectures.BrownianBuriedPoints.FirstMerger.Limit
import Conjectures.BrownianBuriedPoints.FirstMerger.Weights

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

variable {B p c : ℝ}

def mesh (q a b h r : ℝ) := ⋃ i ∈ Finset.range (gridCount a b h), frame q (tick a h i) h r

lemma mesh_meas (hq : 0 ≤ q) (hqa : q ≤ a) (hh : 0 < h) (b r : ℝ) :
    MeasurableSet (mesh q a b h r) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    frame_meas hq (hqa.trans (tick_ge hh _ i)) hh.le r

lemma mesh_sum [IsFiniteMeasure μ] (hq : 0 ≤ q) (hqa : q ≤ a) (hh : 0 < h) (b r : ℝ) :
    (μ.prod sample).real (mesh q a b h r) =
      ∑ i ∈ Finset.range (gridCount a b h), (μ.prod sample).real (frame q (tick a h i) h r) := by
  have hd {i j : ℕ} (hij : i < j) :
      Disjoint (frame q (tick a h i) h r) (frame q (tick a h j) h r) := by
    apply disjoint_left.mpr
    exact fun _ hi => frame_bound hi (by rw [← tick_succ]; exact tick_mono a hh hij)
  refine measureReal_biUnion_finset ?_ (fun i _ => frame_meas hq
    (hqa.trans (tick_ge hh a i)) hh.le r)
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim (fun h => hd h) (fun h => (hd h).symm)

lemma one_cost (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (hv : 0 < v) (hvw : v < w)
    (hu : 1 ≤ u) (hu' : u ≤ 2) (hw : u*w ≤ q) (hqu : q ≤ u)
    (hr : 0 < r) (hd : 20*(2*r) < d) (hm : 0 < m)
    (hl : c ≤ pFun (P.prod P) v w d m 1 r) :
    c*r^2*p*m^2 ≤ ((P.prod P).prod sample).real (frame q u (B*(2*r)^2) (2*r)) := by
  have h₀ := zero_lt_one.trans_le hu
  have hd' : 0 < d := lt_trans (by positivity) hd
  have h₁ : c*r^2 ≤ (P.prod P).real (evSet v w d m r 1) :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mp hl
  have h₂ := scale_up (v := v) hb hu hu' (hv.trans hvw).le hd' hm hr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₁.trans h₂) hs.2.1.le)
    (sq_nonneg _)).trans (frame_cost hb hs (mul_pos h₀ hv).le
      (mul_lt_mul_of_pos_left hvw h₀) hw hqu (hqu.trans hu') (by positivity) hd hm)

lemma mesh_bound (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (hv : 0 < v) (hvw : v < w)
    (ha : 1 < a) (hab : a < b) (hb' : b < 2) (hw : b*w ≤ q) (hqa : q ≤ a)
    (hr : 0 < r) (hd : 20*(2*r) < d) (hm : 0 < m) (hc : 0 < c)
    (hl : c ≤ pFun (P.prod P) v w d m 1 r) :
    (b-a)/(4*B)*c*p*m^2 ≤
      ((P.prod P).prod sample).real (mesh q a b (B*(2*r)^2) (2*r)) := by
  have hB := hs.1
  have hp := hs.2.1
  have hq := (mul_pos ((zero_lt_one.trans ha).trans hab) (hv.trans hvw)).le.trans hw
  let h := B*(2*r)^2
  have hh : 0 < h := by unfold h; positivity
  have hn : (b-a)/h ≤ (gridCount a b h : ℝ) := by
    rw [gridCount,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  rw [mesh_sum hq hqa hh]
  calc
    _ = (b-a)/h * (c*r^2*p*m^2) := by unfold h; field_simp; ring
    _ ≤ (gridCount a b h:ℝ) * (c*r^2*p*m^2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = ∑ _i ∈ Finset.range (gridCount a b h), c*r^2*p*m^2 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hu := tick_bound hab.le hh hi
      exact one_cost hb hs hv hvw (ha.le.trans hu.1) (hu.2.trans hb'.le)
        ((mul_le_mul_of_nonneg_right hu.2 (hv.trans hvw).le).trans hw)
        (hqa.trans hu.1) hr hd hm hl

lemma repeated_mass {ν : Measure SampleSpace} [IsFiniteMeasure ν] {E : ℕ → Set SampleSpace}
    (he : ∀ i, MeasurableSet (E i)) (hc : 0 < c) (h : ∀ᶠ i in atTop, c ≤ ν.real (E i)) :
    0 < ν {z | ∀ n, ∃ i ≥ n, z ∈ E i} := by
  let G (n : ℕ) := ⋃ i ≥ n, E i
  have hg : Antitone G := fun _ _ hnm => iUnion₂_mono' fun i hi => ⟨i,hnm.trans hi,Subset.rfl⟩
  have hm (n : ℕ) : MeasurableSet (G n) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => he _
  have hs : {z | ∀ n, ∃ i ≥ n, z ∈ E i} = ⋂ n, G n := by ext; simp [G]
  rw [hs,hg.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  refine (ENNReal.ofReal_pos.mpr hc).trans_le (le_iInf fun n => ?_)
  obtain ⟨i,hi,hle⟩ := ((eventually_ge_atTop n).and h).exists
  exact (ENNReal.ofReal_le_ofReal hle).trans ((ENNReal.ofReal_toReal
    (measure_ne_top ν (E i))).le.trans (measure_mono (subset_iUnion₂ (s := fun i _ => E i) i hi)))


theorem backward (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : (P.prod P) sourceEvent = 1) (h : critical (P.prod P)) :
    0 < ((P.prod P).prod sample) recordEvent := by
  obtain ⟨v,w,hv,hvw,hw,d,m,hd,hm,c,_,δ,hc,hδ,hl⟩ := h
  have hv₀ : 0 < (v:ℝ) := by exact_mod_cast hv
  have hvw' : (v:ℝ) < w := by exact_mod_cast hvw
  have hw' : (w:ℝ) < 1 := by exact_mod_cast hw
  have hw₀ := hv₀.trans hvw'
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (by norm_num : (1:ℝ) < 2)
    (show 1 < 1/(w:ℝ) by rw [lt_div_iff₀ hw₀,one_mul]; exact hw'))
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hbw := ((lt_div_iff₀ hw₀).mp (lt_min_iff.mp hb').2).le
  obtain ⟨B,p,hs⟩ := get_supply hB (show 0 < (P.prod P) sourceEvent by rw [he];exact zero_lt_one)
  have hBp := hs.1
  have hp := hs.2.1
  let R (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hr (n : ℕ) : 0 < R n := by unfold R; positivity
  have hlim : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let H (n : ℕ) := B*(2*R n)^2
  have hh (n : ℕ) : 0 < H n := by unfold H; have := hr n; positivity
  let E (n : ℕ) := mesh 1 a b (H n) (2*R n)
  have hme (n) : MeasurableSet (E n) := mesh_meas zero_le_one ha.le (hh _) _ _
  have hmass : ∀ᶠ n in atTop, (b-a)/(4*B)*c*p*m^2 ≤ ((P.prod P).prod sample).real (E n) := by
    filter_upwards [hlim.eventually (gt_mem_nhds hδ),
      hlim.eventually (gt_mem_nhds (show 0 < d/40 by positivity))] with n hδ' hd'
    exact mesh_bound hB.toIsPreBrownianReal hs hv₀ hvw' ha hab (lt_min_iff.mp hb').1
      hbw ha.le (hr n) (by linarith) hm hc (hl _ (hr n) hδ').1
  have hr' : Tendsto (fun n => 2*R n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 2
  have hh' : Tendsto H atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (hr'.pow 2).const_mul B
  have hpos := repeated_mass hme (by have := sub_pos.mpr hab; positivity) hmass
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [typical hB he] with z hz hrep
  apply limit_record (k := 1) hz.1 hz.2 ha (lt_min_iff.mp hb').1 (by simpa using ha)
  rw [Rat.cast_one]
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((hh'.eventually (gt_mem_nhds hε)).and (hr'.eventually (gt_mem_nhds hε)))
  obtain ⟨i,hi,hi'⟩ := hrep n
  obtain ⟨j,hj,hframe⟩ := mem_iUnion₂.mp hi'
  exact ⟨_,tick_bound hab.le (hh i) hj,_,_,(hh i).le,(hn i hi).1,(hn i hi).2,hframe⟩

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
