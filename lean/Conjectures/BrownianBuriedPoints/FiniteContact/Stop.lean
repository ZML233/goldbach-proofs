import Conjectures.BrownianBuriedPoints.FiniteContact.Paste

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {K : Set ℂ} {z : ℂ}

def times (K : Set ℂ) (z : ℂ) (f : Ω) := {u : ℝ | 0 ≤ u ∧ z + X f u ∈ K}
def first (K : Set ℂ) (z : ℂ) (f : Ω) := (sInf (times K z f)).toNNReal
def hits (K : Set ℂ) (z : ℂ) := {f : Ω | (times K z f).Nonempty}

lemma first_mem (hk : IsClosed K) {f : Ω} (hf : f ∈ hits K z) :
    (first K z f : ℝ) ∈ times K z f := by
  have hc : IsClosed (times K z f) :=
    isClosed_Ici.inter (hk.preimage (continuous_const.add (continuous_X f)))
  have hm := hc.csInf_mem hf (show BddBelow (times K z f) from ⟨0, fun _ h => h.1⟩)
  rwa [first,Real.coe_toNNReal _ hm.1]

lemma first_le {f : Ω} {u : ℝ} (hu : u ∈ times K z f) : (first K z f : ℝ) ≤ u := by
  have h := csInf_le (show BddBelow (times K z f) from ⟨0,fun _ h => h.1⟩) hu
  rw [first,Real.coe_toNNReal _ (le_csInf ⟨u,hu⟩ fun _ h' => h'.1)]
  exact h

def byTime (K : Set ℂ) (z : ℂ) (t : ℝ≥0) := {f : Ω | f ∈ hits K z ∧ first K z f ≤ t}

lemma byTime_iff (hk : IsClosed K) {f : Ω} {t : ℝ≥0} :
    f ∈ byTime K z t ↔ ∃ u ∈ Icc (0:ℝ) t, z + X f u ∈ K := by
  constructor
  · exact fun h => ⟨first K z f, ⟨(first K z f).2, NNReal.coe_le_coe.mpr h.2⟩,
      (first_mem hk h.1).2⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u,hu.1,h⟩,NNReal.coe_le_coe.mp ((first_le (K := K) (z := z) (f := f)
      (u := u) ⟨hu.1,h⟩).trans hu.2)⟩

lemma byTime_meas (hk : IsClosed K) (z : ℂ) (t : ℝ≥0) :
    MeasurableSet (byTime K z t) := by
  let I := Icc (0:ℝ) t
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (fun p : Ω × I => z + X p.1 p.2) :=
    continuous_const.add (continuous_X_uncurry.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have he : byTime K z t = Prod.fst '' ((fun p : Ω × I => z + X p.1 p.2) ⁻¹' K) := by
    ext f
    rw [byTime_iff hk]
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨(f,⟨u,hu⟩),h,rfl⟩
    · rintro ⟨⟨g,u⟩,h,rfl⟩
      exact ⟨u,u.property,h⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ (hk.preimage hc)).measurableSet

lemma byTime_stop (hk : IsClosed K) (z : ℂ) {s t : ℝ≥0} (hst : s ≤ t) :
    stopMap2 t ⁻¹' byTime K z s = byTime K z s := by
  ext f
  rw [mem_preimage,byTime_iff hk,byTime_iff hk]
  exact exists_congr fun u => and_congr_right fun hu => by
    rw [X_stopMap2_of_le t f (hu.2.trans (NNReal.coe_le_coe.mpr hst))]

lemma first_meas (hk : IsClosed K) (z : ℂ) : Measurable (first K z) := by
  have he : hits K z = ⋃ k : ℕ, byTime K z k := by
    ext f
    simp only [mem_iUnion,byTime,mem_ofPred_eq]
    exact ⟨fun h => (exists_nat_ge (first K z f)).imp fun _ ht => ⟨h,ht⟩,
      fun ⟨_,h,_⟩ => h⟩
  have hm : MeasurableSet (hits K z) := by
    rw [he]
    exact MeasurableSet.iUnion fun _ => byTime_meas hk z _
  apply measurable_of_Iic
  intro t
  have heq : first K z ⁻¹' Iic t = byTime K z t ∪ (hits K z)ᶜ := by
    ext f
    by_cases hf : f ∈ hits K z
    · simp [byTime,hf]
    · have hemp := not_nonempty_iff_eq_empty.mp (show ¬(times K z f).Nonempty from hf)
      simp [hf,first,hemp,Real.sInf_empty]
  rw [heq]
  exact (byTime_meas hk z t).union hm.compl

private def idx (n : ℕ) (t : ℝ≥0) := ⌈t * (n+1 : ℝ≥0)⌉₊
private def mesh (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(n+1:ℝ≥0)

private lemma idx_meas (n : ℕ) : Measurable (idx n) := by
  apply measurable_of_Iic
  intro k
  simp only [idx,preimage_ofPred_eq,Iic, Nat.ceil_le]
  exact measurableSet_le (measurable_id.mul_const _) measurable_const

private lemma idx_mesh (n k : ℕ) (t : ℝ≥0) : idx n t ≤ k ↔ t ≤ mesh n k := by
  rw [mesh,le_div_iff₀ (by positivity),idx,Nat.ceil_le]

private lemma mesh_lim (t : ℝ≥0) : Tendsto (fun n : ℕ => mesh n (idx n t)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have ht : Tendsto (fun n : ℕ => (t:ℝ) + 1/(n+1:ℝ)) atTop (𝓝 (t:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t:ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => NNReal.coe_le_coe.mpr ((idx_mesh n _ t).mp le_rfl)) ?_
  intro n
  have h := NNReal.coe_lt_coe.mpr (Nat.ceil_lt_add_one (show 0 ≤ t * (n+1 : ℝ≥0) from zero_le))
  simp only [NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one] at h
  simp only [mesh,idx,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one]
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact h.le


private lemma rounded_partition (hk : IsClosed K) (z : ℂ) (n k : ℕ) :
    let A := {f : Ω | f ∈ hits K z ∧ idx n (first K z f) = k}
    MeasurableSet A ∧ stopMap2 (mesh n k) ⁻¹' A = A := by
  let A (k : ℕ) := {f : Ω | f ∈ hits K z ∧ idx n (first K z f) = k}
  have heq (k : ℕ) : A k = byTime K z (mesh n k) \ ⋃ j < k, byTime K z (mesh n j) := by
    ext f
    simp only [A,byTime,mem_ofPred_eq,Set.mem_sdiff,mem_iUnion,← idx_mesh]
    constructor
    · rintro ⟨hh,hk'⟩
      exact ⟨⟨hh,hk'.le⟩, fun ⟨j,hj,_,hj'⟩ => by omega⟩
    · rintro ⟨⟨hh,hk'⟩,hn⟩
      exact ⟨hh,le_antisymm hk' (le_of_not_gt (fun h => hn ⟨_,h,hh,le_rfl⟩))⟩
  have ham (k : ℕ) : MeasurableSet (A k) := by
    rw [heq]
    exact (byTime_meas hk z _).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => byTime_meas hk z _)
  have has (k : ℕ) : stopMap2 (mesh n k) ⁻¹' A k = A k := by
    rw [heq,preimage_sdiff,byTime_stop hk z le_rfl,preimage_iUnion]
    apply congrArg (fun s => byTime K z (mesh n k) \ s)
    apply iUnion_congr
    intro j
    rw [preimage_iUnion]
    exact iUnion_congr fun hj => byTime_stop hk z
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hj)) zero_le)
  exact ⟨ham k,has k⟩

private lemma partition_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : ℕ → Set α) (ha : ∀ k, MeasurableSet (A k))
    (had : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ∀ᵐ x ∂μ, ∃ k, x ∈ A k) {E : Set α} (he : MeasurableSet E) :
    μ E = ∑' k, μ (A k ∩ E) := by
  have h : E =ᵐ[μ] ⋃ k, A k ∩ E := by
    filter_upwards [hc] with f hf
    obtain ⟨k,hk⟩ := hf
    rw [mem_iUnion]
    exact ⟨fun g => ⟨k,hk,g⟩,fun ⟨_,_,g⟩ => g⟩
  exact (measure_congr h).trans (measure_iUnion (f := fun k => A k ∩ E)
    (fun _ _ h => (had h).mono inter_subset_left inter_subset_left)
    (fun k => (ha k).inter he))

private lemma countable_law (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (step : ℕ → ℝ≥0) (J : Ω → ℕ) (hj : Measurable J)
    (H : Set Ω) (hae : ∀ᵐ f ∂(P.prod P), f ∈ H)
    (ham : ∀ k, MeasurableSet {f : Ω | f ∈ H ∧ J f = k})
    (has : ∀ k, stopMap2 (step k) ⁻¹' {f : Ω | f ∈ H ∧ J f = k} = {f : Ω | f ∈ H ∧ J f = k}) :
    MeasurePreserving (fun a : Ω × Ω => paste (step (J a.1)) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  let μ := P.prod P
  let A (k : ℕ) := {f : Ω | f ∈ H ∧ J f = k}
  have had : Pairwise fun i j => Disjoint (A i) (A j) :=
    fun _ _ h => disjoint_left.mpr fun _ a b => h (a.2.symm.trans b.2)
  let G (a : Ω × Ω) := paste (step (J a.1)) a.1 a.2
  have hgm : Measurable G :=
    paste_meas (t := fun f => step (J f)) ((Measurable.of_discrete (f := step)).comp hj)
  refine ⟨hgm,?_⟩
  ext E he
  have hc : ∀ᵐ f ∂μ, ∃ k, f ∈ A k :=
    hae.mono fun f hf => ⟨J f,hf,rfl⟩
  let B (k : ℕ) : Set (Ω × Ω) := Prod.fst ⁻¹' A k
  have hbm (k : ℕ) : MeasurableSet (B k) := (ham k).preimage measurable_fst
  have hbd : Pairwise fun i j => Disjoint (B i) (B j) :=
    fun _ _ h => (had h).preimage _
  have hbc : ∀ᵐ a ∂(μ.prod μ), ∃ k, a ∈ B k := Measure.quasiMeasurePreserving_fst.ae hc
  change ((μ.prod μ).map G) E = μ E
  rw [Measure.map_apply hgm he]
  refine (partition_measure B hbm hbd hbc (he.preimage hgm)).trans
    (Eq.trans ?_ (partition_measure A ham had hc he).symm)
  apply tsum_congr
  intro k
  have hx : B k ∩ G ⁻¹' E = {a : Ω × Ω | a.1 ∈ A k ∧ paste (step k) a.1 a.2 ∈ E} := by
    ext a
    change (a.1 ∈ A k ∧ G a ∈ E) ↔ _
    by_cases h : a.1 ∈ A k
    · simp only [mem_ofPred_eq,G,h.2]
    · exact ⟨fun t => (h t.1).elim,fun t => (h t.1).elim⟩
  rw [hx]
  exact (deterministic_paste hB (step k) (ham k) he (has k)).symm

set_option maxHeartbeats 800000 in
private lemma rounded_law (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hk : IsClosed K) (hae : ∀ᵐ f ∂(P.prod P), f ∈ hits K z) (n : ℕ) :
    MeasurePreserving (fun a : Ω × Ω => paste (mesh n (idx n (first K z a.1))) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  exact countable_law hB (mesh n) (fun f => idx n (first K z f))
    ((idx_meas n).comp (first_meas hk z)) (hits K z) hae
    (fun k => (rounded_partition hk z n k).1) (fun k => (rounded_partition hk z n k).2)

set_option maxHeartbeats 800000 in
theorem first_law (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hk : IsClosed K) (hae : ∀ᵐ f ∂(P.prod P), f ∈ hits K z) :
    MeasurePreserving (fun a : Ω × Ω => paste (first K z a.1) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  let μ := P.prod P
  let G (n : ℕ) (a : Ω × Ω) := paste (mesh n (idx n (first K z a.1))) a.1 a.2
  let H (a : Ω × Ω) := paste (first K z a.1) a.1 a.2
  have hm : Measurable H := paste_meas (first_meas hk z)
  have hn (n : ℕ) : MeasurePreserving (G n) (μ.prod μ) μ := rounded_law hB hk hae n
  have ht : TendstoInDistribution G atTop H (fun _ => μ.prod μ) (μ.prod μ) := by
    refine tendstoInDistribution_of_ae_tendsto (fun i => (hn i).measurable.aemeasurable)
      hm.aemeasurable (Eventually.of_forall fun a => ?_)
    exact (paste_cont.tendsto (first K z a.1, a)).comp ((mesh_lim (first K z a.1)).prodMk_nhds
      (tendsto_const_nhds (x := a)))
  have hu : TendstoInDistribution G atTop id (fun _ => μ.prod μ) μ :=
    tendstoInDistribution_of_identDistrib 0
      (fun i => ⟨(hn 0).measurable.aemeasurable,(hn i).measurable.aemeasurable,
        (hn 0).map_eq.trans (hn i).map_eq.symm⟩)
      ⟨(hn 0).measurable.aemeasurable,measurable_id.aemeasurable,
        (hn 0).map_eq.trans Measure.map_id.symm⟩
  exact ⟨hm,(tendstoInDistribution_unique G ht hu).trans Measure.map_id⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
