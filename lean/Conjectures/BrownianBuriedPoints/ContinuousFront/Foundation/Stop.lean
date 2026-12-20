import Conjectures.BrownianBuriedPoints.FiniteContact.Stop

/-
SPDX-License-Identifier: Apache-2.0
Generalizes the Goldbach community FiniteContact.Stop rounding proof.
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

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

def Past (σ : Ω → ℝ) (B : Set Ω) : Prop :=
  (∀ f, 0 ≤ σ f) ∧ MeasurableSet B ∧ ∀ t : ℝ, 0 ≤ t →
    MeasurableSet {f | σ f ≤ t} ∧ ∀ f g : Ω, EqOn (X f) (X g) (Icc 0 t) →
      σ f ≤ t → σ g ≤ t ∧ (f ∈ B ↔ g ∈ B)

variable {σ : Ω → ℝ} {B : Set Ω}

lemma Past.meas (h : Past σ B) : Measurable σ := by
  refine measurable_of_Iic fun t => ?_
  rcases le_or_gt 0 t with ht|ht
  · exact (h.2.2 t ht).1
  rw [show σ ⁻¹' Iic t = ∅ from eq_empty_of_forall_notMem fun f hf =>
    ht.not_ge ((h.1 f).trans hf)]
  exact MeasurableSet.empty

def epoch (σ : Ω → ℝ) (f : Ω) := (σ f).toNNReal

lemma Past.coe (h : Past σ B) (f : Ω) : (epoch σ f : ℝ) = σ f :=
  Real.coe_toNNReal _ (h.1 f)

lemma Past.same (h : Past σ B) {f g : Ω} (he : EqOn (X f) (X g) (Icc 0 (σ f))) :
    σ g = σ f ∧ (f ∈ B ↔ g ∈ B) := by
  obtain ⟨hl,hb⟩ := (h.2.2 _ (h.1 f)).2 f g he le_rfl
  exact ⟨le_antisymm hl ((h.2.2 _ (h.1 g)).2 g f
    (he.symm.mono (Icc_subset_Icc_right hl)) le_rfl).1,hb⟩

lemma Past.stopped (h : Past σ B) (t : ℝ≥0) :
    stopMap2 t ⁻¹' {f | epoch σ f ≤ t} = {f | epoch σ f ≤ t} := by
  ext f
  have he : EqOn (X (stopMap2 t f)) (X f) (Icc 0 t) :=
    fun _ hu => X_stopMap2_of_le t f hu.2
  simp only [mem_preimage,mem_ofPred_eq,epoch,Real.toNNReal_le_iff_le_coe]
  exact ⟨fun a => ((h.2.2 _ t.2).2 _ _ he a).1,fun a =>
    ((h.2.2 _ t.2).2 _ _ he.symm a).1⟩

private lemma rounded (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (h : Past σ B) (n : ℕ) :
    MeasurePreserving (fun a : Ω × Ω => paste (mesh n (idx n (epoch σ a.1))) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  have hm : Measurable (epoch σ) := h.meas.real_toNNReal
  have hj := (idx_meas n).comp hm
  refine countable_law hB (mesh n) (fun f => idx n (epoch σ f)) hj univ
    (Eventually.of_forall mem_univ) (fun k => MeasurableSet.univ.inter
      (measurableSet_eq_fun hj measurable_const)) ?_
  intro k
  let A (j : ℕ) := {f | epoch σ f ≤ mesh n j}
  have he (j) (hj' : j ≤ k) : stopMap2 (mesh n k) ⁻¹' A j = A j := by
    have hle : mesh n j ≤ mesh n k := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hj') zero_le
    ext f
    have eq : EqOn (X (stopMap2 (mesh n k) f)) (X f) (Icc 0 (mesh n j)) :=
      fun _ hu => X_stopMap2_of_le _ _ (hu.2.trans (NNReal.coe_le_coe.mpr hle))
    simp only [mem_preimage,A,mem_ofPred_eq,epoch,Real.toNNReal_le_iff_le_coe]
    exact ⟨fun a => ((h.2.2 _ (mesh n j).2).2 _ _ eq a).1,fun a =>
      ((h.2.2 _ (mesh n j).2).2 _ _ eq.symm a).1⟩
  have heq : {f | f ∈ (univ : Set Ω) ∧ idx n (epoch σ f) = k} =
      A k \ ⋃ j < k, A j := by
    ext f
    simp only [mem_univ,true_and,A,mem_ofPred_eq,Set.mem_sdiff,mem_iUnion,← idx_mesh]
    exact ⟨fun e => ⟨e.le,fun ⟨_,a,b⟩ => by omega⟩,fun ⟨a,b⟩ =>
      le_antisymm a (le_of_not_gt fun e => b ⟨_,e,le_rfl⟩)⟩
  rw [heq,preimage_sdiff,he _ le_rfl,preimage_iUnion]
  apply congrArg (fun U => A k \ U)
  apply iUnion_congr
  intro j
  rw [preimage_iUnion]
  exact iUnion_congr fun hj' => he _ (le_of_lt hj')

theorem Past.law (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (h : Past σ B) :
    MeasurePreserving (fun a : Ω × Ω => paste (epoch σ a.1) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  let μ := P.prod P
  let G (n : ℕ) (a : Ω × Ω) := paste (mesh n (idx n (epoch σ a.1))) a.1 a.2
  let H (a : Ω × Ω) := paste (epoch σ a.1) a.1 a.2
  have hm : Measurable H := paste_meas h.meas.real_toNNReal
  have hn (n : ℕ) : MeasurePreserving (G n) (μ.prod μ) μ := rounded hB h n
  have ht : TendstoInDistribution G atTop H (fun _ => μ.prod μ) (μ.prod μ) := by
    refine tendstoInDistribution_of_ae_tendsto (fun i => (hn i).measurable.aemeasurable)
      hm.aemeasurable (Eventually.of_forall fun a => ?_)
    exact (paste_cont.tendsto (epoch σ a.1, a)).comp ((mesh_lim (epoch σ a.1)).prodMk_nhds
      (tendsto_const_nhds (x := a)))
  have hu : TendstoInDistribution G atTop id (fun _ => μ.prod μ) μ :=
    tendstoInDistribution_of_identDistrib 0
      (fun i => ⟨(hn 0).measurable.aemeasurable,(hn i).measurable.aemeasurable,
        (hn 0).map_eq.trans (hn i).map_eq.symm⟩)
      ⟨(hn 0).measurable.aemeasurable,measurable_id.aemeasurable,
        (hn 0).map_eq.trans Measure.map_id.symm⟩
  exact ⟨hm,(tendstoInDistribution_unique G ht hu).trans Measure.map_id⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
