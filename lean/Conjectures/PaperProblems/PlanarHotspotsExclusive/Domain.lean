import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Pointed convex domains and their contractions.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace PlanarHotspotsExclusiveProof

structure Domain where
  U : Set ℂ
  op : IsOpen U
  bd : Bornology.IsBounded U
  cv : Convex ℝ U
  p : ℂ
  mem : p ∈ U

namespace Domain

variable (D : Domain)

abbrev m : Measure ℂ := volume.restrict D.U

lemma ne : D.U.Nonempty := ⟨D.p, D.mem⟩

lemma nhds {x : ℂ} (hx : x ∈ D.U) : D.U ∈ 𝓝 x := D.op.mem_nhds hx

lemma ms : MeasurableSet D.U := D.op.measurableSet

lemma compact : IsCompact (closure D.U) := D.bd.isCompact_closure

lemma conn : IsSimplyConnected D.U := by
  let := D.cv.contractibleSpace D.ne
  exact inferInstanceAs (SimplyConnectedSpace D.U)

lemma proper : D.U ≠ univ := by
  intro h
  exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ D.bd)

lemma ae : ∀ᵐ x ∂D.m, x ∈ D.U := ae_restrict_mem D.ms

lemma ae_ne : ∀ᵐ x ∂D.m, x ≠ D.p := by
  apply ae_restrict_of_ae
  exact Measure.ae_ne _ _

lemma fin : IsFiniteMeasure D.m := isFiniteMeasure_restrict.mpr D.bd.measure_lt_top.ne

lemma area_pos : 0 < volume.real D.U :=
  ENNReal.toReal_pos (D.op.measure_pos volume D.ne).ne' D.bd.measure_lt_top.ne

lemma lp {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (h : ContinuousOn f (closure D.U)) {q : ENNReal} : MemLp f q D.m := by
  let := D.fin
  obtain ⟨C,hC⟩ := D.compact.exists_bound_of_continuousOn h
  apply MemLp.of_bound ((h.mono subset_closure).aestronglyMeasurable D.ms) C
  filter_upwards [D.ae] with x hx using hC x (subset_closure hx)

lemma int {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (h : ContinuousOn f (closure D.U)) : Integrable f D.m :=
  (h.integrableOn_compact D.compact).mono_set subset_closure

def shrink (t : ℝ) (x : ℂ) := D.p + t • (x - D.p)

lemma shrink_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : ℂ} (hx : x ∈ D.U) :
    D.shrink t x ∈ D.U := D.cv.add_smul_sub_mem D.mem hx ht

lemma shrink_mem_closure {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) {x : ℂ} (hx : x ∈ closure D.U) :
    D.shrink t x ∈ D.U := by
  have h := D.cv.combo_interior_closure_mem_interior
    (D.op.interior_eq.symm ▸ D.mem : D.p ∈ interior D.U) hx (sub_pos.mpr ht.2) ht.1
    (sub_add_cancel 1 t)
  rw [D.op.interior_eq] at h
  convert h using 1
  unfold shrink
  module

lemma shrink_deriv (t : ℝ) (x : ℂ) : HasDerivAt (D.shrink t) (t:ℂ) x := by
  unfold shrink
  simp only [Complex.real_smul]
  simpa using (((hasDerivAt_id' x).sub_const D.p).const_mul (t:ℂ)).const_add D.p

lemma shrink_diff (t : ℝ) : Differentiable ℂ (D.shrink t) :=
  fun x => (D.shrink_deriv t x).differentiableAt

lemma shrink_cont (t : ℝ) : Continuous (D.shrink t) := (D.shrink_diff t).continuous

lemma shrink_tendsto (x : ℂ) : Tendsto (fun t => D.shrink t x) (𝓝[<] (1 : ℝ)) (𝓝 x) := by
  have h : Continuous (fun t => D.shrink t x) := by unfold shrink; fun_prop
  simpa [shrink] using (h.tendsto 1).mono_left nhdsWithin_le_nhds

lemma shrink_p (t : ℝ) : D.shrink t D.p = D.p := by simp [shrink]

end Domain
end PlanarHotspotsExclusiveProof
end
