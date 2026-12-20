import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.Prokhorov
import Conjectures.BenGreen.BinaryStepCount.Pack002
import Conjectures.BenGreen.BinaryStepCount.Pack049

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/AtomFreeGrid.lean
section
namespace Green17.AtomFreeGrid
open Set MeasureTheory
open scoped ENNReal

theorem countable_atoms (μ : Measure ℝ) [SFinite μ] :
    Set.Countable {x : ℝ | 0 < μ {x}} :=
  Measure.countable_meas_pos_of_disjoint_iUnion
    (As := fun x : ℝ => {x}) (fun _ => measurableSet_singleton _)
    (fun _ _ h => Set.disjoint_singleton.mpr h)

theorem exists_offset_avoiding (q : ℝ) (hq : 0 < q) (A : Set ℝ) (hA : A.Countable) :
    ∃ o ∈ Ioo (0 : ℝ) q, ∀ k : ℤ, o + (k : ℝ)*q ∉ A := by
  let bad := (fun x : ℝ × ℤ => x.1-(x.2 : ℝ)*q) '' (A ×ˢ (univ : Set ℤ))
  have hb : bad.Countable := (hA.prod (Set.to_countable _)).image _
  have hn : ¬ Ioo (0 : ℝ) q ⊆ bad := by
    intro hsub
    have hzero : volume (Ioo (0 : ℝ) q) = 0 :=
      (hb.mono hsub).measure_zero _
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at hzero
    exact (not_le_of_gt hq) hzero
  obtain ⟨o,ho,hn⟩ := Set.not_subset.mp hn
  refine ⟨o,ho,fun k hk => hn ?_⟩
  exact ⟨(o+(k : ℝ)*q,k),⟨hk,Set.mem_univ _⟩,by simp⟩

 
theorem exists_atom_free_offset {L : Type*} [Countable L]
    (μ : L → Measure ℝ) [∀ l, SFinite (μ l)]
    (q : ℝ) (hq : 0 < q) :
    ∃ o ∈ Ioo (0 : ℝ) q, ∀ (l : L) (k : ℤ), μ l {o+(k : ℝ)*q} = 0 := by
  let A := ⋃ l, {x : ℝ | 0 < μ l {x}}
  have hA : A.Countable := Set.countable_iUnion (fun l => countable_atoms (μ l))
  obtain ⟨o,ho,hgood⟩ := exists_offset_avoiding q hq A hA
  refine ⟨o,ho,fun l k => ?_⟩
  by_contra hn
  exact hgood k (Set.mem_iUnion.mpr ⟨l,pos_iff_ne_zero.mpr hn⟩)

 
theorem exists_atom_free_threshold {L : Type*} [Countable L]
    (μ : L → Measure ℝ) [∀ l, SFinite (μ l)]
    (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ l : L, μ l {t} = 0 := by
  let A := ⋃ l, {x : ℝ | 0 < μ l {x}}
  have hA : A.Countable := Set.countable_iUnion (fun l => countable_atoms (μ l))
  have hn : ¬ Ioo a b ⊆ A := by
    intro hsub
    have hzero : volume (Ioo a b) = 0 := (hA.mono hsub).measure_zero _
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    linarith
  obtain ⟨t,ht,htA⟩ := Set.not_subset.mp hn
  refine ⟨t,ht,fun l => ?_⟩
  by_contra h
  exact htA (Set.mem_iUnion.mpr ⟨l,pos_iff_ne_zero.mpr h⟩)

 
theorem shifted_floor_locally_constant (o q x : ℝ) (hq : 0 < q)
    (hx : ∀ k : ℤ, x ≠ o+(k : ℝ)*q) :
    ∃ e > 0, ∀ y : ℝ, |y-x| < e → ⌊(y-o)/q⌋ = ⌊(x-o)/q⌋ := by
  let k : ℤ := ⌊(x-o)/q⌋
  have h₀ : o+(k : ℝ)*q < x := by
    have hle := (le_div_iff₀ hq).mp (Int.floor_le ((x-o)/q))
    exact lt_of_le_of_ne (by linarith) (Ne.symm (hx k))
  have h₁ : x < o+((k : ℝ)+1)*q := by
    have hlt := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one ((x-o)/q))
    exact (sub_lt_iff_lt_add').mp hlt
  let e := min (x-(o+(k : ℝ)*q)) (o+((k : ℝ)+1)*q-x)
  have he : 0 < e := lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁)
  refine ⟨e,he,fun y h => ?_⟩
  have h' := abs_lt.mp h
  have hL : e ≤ x-(o+(k : ℝ)*q) := min_le_left _ _
  have hR : e ≤ o+((k : ℝ)+1)*q-x := min_le_right _ _
  change ⌊(y-o)/q⌋ = k
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hq).mpr (by linarith),
    (div_lt_iff₀ hq).mpr (by linarith)⟩

end Green17.AtomFreeGrid
end

-- Green17/GridCellConvergence.lean
section
namespace Green17.AtomFreeGrid
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

def axisCell (o q : ℝ) (k : ℤ) : Set ℝ :=
  Ico (o+(k : ℝ)*q) (o+((k : ℝ)+1)*q)

 
noncomputable def clippedComplexCell (M o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) : Set ℂ :=
  match j with
  | none => (fun z : ℂ => ‖z‖) ⁻¹' Ioi M
  | some (k,l) => ((fun z : ℂ => ‖z‖) ⁻¹' Iic M) ∩
      (Complex.re ⁻¹' axisCell o₁ q k ∩ Complex.im ⁻¹' axisCell o₂ q l)

theorem null_frontier_inter (μ : Measure Ω) {s t : Set Ω}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s∩t)) = 0 :=
  measure_mono_null (frontier_inter_subset s t) (measure_union_null
    (measure_mono_null inter_subset_left hs) (measure_mono_null inter_subset_right ht))

theorem null_frontier_axis {g : Ω → ℝ} (hg : Continuous g) (μ : Measure Ω)
    (o q : ℝ) (hq : 0 < q) (k : ℤ)
    (h : ∀ k : ℤ, μ (g ⁻¹' {o+(k : ℝ)*q}) = 0) :
    μ (frontier (g ⁻¹' axisCell o q k)) = 0 := by
  apply measure_mono_null (hg.frontier_preimage_subset _)
  rw [axisCell,frontier_Ico (by linarith : o+(k : ℝ)*q < o+((k : ℝ)+1)*q)]
  change μ (g ⁻¹' ({o+(k : ℝ)*q} ∪ {o+((k : ℝ)+1)*q})) = 0
  rw [preimage_union]
  exact measure_union_null (h k) (by simpa only [Int.cast_add,Int.cast_one] using h (k+1))

theorem clippedComplexCell_null_frontier {g : Ω → ℂ} (hg : Continuous g) (μ : Measure Ω)
    (M o₁ o₂ q : ℝ) (hq : 0 < q)
    (hn : μ ((fun x => ‖g x‖) ⁻¹' {M}) = 0)
    (hr : ∀ k : ℤ, μ ((Complex.re ∘ g) ⁻¹' {o₁+(k : ℝ)*q}) = 0)
    (hi : ∀ k : ℤ, μ ((Complex.im ∘ g) ⁻¹' {o₂+(k : ℝ)*q}) = 0)
    (j : Option (ℤ × ℤ)) :
    μ (frontier (g ⁻¹' clippedComplexCell M o₁ o₂ q j)) = 0 := by
  have hnorm : μ (frontier ((fun x => ‖g x‖) ⁻¹' Iic M)) = 0 :=
    measure_mono_null ((hg.norm.frontier_preimage_subset _).trans
      (preimage_mono (frontier_Iic_subset _))) hn
  cases j with
  | none =>
    change μ (frontier ((fun x => ‖g x‖) ⁻¹' Ioi M)) = 0
    rw [← compl_Iic,preimage_compl,frontier_compl]
    exact hnorm
  | some kl =>
    rcases kl with ⟨k,l⟩
    exact null_frontier_inter μ hnorm (null_frontier_inter μ
      (null_frontier_axis (Complex.continuous_re.comp hg) μ o₁ q hq k hr)
      (null_frontier_axis (Complex.continuous_im.comp hg) μ o₂ q hq l hi))

 
theorem null_frontier_finset_inter {K : Type*} (μ : Measure Ω)
    (s : Finset K) (F : K → Set Ω)
    (h : ∀ k ∈ s, μ (frontier (F k)) = 0) :
    μ (frontier (⋂ k ∈ s, F k)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biInter_insert]
    exact null_frontier_inter μ (h k (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

 
theorem tendsto_clipped_table_entry {K ι : Type*} [Fintype K] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω}
    (hμ : Tendsto μs l (𝓝 μ))
    (g : K → Ω → ℂ) (hg : ∀ k, Continuous (g k)) (M o₁ o₂ q : K → ℝ)
    (hq : ∀ k, 0 < q k)
    (hn : ∀ k, (μ : Measure Ω) ((fun x => ‖g k x‖) ⁻¹' {M k}) = 0)
    (hr : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.re ∘ g k) ⁻¹' {o₁ k+(j : ℝ)*q k}) = 0)
    (hi : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.im ∘ g k) ⁻¹' {o₂ k+(j : ℝ)*q k}) = 0)
    (b : K → Option (ℤ × ℤ)) :
    let E : Set Ω := ⋂ k, g k ⁻¹' clippedComplexCell (M k) (o₁ k) (o₂ k) (q k) (b k)
    Tendsto (fun i => (μs i : Measure Ω) E) l (𝓝 ((μ : Measure Ω) E)) := by
  dsimp only
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
  simpa only [Finset.mem_univ, iInter_true] using
    (null_frontier_finset_inter (μ : Measure Ω) (Finset.univ : Finset K) _ (fun k _ =>
    clippedComplexCell_null_frontier (hg k) _ _ _ _ _ (hq k) (hn k) (hr k) (hi k) (b k)))

theorem axisCell_mem_iff {o q x : ℝ} (hq : 0 < q) (k : ℤ) :
    x ∈ axisCell o q k ↔ ⌊(x-o)/q⌋ = k := by
  rw [Int.floor_eq_iff,le_div_iff₀ hq,div_lt_iff₀ hq]
  change (_ ≤ x ∧ x < _) ↔ _
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

 
theorem clippedComplexCell_eq_fiber (M o₁ o₂ q : ℝ) (hq : 0 < q) (j : Option (ℤ × ℤ)) :
    clippedComplexCell M o₁ o₂ q j = {z |
      CharacteristicQuantization.shiftedLabel M o₁ o₂ q z = j} := by
  ext z
  cases j with
  | none =>
    by_cases hz : ‖z‖ ≤ M <;> simp [clippedComplexCell,CharacteristicQuantization.shiftedLabel,hz,
      not_lt_of_ge]
  | some kl =>
    rcases kl with ⟨k,l⟩
    by_cases hz : ‖z‖ ≤ M <;>
      simp [clippedComplexCell,CharacteristicQuantization.shiftedLabel,CharacteristicQuantization.shiftedBin,
        hz,axisCell_mem_iff hq,Prod.ext_iff]

 
theorem exists_clipped_grid_parameters [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {g : Ω → ℂ} (hg : Continuous g) (M₀ M₁ q : ℝ) (hM : M₀ < M₁) (hq : 0 < q) :
    ∃ M ∈ Ioo M₀ M₁, ∃ o₁ ∈ Ioo (0 : ℝ) q, ∃ o₂ ∈ Ioo (0 : ℝ) q,
      (μ : Measure Ω) ((fun x => ‖g x‖) ⁻¹' {M}) = 0 ∧
      (∀ j : ℤ, (μ : Measure Ω) ((Complex.re ∘ g) ⁻¹' {o₁+(j : ℝ)*q}) = 0) ∧
      (∀ j : ℤ, (μ : Measure Ω) ((Complex.im ∘ g) ⁻¹' {o₂+(j : ℝ)*q}) = 0) := by
  let m : Measure Ω := μ
  let ν₀ : Measure ℝ := m.map (fun x => ‖g x‖)
  let ν₁ : Measure ℝ := m.map (Complex.re ∘ g)
  let ν₂ : Measure ℝ := m.map (Complex.im ∘ g)
  have : IsFiniteMeasure ν₀ := by dsimp [ν₀]; infer_instance
  have : IsFiniteMeasure ν₁ := by dsimp [ν₁]; infer_instance
  have : IsFiniteMeasure ν₂ := by dsimp [ν₂]; infer_instance
  obtain ⟨M,hM',hn⟩ := exists_atom_free_threshold (fun _ : Unit => ν₀) M₀ M₁ hM
  obtain ⟨o₁,ho₁,hr⟩ := exists_atom_free_offset (fun _ : Unit => ν₁) q hq
  obtain ⟨o₂,ho₂,hi⟩ := exists_atom_free_offset (fun _ : Unit => ν₂) q hq
  refine ⟨M,hM',o₁,ho₁,o₂,ho₂,?_,?_,?_⟩
  · have H := hn ()
    rw [show ν₀ = m.map (fun x => ‖g x‖) from rfl,
      Measure.map_apply hg.norm.measurable (measurableSet_singleton _)] at H
    exact H
  · intro j
    have H := hr () j
    rw [show ν₁ = m.map (Complex.re ∘ g) from rfl,
      Measure.map_apply (Complex.continuous_re.comp hg).measurable (measurableSet_singleton _)] at H
    exact H
  · intro j
    have H := hi () j
    rw [show ν₂ = m.map (Complex.im ∘ g) from rfl,
      Measure.map_apply (Complex.continuous_im.comp hg).measurable (measurableSet_singleton _)] at H
    exact H

 
theorem tendsto_finiteGrid_table_entry {K ι : Type*} [Fintype K] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {l : Filter ι} {μ : ProbabilityMeasure Ω}
    {μs : ι → ProbabilityMeasure Ω} (hμ : Tendsto μs l (𝓝 μ))
    (g : K → Ω → ℂ) (hg : ∀ k, Continuous (g k)) (M o₁ o₂ q : K → ℝ)
    (hq : ∀ k, 0 < q k)
    (hn : ∀ k, (μ : Measure Ω) ((fun x => ‖g k x‖) ⁻¹' {M k}) = 0)
    (hr : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.re ∘ g k) ⁻¹' {o₁ k+(j : ℝ)*q k}) = 0)
    (hi : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.im ∘ g k) ⁻¹' {o₂ k+(j : ℝ)*q k}) = 0)
    (b : (k : K) → Option ↥(CharacteristicQuantization.shiftedBins (M k) (o₁ k) (o₂ k) (q k))) :
    let E : Set Ω := {x | ∀ k, CharacteristicQuantization.shiftedFiniteLabel
      (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k}
    Tendsto (fun i => (μs i : Measure Ω) E) l (𝓝 ((μ : Measure Ω) E)) := by
  dsimp only
  have he : {x | ∀ k, CharacteristicQuantization.shiftedFiniteLabel
      (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k} =
      ⋂ k, g k ⁻¹' clippedComplexCell (M k) (o₁ k) (o₂ k) (q k) ((b k).map Subtype.val) := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
    apply forall_congr'
    intro k
    rw [clippedComplexCell_eq_fiber _ _ _ _ (hq k)]
    change _ ↔ CharacteristicQuantization.shiftedLabel _ _ _ _ _ = _
    rw [← CharacteristicQuantization.shiftedFiniteLabel_val _ _ _ _ (hq k)]
    exact (Option.map_injective Subtype.val_injective).eq_iff.symm
  rw [he]
  exact tendsto_clipped_table_entry hμ g hg M o₁ o₂ q hq hn hr hi (fun k => (b k).map Subtype.val)

end Green17.AtomFreeGrid
end

-- Green17/MarkedGridConvergence.lean
section
open scoped Topology ENNReal BigOperators
namespace Green17.AtomFreeGrid
open Filter Set MeasureTheory
open CharacteristicQuantization CharacteristicRefinement FiniteFactorEnergy

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

 
theorem finiteGrid_table_null_frontier {K : Type*} [Fintype K] (μ : Measure Ω)
    (g : K → Ω → ℂ) (hg : ∀ k, Continuous (g k)) (M o₁ o₂ q : K → ℝ)
    (hq : ∀ k, 0 < q k)
    (hn : ∀ k, μ ((fun x => ‖g k x‖) ⁻¹' {M k}) = 0)
    (hr : ∀ k (j : ℤ), μ ((Complex.re ∘ g k) ⁻¹' {o₁ k+(j : ℝ)*q k}) = 0)
    (hi : ∀ k (j : ℤ), μ ((Complex.im ∘ g k) ⁻¹' {o₂ k+(j : ℝ)*q k}) = 0)
    (b : (k : K) → Option ↥(shiftedBins (M k) (o₁ k) (o₂ k) (q k))) :
    μ (frontier {x | ∀ k, shiftedFiniteLabel (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k}) = 0 := by
  have he : {x | ∀ k, shiftedFiniteLabel (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k} =
      ⋂ k, g k ⁻¹' clippedComplexCell (M k) (o₁ k) (o₂ k) (q k) ((b k).map Subtype.val) := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
    apply forall_congr'
    intro k
    rw [clippedComplexCell_eq_fiber _ _ _ _ (hq k)]
    change _ ↔ shiftedLabel _ _ _ _ _ = _
    rw [← shiftedFiniteLabel_val _ _ _ _ (hq k)]
    exact (Option.map_injective Subtype.val_injective).eq_iff.symm
  rw [he]
  simpa only [Finset.mem_univ,iInter_true] using
    (null_frontier_finset_inter μ (Finset.univ : Finset K) _ (fun k _ =>
      clippedComplexCell_null_frontier (hg k) μ _ _ _ _ (hq k) (hn k) (hr k) (hi k) ((b k).map Subtype.val)))

 
theorem tendsto_mass_and_marked_mass {ι : Type*} [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω}
    (hμ : Tendsto μs l (𝓝 μ)) (old E mark : Set Ω)
    (hold : (μ : Measure Ω) (frontier old) = 0) (hE : (μ : Measure Ω) (frontier E) = 0)
    (hmark : IsClopen mark) :
    Tendsto (fun i => ((μs i : Measure Ω) (old∩E)).toReal) l
      (𝓝 (((μ : Measure Ω) (old∩E)).toReal)) ∧
    Tendsto (fun i => ((μs i : Measure Ω) (old∩E∩mark)).toReal) l
      (𝓝 (((μ : Measure Ω) (old∩E∩mark)).toReal)) := by
  have H := null_frontier_inter (μ : Measure Ω) hold hE
  have Hmark : (μ : Measure Ω) (frontier mark) = 0 := by simp [hmark.frontier_eq]
  constructor
  · exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Ω) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ H)
  · exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Ω) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
        (null_frontier_inter (μ : Measure Ω) H Hmark))

 
theorem cellMoment_eq_marked_cellMass {X Y : Type*} [Fintype X]
    (w : X → ℝ) (a : X → Y) (b : X → Bool) (y : Y) :
    cellMoment w (fun x => if b x then 1 else 0) a y =
      cellMass w (fun x => (a x,b x)) (y,true) := by
  classical
  unfold cellMoment cellMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a x = y <;> cases hb : b x <;> simp [h,hb]

end Green17.AtomFreeGrid
end

-- Green17/CharacteristicWitnessLaw.lean
section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory FiniteFactorEnergy CharacteristicQuantization AtomFreeGrid
open Classical

noncomputable def empiricalProbability {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z) :
    ProbabilityMeasure Z :=
  ⟨∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x), by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), h1, ENNReal.ofReal_one]⟩

theorem empiricalProbability_apply {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    (empiricalProbability w hw h1 F : Measure Z) s =
      ENNReal.ofReal (∑ x, if F x ∈ s then w x else 0) := by
  change (∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x)) s = _
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : F x ∈ s <;>
      simp [Measure.smul_apply,Measure.dirac_apply',hs,Set.indicator,h]
  · intro x _
    split <;> simp [hw]

theorem empiricalProbability_toReal {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    ((empiricalProbability w hw h1 F : Measure Z) s).toReal =
      ∑ x, if F x ∈ s then w x else 0 := by
  rw [empiricalProbability_apply _ _ _ _ hs, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]

 
theorem exists_marked_witness_law {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Ultrafilter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (hV : ∀ i, CharacteristicQuantization.energy (w i) (V i) ≤ 1) :
    ∃ μ : ProbabilityMeasure (Y × Bool × ℂ),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (a i x,mark i x,V i x))) (U : Filter ι) (𝓝 μ) := by
  let Z := Y × Bool × ℂ
  let F (i : ι) (x : X i) : Z := (a i x,mark i x,V i x)
  let P (i : ι) := empiricalProbability (w i) (hw i) (hw1 i) (F i)
  have H : IsTightMeasureSet {x : Measure Z | ∃ μ ∈ Set.range P, (μ : Measure Z) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅,isCompact_empty,fun μ _ => htop ▸ le_top⟩
    have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    let R := Real.sqrt (1/ε.toReal)
    have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
    have hR2 : R^2 = 1/ε.toReal := Real.sq_sqrt (by positivity)
    let K : Set Z := (Set.univ : Set Y) ×ˢ ((Set.univ : Set Bool) ×ˢ Metric.closedBall (0 : ℂ) R)
    have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))
    refine ⟨K,hK,?_⟩
    rintro μ ⟨μ',⟨i,rfl⟩,rfl⟩
    rw [empiricalProbability_apply _ _ _ _ hK.isClosed.measurableSet.compl,← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ x, (w i x * ‖V i x‖^2)/(R^2) := by
        apply Finset.sum_le_sum
        intro x _
        have hmem : F i x ∈ K ↔ ‖V i x‖ ≤ R := by
          change (a i x,(mark i x,V i x)) ∈
            (Set.univ : Set Y) ×ˢ ((Set.univ : Set Bool) ×ˢ Metric.closedBall (0 : ℂ) R) ↔ _
          rw [Set.mem_prod,Set.mem_prod]
          simp only [Set.mem_univ,true_and,Metric.mem_closedBall,dist_zero_right]
        by_cases hx : R < ‖V i x‖
        · have hx' : F i x ∈ Kᶜ := by rw [Set.mem_compl_iff,hmem]; exact not_le.mpr hx
          rw [ite_eq_left hx',le_div_iff₀ (sq_pos_of_pos hR)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le 2) (hw i x)
        · have hx' : F i x ∉ Kᶜ := by rw [Set.mem_compl_iff,not_not,hmem]; exact le_of_not_gt hx
          rw [ite_eq_right hx']
          exact div_nonneg (mul_nonneg (hw i x) (sq_nonneg _)) (sq_nonneg _)
      _ = CharacteristicQuantization.energy (w i) (V i)/(R^2) := by
        rw [CharacteristicQuantization.energy, Finset.sum_div]
      _ ≤ 1/(R^2) := div_le_div_of_nonneg_right (hV i) (sq_nonneg _)
      _ = ε.toReal := by rw [hR2,one_div,one_div,inv_inv]
  have hcompact : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet H
  obtain ⟨μ,_,hμ⟩ := hcompact.ultrafilter_le_nhds' (U.map P) (Ultrafilter.mem_map.mpr
    (Filter.Eventually.of_forall (fun i => subset_closure (Set.mem_range_self i))))
  rw [Ultrafilter.coe_map] at hμ
  exact ⟨μ,hμ⟩

 
theorem exists_eventual_marked_witness_law {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Ultrafilter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (hV : ∀ᶠ i in (U : Filter ι), CharacteristicQuantization.energy (w i) (V i) ≤ 1) :
    ∃ μ : ProbabilityMeasure (Y × Bool × ℂ),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (a i x,mark i x,V i x))) (U : Filter ι) (𝓝 μ) := by
  let W (i : ι) (x : X i) := if CharacteristicQuantization.energy (w i) (V i) ≤ 1 then V i x else 0
  have hW (i : ι) : CharacteristicQuantization.energy (w i) (W i) ≤ 1 := by
    by_cases h : CharacteristicQuantization.energy (w i) (V i) ≤ 1
    · simp [W,h]
    · have hWzero : W i = fun _ => 0 := by funext x; simp [W,h]
      rw [hWzero]
      simp [CharacteristicQuantization.energy]
  obtain ⟨μ,hμ⟩ := exists_marked_witness_law U w hw hw1 a mark W hW
  refine ⟨μ,hμ.congr' ?_⟩
  filter_upwards [hV] with i hi
  simp [W,hi]

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicWitnessTables.lean
section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory FiniteFactorEnergy CharacteristicQuantization AtomFreeGrid
open Classical

theorem clippedComplexCell_measurable (M o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) :
    MeasurableSet (clippedComplexCell M o₁ o₂ q j) := by
  cases j with
  | none => exact measurableSet_Ioi.preimage continuous_norm.measurable
  | some kl =>
    rcases kl with ⟨k,l⟩
    exact (measurableSet_Iic.preimage continuous_norm.measurable).inter
      ((measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
        (measurableSet_Ico.preimage Complex.continuous_im.measurable))

theorem shiftedFiniteLabel_fiber {M o₁ o₂ q : ℝ} (hq : 0 < q)
    (j : Option ↥(shiftedBins M o₁ o₂ q)) :
    {z | shiftedFiniteLabel M o₁ o₂ q hq z = j} =
      clippedComplexCell M o₁ o₂ q (j.map Subtype.val) := by
  ext z
  rw [clippedComplexCell_eq_fiber _ _ _ _ hq]
  change shiftedFiniteLabel M o₁ o₂ q hq z = j ↔ shiftedLabel M o₁ o₂ q z = _
  rw [← shiftedFiniteLabel_val _ _ _ _ hq]
  exact (Option.map_injective Subtype.val_injective).eq_iff.symm

 
noncomputable def tableLimit_of_marked_empirical {ι Z B : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [HasOuterApproxClosed Z]
    {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (F : ∀ i, X i → Z) (A : Z → B) (mark : Z → Bool) (hmark : Continuous mark)
    (μ : ProbabilityMeasure Z)
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (F i)) l (𝓝 μ))
    (hB : ∀ b, MeasurableSet {z | A z = b})
    (hb : ∀ b, (μ : Measure Z) (frontier {z | A z = b}) = 0) :
    TableLimit l w (fun i x => if mark (F i x) then 1 else 0) (fun i x => A (F i x)) where
  masses b := ((μ : Measure Z) {z | A z = b}).toReal
  moments b := ((μ : Measure Z) ({z | A z = b} ∩ {z | mark z = true})).toReal
  mass_tendsto b := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (hb b)
    have HT := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Z) _)).comp H
    have he (i : ι) : ((empiricalProbability (w i) (hw i) (hw1 i) (F i) : Measure Z)
        {z | A z = b}).toReal = cellMass (w i) (fun x => A (F i x)) b :=
      empiricalProbability_toReal _ _ _ _ (hB b)
    exact HT.congr' (.of_forall he)
  moment_tendsto b := by
    have hmc : IsClopen {z | mark z = true} := by
      exact (isClopen_discrete ({true} : Set Bool)).preimage hmark
    have Hmark : (μ : Measure Z) (frontier {z | mark z = true}) = 0 := by
      rw [hmc.frontier_eq,measure_empty]
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
      (null_frontier_inter (μ : Measure Z) (hb b) Hmark)
    have HT := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Z) _)).comp H
    have he (i : ι) : ((empiricalProbability (w i) (hw i) (hw1 i) (F i) : Measure Z)
        ({z | A z = b} ∩ {z | mark z = true})).toReal =
        cellMoment (w i) (fun x => if mark (F i x) then 1 else 0) (fun x => A (F i x)) b := by
      rw [empiricalProbability_toReal _ _ _ _ ((hB b).inter hmc.isClosed.measurableSet),
        cellMoment_eq_marked_cellMass]
      unfold cellMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h₁ : A (F i x) = b <;> cases h₂ : mark (F i x) <;> simp [h₁,h₂]
    exact HT.congr' (.of_forall he)

theorem empiricalProbability_map {X Z T : Type*} [Fintype X] [MeasurableSpace Z]
    [MeasurableSpace T] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (V : X → Z) (g : Z → T) (hg : Measurable g) :
    (empiricalProbability w hw hw1 V).map g = empiricalProbability w hw hw1 (g ∘ V) := by
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  change (Measure.map g (empiricalProbability w hw hw1 V : Measure Z)) s =
    (empiricalProbability w hw hw1 (g ∘ V) : Measure T) s
  rw [Measure.map_apply hg hs]
  exact (empiricalProbability_apply w hw hw1 V (hg hs)).trans
    (empiricalProbability_apply w hw hw1 (g ∘ V) hs).symm

 
structure WitnessGridBoundary (μ : Measure ℂ) (M o₁ o₂ q : ℝ) : Prop where
  norm_null : μ ((fun z : ℂ => ‖z‖) ⁻¹' {M}) = 0
  re_null : ∀ j : ℤ, μ (Complex.re ⁻¹' {o₁+(j : ℝ)*q}) = 0
  im_null : ∀ j : ℤ, μ (Complex.im ⁻¹' {o₂+(j : ℝ)*q}) = 0

 
def WitnessGridLimit {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (V : ∀ i, X i → ℂ) (M o₁ o₂ q : ℝ) : Prop :=
  ∃ ζ : ProbabilityMeasure ℂ,
    Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (V i)) l (𝓝 ζ) ∧
    WitnessGridBoundary (ζ : Measure ℂ) M o₁ o₂ q

 
theorem exists_compatible_shifted_tables {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (μ : ProbabilityMeasure (Y × Bool × ℂ))
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
      (fun x => (a i x,mark i x,V i x))) l (𝓝 μ))
    (M₀ M₁ q : ℝ) (hM : M₀ < M₁) (hq : 0 < q) :
    ∃ M ∈ Ioo M₀ M₁, ∃ o₁ ∈ Ioo (0 : ℝ) q, ∃ o₂ ∈ Ioo (0 : ℝ) q,
      WitnessGridLimit (l := l) w hw hw1 V M o₁ o₂ q ∧
      Nonempty (TableLimit l w (fun i x => if mark i x then 1 else 0) a) ∧
      Nonempty (TableLimit l w (fun i x => if mark i x then 1 else 0)
        (fun i x => (a i x,shiftedFiniteLabel M o₁ o₂ q hq (V i x)))) := by
  let Z := Y × Bool × ℂ
  let F (i : ι) (x : X i) : Z := (a i x,mark i x,V i x)
  let Aold (z : Z) : Y := z.1
  let Bmark (z : Z) : Bool := z.2.1
  let G (z : Z) : ℂ := z.2.2
  have hg : Continuous G := continuous_snd.comp continuous_snd
  have hm : Continuous Bmark := continuous_fst.comp continuous_snd
  have ha : Continuous Aold := continuous_fst
  obtain ⟨M,hM',o₁,ho₁,o₂,ho₂,hn,hr,hi⟩ :=
    exists_clipped_grid_parameters μ hg M₀ M₁ q hM hq
  have hOld (y : Y) : IsClopen {z | Aold z = y} :=
    (isClopen_discrete ({y} : Set Y)).preimage ha
  have hNull (y : Y) : (μ : Measure Z) (frontier {z | Aold z = y}) = 0 := by
    rw [(hOld y).frontier_eq,measure_empty]
  let Anew (z : Z) := (Aold z,shiftedFiniteLabel M o₁ o₂ q hq (G z))
  have hEq (y : Y × Option ↥(shiftedBins M o₁ o₂ q)) :
      {z | Anew z = y} = {z | Aold z = y.1} ∩ G ⁻¹' clippedComplexCell M o₁ o₂ q (y.2.map Subtype.val) := by
    rw [← shiftedFiniteLabel_fiber hq]
    ext z
    simp only [Anew,mem_ofPred_eq,mem_inter_iff,mem_preimage]
    exact Prod.ext_iff
  refine ⟨M,hM',o₁,ho₁,o₂,ho₂,?_,?_,?_⟩
  · refine ⟨μ.map (f := G),?_,?_⟩
    · have H := (ProbabilityMeasure.continuous_map hg).tendsto μ |>.comp hμ
      refine H.congr' (.of_forall fun i => ?_)
      exact empiricalProbability_map _ _ _ (F i) G hg.measurable
    · constructor
      · rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (continuous_norm.measurable (measurableSet_singleton _))]
        exact hn
      · intro j
        rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (Complex.continuous_re.measurable (measurableSet_singleton _))]
        exact hr j
      · intro j
        rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (Complex.continuous_im.measurable (measurableSet_singleton _))]
        exact hi j
  · exact ⟨tableLimit_of_marked_empirical w hw hw1 F Aold Bmark hm μ hμ
      (fun y => (hOld y).isClosed.measurableSet) hNull⟩
  · refine ⟨tableLimit_of_marked_empirical w hw hw1 F Anew Bmark hm μ hμ ?_ ?_⟩
    · intro y
      rw [hEq]
      exact (hOld y.1).isClosed.measurableSet.inter
        ((clippedComplexCell_measurable _ _ _ _ _).preimage hg.measurable)
    · intro y
      rw [hEq]
      exact null_frontier_inter (μ : Measure Z) (hNull y.1)
        (clippedComplexCell_null_frontier hg (μ : Measure Z) _ _ _ _ hq hn hr hi (y.2.map Subtype.val))

end Green17.CharacteristicRefinement
end
