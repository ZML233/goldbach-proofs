import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Conjectures.BenGreen.BinaryStepCount.Pack048
import Conjectures.BenGreen.BinaryStepCount.Pack050

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CharacteristicModelMartingale.lean
section
open scoped Topology
namespace Green17.CharacteristicModel
open Filter MeasureTheory

variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]

theorem condExp_mem_unit (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → ℝ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hg : Integrable g μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    ∀ᵐ x ∂μ, 0 ≤ μ[g | m] x ∧ μ[g | m] x ≤ 1 := by
  have H := condExp_mono (m := m) hg (integrable_const (1 : ℝ)) (show g ≤ᵐ[μ] fun _ => 1 from h1)
  rw [condExp_const hm] at H
  filter_upwards [condExp_nonneg (m := m) h0,H] with x hx hy
  exact ⟨hx,hy⟩

 
theorem martingale_three_role_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (r₀ r₁ r₂ : Θ → Ω)
    (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ)
    (hg : Integrable g μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    let H k := μ[g | ℱ k]
    let G := μ[g | ⨆ k, ℱ k]
    (∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∫ x, G x ∂μ) = ∫ x, g x ∂μ ∧
    Tendsto (fun k => ∫ x, H k (r₀ x) * H k (r₁ x) * H k (r₂ x) ∂ν) atTop
      (𝓝 (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν)) := by
  dsimp only
  have hsup : (⨆ k, ℱ k) ≤ mΩ := iSup_le fun k => ℱ.le k
  refine ⟨condExp_mem_unit μ g hsup hg h0 h1,integral_condExp hsup,?_⟩
  let H k : Ω → ℝ := μ[g | ℱ k]
  let G : Ω → ℝ := μ[g | ⨆ k, ℱ k]
  have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ)
      {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂ν, P (r x) :=
    ae_of_ae_map hr.aemeasurable (hm ▸ hP)
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (G x)) :=
    tendsto_ae_condExp (ℱ := ℱ) g
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro k
    have hs : StronglyMeasurable (H k) := stronglyMeasurable_condExp.mono (ℱ.le k)
    exact (((hs.measurable.comp hr₀).mul (hs.measurable.comp hr₁)).mul
      (hs.measurable.comp hr₂)).aestronglyMeasurable
  · exact integrable_const 1
  · intro k
    have hK : ∀ᵐ x ∂μ, 0 ≤ H k x ∧ H k x ≤ 1 := condExp_mem_unit μ g (ℱ.le k) hg h0 h1
    filter_upwards [pull hr₀ hm₀ hK,pull hr₁ hm₁ hK,pull hr₂ hm₂ hK] with x hA hB hC
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hA.1 hB.1) hC.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hA.1 hB.1) hC.2).trans
      ((mul_le_of_le_one_right hA.1 hB.2).trans hA.2)
  · filter_upwards [pull hr₀ hm₀ hconv,pull hr₁ hm₁ hconv,pull hr₂ hm₂ hconv] with x hA hB hC
    exact (hA.mul hB).mul hC

end Green17.CharacteristicModel
end

-- Green17/TernaryCharacteristicFinite.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem ternaryBaseMass_cycle (a b c : Fin 3) :
    ternaryBaseMass a b c = ternaryBaseMass b c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [ternaryBaseMass,ternaryAtomSupport]

theorem ternaryTensor_cycle {n : ℕ} (f g h : (Fin n → Fin 3) → ℂ) :
    tensorCorr ternaryBaseMass f g h = tensorCorr ternaryBaseMass g h f := by
  rw [tensorCorr_swap_left, tensorCorr_swap_endpoints]
  congr 1
  funext a b c
  exact ternaryBaseMass_cycle c a b

theorem tensorCorr_telescope {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (w : A → A → A → ℝ) (f g : (I → A) → ℂ) :
    tensorCorr w f f f - tensorCorr w g g g =
      tensorCorr w (fun x => f x-g x) f f +
      tensorCorr w g (fun x => f x-g x) f +
      tensorCorr w g g (fun x => f x-g x) := by
  unfold tensorCorr
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

 
theorem ternary_replace_three_roles {n : ℕ} (f g : (Fin n → Fin 3) → ℂ)
    (ε : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : ∀ B C : (Fin n → Fin 3) → ℂ, (∀ x, ‖B x‖ ≤ 1) → (∀ x, ‖C x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass B (fun x => f x-g x) C‖ ≤ ε) :
    ‖tensorCorr ternaryBaseMass f f f - tensorCorr ternaryBaseMass g g g‖ ≤ 3*ε := by
  rw [tensorCorr_telescope]
  let R := fun x => f x-g x
  have H₁ : ‖tensorCorr ternaryBaseMass R f f‖ ≤ ε := by
    rw [← ternaryTensor_cycle f R f]
    exact h f f hf hf
  have H₂ : ‖tensorCorr ternaryBaseMass g R f‖ ≤ ε := h g f hg hf
  have H₃ : ‖tensorCorr ternaryBaseMass g g R‖ ≤ ε := by
    rw [ternaryTensor_cycle g g R]
    exact h g g hg hg
  have H₄ := norm_add_le (tensorCorr ternaryBaseMass R f f) (tensorCorr ternaryBaseMass g R f)
  exact (norm_add_le _ _).trans (by linarith [H₄,H₃,H₂,H₁])

end Green17
end

-- Green17/CharacteristicLimitIteration.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization MeasureTheory
open Classical

 
inductive LimitCharacteristicPartition {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (D : ℕ) (q : ℝ) : ℕ → Type
  | start : LimitCharacteristicPartition U n D q 0
  | extend {r : ℕ} (old : LimitCharacteristicPartition U n D q r)
      (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3))
      (L : ∀ i, TWord (n i) → ℂ) (M o₁ o₂ : ℝ)
      (bounds : ∀ᶠ i in (U : Filter ι), (∀ j, (P i).val j 0 = 1) ∧
        (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
        CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
          (fun x => L i x * wordProductTest (P i).val x) ≤ 1) :
      LimitCharacteristicPartition U n D q (r+1)

noncomputable def LimitCharacteristicPartition.Label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartition U n D q r) : Type :=
  match A with
  | .start => Unit
  | .extend old _ _ M o₁ o₂ _ => old.Label × Option ↥(shiftedBins M o₁ o₂ q)

noncomputable instance LimitCharacteristicPartition.labelFintype {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartition U n D q r) :
    Fintype A.Label := by
  induction A with
  | start => exact inferInstanceAs (Fintype Unit)
  | extend old P L M o₁ o₂ h ih =>
    exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (Option ↥(shiftedBins M o₁ o₂ q))))

noncomputable def LimitCharacteristicPartition.label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartition U n D q r) (hq : 0 < q)
    (i : ι) (x : TWord (n i)) : A.Label :=
  match A with
  | .start => ()
  | .extend old P L M o₁ o₂ _ =>
    (old.label hq i x,shiftedFiniteLabel M o₁ o₂ q hq (L i x * wordProductTest (P i).val x))

theorem TableLimit.energy_unique {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T T' : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    T.energy = T'.energy :=
  tendsto_nhds_unique (T.tendsto_energy hw hf0 hf1) (T'.tendsto_energy hw hf0 hf1)

 
theorem exists_limit_characteristic_partition (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      ∀ {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ) (mark : ∀ i, TWord (n i) → Bool),
      ∃ (r : ℕ) (_ : r ≤ N) (A : LimitCharacteristicPartition U n D (δ/8) r),
        ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
          (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
          ‖tensorCorr ternaryBaseMass g
            (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
              (A.label (by positivity) i)) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,inverse⟩ := exists_eventual_ternary_characteristic_witness ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro ι U n mark
  have hq : 0 < δ/8 := by positivity
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hw (i : ι) := (ternaryWordMass_mem (n i)).1
  have hw1 (i : ι) := (ternaryWordMass_mem (n i)).2
  have hf0 (i : ι) (x : TWord (n i)) : 0 ≤ f i x := by unfold f; split <;> norm_num
  have hf1 (i : ι) (x : TWord (n i)) : f i x ≤ 1 := by unfold f; split <;> norm_num
  let S (r : ℕ) := LimitCharacteristicPartition U n D (δ/8) r
  let T (r : ℕ) (A : S r) : TableLimit (U : Filter ι) w f (A.label hq) :=
    Classical.choice (TableLimit.nonempty_of_ultrafilter U w f _ hw hw1 hf0 hf1)
  let E (r : ℕ) (A : S r) := (T r A).energy
  let Good (r : ℕ) (A : S r) :=
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq i)) h‖ < ε
  have next (r : ℕ) (A : S r) (hbad : ¬Good r A) :
      ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∀ᶠ i in (U : Filter ι), ∃ g h : TWord (n i) → ℂ,
        (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq i)) h‖ := by
      have H := Ultrafilter.eventually_not.mpr hbad
      filter_upwards [H] with i hi
      push Not at hi
      obtain ⟨g,h,hg,hh,hh'⟩ := hi
      exact ⟨g,h,hg,hh,hh'⟩
    obtain ⟨P,L,hPL⟩ := inverse n f (A.label hq) hf0 hf1 hbad'
    let V (i : ι) (x : TWord (n i)) := L i x * wordProductTest (P i).val x
    let Y := A.Label
    let : TopologicalSpace Y := ⊥
    have : DiscreteTopology Y := ⟨rfl⟩
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    have hevPow := hPL.mono (fun _ h => h.2.2.1)
    obtain ⟨μ,hμ⟩ := exists_eventual_marked_witness_law U w hw hw1 (A.label hq) mark V hevPow
    have hMs : 4/δ < 8/δ := div_lt_div_of_pos_right (by norm_num) hδ
    obtain ⟨M,hM,o₁,_,o₂,_,_,⟨old⟩,⟨new⟩⟩ :=
      exists_compatible_shifted_tables w hw hw1 (A.label hq) mark V μ hμ (4/δ) (8/δ) (δ/8) hMs hq
    let B : S (r+1) := .extend A P L M o₁ o₂ (hPL.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩))
    refine ⟨B,?_⟩
    have hG := old.shifted_gain hw hw1 hf0 hf1 V δ M o₁ o₂ hδ hδ1 hM.1.le
      (hPL.mono (fun _ h => h.2.2)) new
    have hO : E r A = old.energy := TableLimit.energy_unique (T r A) old hw hf0 hf1
    have hB : E (r+1) B = new.energy := TableLimit.energy_unique (T (r+1) B) new hw hf0 hf1
    rw [hO,hB]
    exact hG
  exact bounded_energy_induction S E Good .start c
    ((T 0 .start).energy_mem hw hw1 hf0 hf1).1
    (fun r A => ((T r A).energy_mem hw hw1 hf0 hf1).2) next N hN'

end Green17.CharacteristicRefinement
end

-- Green17/WitnessGridBoundaryTransfer.lean
section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement

 
theorem WitnessGridLimit.boundary_of_joint
    {ι Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ} {hw : ∀ i x, 0 ≤ w i x} {hw1 : ∀ i, ∑ x, w i x = 1}
    {V : ∀ i, X i → ℂ} {M o₁ o₂ q : ℝ}
    (hGrid : WitnessGridLimit (l := l) w hw hw1 V M o₁ o₂ q)
    (A : ∀ i, X i → Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (A i)) l (𝓝 μ))
    (g : Ω → ℂ) (hg : Continuous g) (hgV : ∀ᶠ i in l, g ∘ A i = V i) :
    ((μ : Measure Ω) ((fun x => ‖g x‖) ⁻¹' {M}) = 0) ∧
    (∀ j : ℤ, (μ : Measure Ω) ((Complex.re ∘ g) ⁻¹' {o₁+(j : ℝ)*q}) = 0) ∧
    (∀ j : ℤ, (μ : Measure Ω) ((Complex.im ∘ g) ⁻¹' {o₂+(j : ℝ)*q}) = 0) := by
  obtain ⟨ζ,hζ,hBoundary⟩ := hGrid
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ hg
  have h' : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (V i)) l (𝓝 (μ.map g)) := by
    apply H.congr'
    filter_upwards [hgV] with i hi
    rw [empiricalProbability_map _ _ _ _ g hg.measurable,hi]
  have he : μ.map g = ζ := tendsto_nhds_unique h' hζ
  rw [← he] at hBoundary
  obtain ⟨hn,hr,hi⟩ := hBoundary
  simp only [ProbabilityMeasure.toMeasure_map] at hn hr hi
  rw [Measure.map_apply hg.measurable (continuous_norm.measurable (measurableSet_singleton _))] at hn
  refine ⟨hn,fun j => ?_,fun j => ?_⟩
  · have H := hr j
    rw [Measure.map_apply hg.measurable (Complex.continuous_re.measurable (measurableSet_singleton _))] at H
    exact H
  · have H := hi j
    rw [Measure.map_apply hg.measurable (Complex.continuous_im.measurable (measurableSet_singleton _))] at H
    exact H

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicLimitNested.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization MeasureTheory
open Classical

 
inductive LimitCharacteristicPartitionOver {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (Y : Type) (D : ℕ) (q : ℝ) : ℕ → Type
  | start : LimitCharacteristicPartitionOver U n Y D q 0
  | extend {r : ℕ} (old : LimitCharacteristicPartitionOver U n Y D q r)
      (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3))
      (L : ∀ i, TWord (n i) → ℂ) (M o₁ o₂ : ℝ)
      (bounds : ∀ᶠ i in (U : Filter ι), (∀ j, (P i).val j 0 = 1) ∧
        (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
        CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
          (fun x => L i x * wordProductTest (P i).val x) ≤ 1)
      (grid : WitnessGridLimit (l := (U : Filter ι))
        (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
        (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
        (fun i x => L i x * wordProductTest (P i).val x) M o₁ o₂ q) :
      LimitCharacteristicPartitionOver U n Y D q (r+1)

noncomputable def LimitCharacteristicPartitionOver.Label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) : Type :=
  match A with
  | .start => Y
  | .extend old _ _ M o₁ o₂ _ _ => old.Label × Option ↥(shiftedBins M o₁ o₂ q)

noncomputable instance LimitCharacteristicPartitionOver.labelFintype {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} [Fintype Y] (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fintype A.Label := by
  induction A with
  | start => exact inferInstanceAs (Fintype Y)
  | extend old P L M o₁ o₂ h hgrid ih =>
    exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (Option ↥(shiftedBins M o₁ o₂ q))))

noncomputable def LimitCharacteristicPartitionOver.label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) : A.Label :=
  match A with
  | .start => base i x
  | .extend old P L M o₁ o₂ _ _ =>
    (old.label hq base i x,shiftedFiniteLabel M o₁ o₂ q hq (L i x * wordProductTest (P i).val x))

noncomputable def LimitCharacteristicPartitionOver.forget {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) :
    A.Label → Y :=
  match A with
  | .start => id
  | .extend old _ _ _ _ _ _ _ => fun y => old.forget y.1

theorem LimitCharacteristicPartitionOver.forget_label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r)
    (hq : 0 < q) (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) :
    A.forget (A.label hq base i x) = base i x := by
  induction A with
  | start => rfl
  | extend _ _ _ _ _ _ _ _ ih => exact ih

 
noncomputable def LimitCharacteristicPartitionOver.phases
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fin r → (∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)) :=
  match A with
  | .start => Fin.elim0
  | .extend old P _ _ _ _ _ _ => Fin.snoc old.phases P

 
theorem exists_limit_characteristic_partition_over (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      ∀ {ι Y : Type} [Fintype Y] (U : Ultrafilter ι) (n : ι → ℕ)
        (mark : ∀ i, TWord (n i) → Bool) (base : ∀ i, TWord (n i) → Y),
      ∃ (r : ℕ) (_ : r ≤ N) (A : LimitCharacteristicPartitionOver U n Y D (δ/8) r),
        ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
          (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
          ‖tensorCorr ternaryBaseMass g
            (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
              (A.label (by positivity) base i)) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,inverse⟩ := exists_eventual_ternary_characteristic_witness ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro ι Y inst U n mark base
  have hq : 0 < δ/8 := by positivity
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hw (i : ι) := (ternaryWordMass_mem (n i)).1
  have hw1 (i : ι) := (ternaryWordMass_mem (n i)).2
  have hf0 (i : ι) (x : TWord (n i)) : 0 ≤ f i x := by unfold f; split <;> norm_num
  have hf1 (i : ι) (x : TWord (n i)) : f i x ≤ 1 := by unfold f; split <;> norm_num
  let S (r : ℕ) := LimitCharacteristicPartitionOver U n Y D (δ/8) r
  let T (r : ℕ) (A : S r) : TableLimit (U : Filter ι) w f (A.label hq base) :=
    Classical.choice (TableLimit.nonempty_of_ultrafilter U w f _ hw hw1 hf0 hf1)
  let E (r : ℕ) (A : S r) := (T r A).energy
  let Good (r : ℕ) (A : S r) :=
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq base i)) h‖ < ε
  have next (r : ℕ) (A : S r) (hbad : ¬Good r A) :
      ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∀ᶠ i in (U : Filter ι), ∃ g h : TWord (n i) → ℂ,
        (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq base i)) h‖ := by
      have H := Ultrafilter.eventually_not.mpr hbad
      filter_upwards [H] with i hi
      push Not at hi
      obtain ⟨g,h,hg,hh,hh'⟩ := hi
      exact ⟨g,h,hg,hh,hh'⟩
    obtain ⟨P,L,hPL⟩ := inverse n f (A.label hq base) hf0 hf1 hbad'
    let V (i : ι) (x : TWord (n i)) := L i x * wordProductTest (P i).val x
    let Z := A.Label
    let : TopologicalSpace Z := ⊥
    have : DiscreteTopology Z := ⟨rfl⟩
    let : MeasurableSpace Z := borel Z
    have : BorelSpace Z := ⟨rfl⟩
    have hevPow := hPL.mono (fun _ h => h.2.2.1)
    obtain ⟨μ,hμ⟩ := exists_eventual_marked_witness_law U w hw hw1 (A.label hq base) mark V hevPow
    have hMs : 4/δ < 8/δ := div_lt_div_of_pos_right (by norm_num) hδ
    obtain ⟨M,hM,o₁,_,o₂,_,certificate,⟨old⟩,⟨new⟩⟩ :=
      exists_compatible_shifted_tables w hw hw1 (A.label hq base) mark V μ hμ (4/δ) (8/δ) (δ/8) hMs hq
    let B : S (r+1) := .extend A P L M o₁ o₂ (hPL.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)) certificate
    refine ⟨B,?_⟩
    have hG := old.shifted_gain hw hw1 hf0 hf1 V δ M o₁ o₂ hδ hδ1 hM.1.le
      (hPL.mono (fun _ h => h.2.2)) new
    have hO : E r A = old.energy := TableLimit.energy_unique (T r A) old hw hf0 hf1
    have hB : E (r+1) B = new.energy := TableLimit.energy_unique (T (r+1) B) new hw hf0 hf1
    rw [hO,hB]
    exact hG
  exact bounded_energy_induction S E Good .start c
    ((T 0 .start).energy_mem hw hw1 hf0 hf1).1
    (fun r A => ((T r A).energy_mem hw hw1 hf0 hf1).2) next N hN'

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicLimitCascade.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter

structure CharacteristicLevel {ι : Type} (n : ι → ℕ) where
  Cells : Type
  finiteCells : Fintype Cells
  label : ∀ i, TWord (n i) → Cells

noncomputable instance CharacteristicLevel.instFintypeCells {ι : Type} {n : ι → ℕ}
    (A : CharacteristicLevel n) : Fintype A.Cells := A.finiteCells

structure CharacteristicAdvance {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℝ) (old : CharacteristicLevel n) where
  N : ℕ
  D : ℕ
  r : ℕ
  δ : ℝ
  δpos : 0 < δ
  δle : δ ≤ 1
  rle : r ≤ N
  part : LimitCharacteristicPartitionOver U n old.Cells D (δ/8) r
  good : ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
    (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g
        (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
          (part.label (by positivity) old.label i)) h‖ < ε

noncomputable def CharacteristicAdvance.level {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ}
    {mark : ∀ i, TWord (n i) → Bool} {ε : ℝ} {old : CharacteristicLevel n}
    (A : CharacteristicAdvance U n mark ε old) : CharacteristicLevel n where
  Cells := A.part.Label
  finiteCells := inferInstance
  label := A.part.label (by have := A.δpos; positivity) old.label

noncomputable def CharacteristicAdvance.choose {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℝ) (hε : 0 < ε) (old : CharacteristicLevel n) :
    CharacteristicAdvance U n mark ε old := by
  apply Classical.choice
  obtain ⟨N,D,δ,hδ,hδ1,step⟩ := exists_limit_characteristic_partition_over ε hε
  obtain ⟨r,hr,A,hA⟩ := step U n mark old.label
  exact ⟨⟨N,D,r,δ,hδ,hδ1,hr,A,hA⟩⟩

 
noncomputable def characteristicCascade {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) : ℕ → CharacteristicLevel n
  | 0 => base
  | k+1 => (CharacteristicAdvance.choose U n mark (ε k) (hε k)
      (characteristicCascade U n mark ε hε base k)).level

noncomputable def characteristicCascadeStep {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    CharacteristicAdvance U n mark (ε k) (characteristicCascade U n mark ε hε base k) :=
  CharacteristicAdvance.choose U n mark (ε k) (hε k) (characteristicCascade U n mark ε hε base k)

noncomputable def characteristicCascadeProject {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    (characteristicCascade U n mark ε hε base (k+1)).Cells →
      (characteristicCascade U n mark ε hε base k).Cells :=
  (characteristicCascadeStep U n mark ε hε base k).part.forget

theorem characteristicCascadeProject_label {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) (i : ι) (x : TWord (n i)) :
    characteristicCascadeProject U n mark ε hε base k
      ((characteristicCascade U n mark ε hε base (k+1)).label i x) =
        (characteristicCascade U n mark ε hε base k).label i x := by
  let A := characteristicCascadeStep U n mark ε hε base k
  exact A.part.forget_label (by have := A.δpos; positivity) _ i x

theorem characteristicCascade_good {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ‖tensorCorr ternaryBaseMass g
          (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
            ((characteristicCascade U n mark ε hε base (k+1)).label i)) h‖ < ε k :=
  (characteristicCascadeStep U n mark ε hε base k).good

 
noncomputable def characteristicCascadePhase {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n)
    (j : (k : ℕ) × Fin (characteristicCascadeStep U n mark ε hε base k).r) :
    ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3) :=
  (characteristicCascadeStep U n mark ε hε base j.1).part.phases j.2

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicCascadeCounting.lean
section
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy

noncomputable def levelApproximation {ι : Type} {n : ι → ℕ}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (i : ι) (x : TWord (n i)) : ℂ :=
  (cellMean (tensorWordMass ternaryNoiseWeight)
    (fun y => if mark i y then 1 else 0) (A.label i) (A.label i x) : ℝ)

noncomputable def selfTernaryCorr {n : ℕ} (f : TWord n → ℂ) : ℂ :=
  tensorCorr ternaryBaseMass f f f

 
theorem characteristicCascade_counting_close {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    ∀ᶠ i in (U : Filter ι), ‖selfTernaryCorr (fun x : TWord (n i) => if mark i x then 1 else 0) -
      selfTernaryCorr (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i)‖ ≤
      3*ε k := by
  filter_upwards [characteristicCascade_good U n mark ε hε base k] with i hi
  let A := characteristicCascade U n mark ε hε base (k+1)
  let f (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  let w := tensorWordMass (n := n i) ternaryNoiseWeight
  have hw := (ternaryWordMass_mem (n i)).1
  have hf0 (x : TWord (n i)) : 0 ≤ f x := by unfold f; split <;> norm_num
  have hf1 (x : TWord (n i)) : f x ≤ 1 := by unfold f; split <;> norm_num
  have hg (x : TWord (n i)) : ‖levelApproximation mark A i x‖ ≤ 1 := by
    change ‖(cellMean w f (A.label i) (A.label i x) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cellMean_nonneg w f _ _ hw hf0)]
    exact cellMean_le_one w f _ _ hw hf1
  change ‖tensorCorr ternaryBaseMass (fun x => if mark i x then 1 else 0)
      (fun x => if mark i x then 1 else 0) (fun x => if mark i x then 1 else 0) -
    tensorCorr ternaryBaseMass (levelApproximation mark A i) (levelApproximation mark A i)
      (levelApproximation mark A i)‖ ≤ _
  apply ternary_replace_three_roles _ _ _ (fun x => by split <;> simp) hg
  intro B C hB hC
  have ht := (hi B C hB hC).le
  convert ht using 3
  funext x
  unfold residual levelApproximation
  rw [Complex.ofReal_sub]
  by_cases h : mark i x = true <;> simp [h,A]

 
theorem characteristicCascade_counting_limit {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (c : ℂ) (m : ℕ → ℂ)
    (hzero : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) =>
      if mark i x then 1 else 0)) (U : Filter ι) (𝓝 c))
    (hm : ∀ k, Tendsto (fun i => selfTernaryCorr
      (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i))
      (U : Filter ι) (𝓝 (m k))) :
    Tendsto m atTop (𝓝 c) := by
  have hclose (k : ℕ) : ‖c-m k‖ ≤ 3*ε k :=
    le_of_tendsto_of_tendsto ((hc.sub (hm k)).norm) tendsto_const_nhds
      (characteristicCascade_counting_close U n mark ε hε base k)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hT : Tendsto (fun k => 3*ε k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hzero
  apply squeeze_zero' (.of_forall fun k => dist_nonneg (x := m k) (y := c)) _ hT
  exact .of_forall fun k => by rw [dist_comm,dist_eq_norm]; exact hclose k

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicWitnessExtraction.lean
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17 CharacteristicQuantization

structure CharacteristicWitnessData {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (D : ℕ) (q : ℝ) where
  phase : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)
  poly : ∀ i, TWord (n i) → ℂ
  clip : ℝ
  shiftRe : ℝ
  shiftIm : ℝ
  good : ∀ᶠ i in (U : Filter ι), (∀ j, (phase i).val j 0 = 1) ∧
    (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (poly i) k = 0) ∧
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (fun x => poly i x * wordProductTest (phase i).val x) ≤ 1
  grid : WitnessGridLimit (l := (U : Filter ι))
    (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    (fun i x => poly i x * wordProductTest (phase i).val x) clip shiftRe shiftIm q

noncomputable def CharacteristicWitnessData.value
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {D : ℕ} {q : ℝ}
    (W : CharacteristicWitnessData U n D q) (i : ι) (x : TWord (n i)) : ℂ :=
  W.poly i x * wordProductTest (W.phase i).val x

noncomputable def LimitCharacteristicPartitionOver.witness
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fin r → CharacteristicWitnessData U n D q :=
  match A with
  | .start => Fin.elim0
  | .extend old P L M o₁ o₂ h hg => Fin.snoc old.witness ⟨P,L,M,o₁,o₂,h,hg⟩

theorem LimitCharacteristicPartitionOver.witness_phase
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (j : Fin r) :
    (A.witness j).phase = A.phases j := by
  induction A with
  | start => exact Fin.elim0 j
  | @extend r old P L M o₁ o₂ h hg ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [LimitCharacteristicPartitionOver.witness,LimitCharacteristicPartitionOver.phases]
    · simpa [LimitCharacteristicPartitionOver.witness,LimitCharacteristicPartitionOver.phases] using ih j

 
noncomputable def LimitCharacteristicPartitionOver.evaluate
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : Y) (v : Fin r → ℂ) : A.Label :=
  match A with
  | .start => base
  | .extend old _ _ M o₁ o₂ _ _ =>
    (old.evaluate hq base (v ∘ Fin.castSucc),shiftedFiniteLabel M o₁ o₂ q hq (v (Fin.last _)))

theorem LimitCharacteristicPartitionOver.evaluate_empirical
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) :
    A.evaluate hq (base i x) (fun j => (A.witness j).value i x) = A.label hq base i x := by
  induction A with
  | start => rfl
  | @extend r old P L M o₁ o₂ h hg ih =>
    simp only [LimitCharacteristicPartitionOver.evaluate,LimitCharacteristicPartitionOver.witness,
      LimitCharacteristicPartitionOver.label,Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last,
      CharacteristicWitnessData.value]
    exact congrArg (fun y : old.Label => (y,shiftedFiniteLabel M o₁ o₂ q hq
      (L i x * wordProductTest (P i).val x))) ih

theorem LimitCharacteristicPartitionOver.forget_evaluate
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (b : Y) (v : Fin r → ℂ) : A.forget (A.evaluate hq b v) = b := by
  induction A with
  | start => rfl
  | extend _ _ _ _ _ _ _ _ ih => exact ih _

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicTripleTable.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Filter

theorem cell_ratio_mem {p m : ℝ} (hm0 : 0 ≤ m) (hmp : m ≤ p) :
    0 ≤ m/p ∧ m/p ≤ 1 := by
  have hp : 0 ≤ p := hm0.trans hmp
  constructor
  · exact div_nonneg hm0 hp
  rcases hp.eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_one hp).mpr hmp

 
theorem tendsto_triple_cell {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → ℝ} {q₀ : ℝ} {p m : Fin 3 → ι → ℝ} {p₀ m₀ : Fin 3 → ℝ}
    (hq : Tendsto q l (𝓝 q₀))
    (hp : ∀ j, Tendsto (p j) l (𝓝 (p₀ j)))
    (hm : ∀ j, Tendsto (m j) l (𝓝 (m₀ j)))
    (hb : ∀ᶠ i in l, 0 ≤ q i ∧ ∀ j, q i ≤ p j i ∧ 0 ≤ m j i ∧ m j i ≤ p j i) :
    Tendsto (fun i => q i * ∏ j : Fin 3, m j i / p j i) l
      (𝓝 (q₀ * ∏ j : Fin 3, m₀ j / p₀ j)) := by
  by_cases hq0 : q₀ = 0
  · subst q₀
    simp only [zero_mul]
    apply squeeze_zero' _ _ hq
    · filter_upwards [hb] with i hi
      exact mul_nonneg hi.1 (Finset.prod_nonneg fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).1)
    · filter_upwards [hb] with i hi
      apply mul_le_of_le_one_right hi.1
      calc
        _ ≤ ∏ _ : Fin 3, (1 : ℝ) := Finset.prod_le_prod₀
          (fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).1)
          (fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).2)
        _ = _ := by simp
  · have hqnonneg : 0 ≤ q₀ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hq (hb.mono fun _ hi => hi.1)
    have hqpos : 0 < q₀ := lt_of_le_of_ne hqnonneg (Ne.symm hq0)
    have hpos (j : Fin 3) : 0 < p₀ j := hqpos.trans_le
      (le_of_tendsto_of_tendsto hq (hp j) (hb.mono fun _ hi => (hi.2 j).1))
    exact hq.mul (tendsto_finsetProd _ fun j _ => (hm j).div (hp j) (hpos j).ne')

theorem tendsto_triple_table {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {q : ι → (Fin 3 → Y) → ℝ} {q₀ : (Fin 3 → Y) → ℝ}
    {p m : ι → Y → ℝ} {p₀ m₀ : Y → ℝ}
    (hq : ∀ a, Tendsto (fun i => q i a) l (𝓝 (q₀ a)))
    (hp : ∀ y, Tendsto (fun i => p i y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (m₀ y)))
    (hb : ∀ a, ∀ᶠ i in l, 0 ≤ q i a ∧
      ∀ j : Fin 3, q i a ≤ p i (a j) ∧ 0 ≤ m i (a j) ∧ m i (a j) ≤ p i (a j)) :
    Tendsto (fun i => ∑ a : Fin 3 → Y, q i a * ∏ j : Fin 3, m i (a j) / p i (a j)) l
      (𝓝 (∑ a : Fin 3 → Y, q₀ a * ∏ j : Fin 3, m₀ (a j) / p₀ (a j))) :=
  tendsto_finsetSum _ fun a _ => tendsto_triple_cell (hq a) (fun j => hp (a j))
    (fun j => hm (a j)) (hb a)

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicWitnessModelLabels.lean
section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17 CharacteristicQuantization AtomFreeGrid

theorem LimitCharacteristicPartitionOver.evaluate_cell_regular
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) (b : Ω → Y) (v : Fin r → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ μ (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (hn : ∀ j, μ ((fun z => ‖v j z‖) ⁻¹' {(A.witness j).clip}) = 0)
    (hr : ∀ j (e : ℤ), μ ((Complex.re ∘ v j) ⁻¹' {(A.witness j).shiftRe+(e : ℝ)*q}) = 0)
    (hi : ∀ j (e : ℤ), μ ((Complex.im ∘ v j) ⁻¹' {(A.witness j).shiftIm+(e : ℝ)*q}) = 0)
    (a : A.Label) :
    MeasurableSet {z | A.evaluate hq (b z) (fun j => v j z) = a} ∧
      μ (frontier {z | A.evaluate hq (b z) (fun j => v j z) = a}) = 0 := by
  induction A with
  | start => exact hb a
  | @extend r old P L M o₁ o₂ h hg ih =>
    let B : LimitCharacteristicPartitionOver U n Y D q (r+1) := .extend old P L M o₁ o₂ h hg
    let b₁ : old.Label := a.1
    let b₂ : Option ↥(shiftedBins M o₁ o₂ q) := a.2
    let E₁ : Set Ω := {z | old.evaluate hq (b z) (fun j => v j.castSucc z) = b₁}
    let E₂ : Set Ω := v (Fin.last r) ⁻¹' clippedComplexCell M o₁ o₂ q (b₂.map Subtype.val)
    change MeasurableSet {z | B.evaluate hq (b z) (fun j => v j z) = a} ∧
      μ (frontier {z | B.evaluate hq (b z) (fun j => v j z) = a}) = 0
    have hE : {z | B.evaluate hq (b z) (fun j => v j z) = a} = E₁ ∩ E₂ := by
      ext z
      simp only [B, E₁, E₂, LimitCharacteristicPartitionOver.evaluate, Function.comp_def,
        mem_ofPred_eq,mem_inter_iff,mem_preimage,← shiftedFiniteLabel_fiber hq]
      exact Prod.ext_iff
    have hOld := ih (fun j => v j.castSucc) (fun j => hv j.castSucc)
      (fun j => by simpa [LimitCharacteristicPartitionOver.witness] using hn j.castSucc)
      (fun j e => by simpa [LimitCharacteristicPartitionOver.witness] using hr j.castSucc e)
      (fun j e => by simpa [LimitCharacteristicPartitionOver.witness] using hi j.castSucc e) b₁
    have hNew : μ (frontier E₂) = 0 :=
      clippedComplexCell_null_frontier (hv (Fin.last r)) μ M o₁ o₂ q hq
        (by simpa [LimitCharacteristicPartitionOver.witness] using hn (Fin.last r))
        (fun e => by simpa [LimitCharacteristicPartitionOver.witness] using hr (Fin.last r) e)
        (fun e => by simpa [LimitCharacteristicPartitionOver.witness] using hi (Fin.last r) e) _
    rw [hE]
    exact ⟨hOld.1.inter ((clippedComplexCell_measurable _ _ _ _ _).preimage (hv _).measurable),
      null_frontier_inter μ hOld.2 hNew⟩

section Cascade
variable {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
variable (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel n)

abbrev CascadeWitnessIndex := (k : ℕ) × Fin ((characteristicCascadeStep U n mark ε hε base) k).r

noncomputable def cascadeWitnessData (j : CascadeWitnessIndex U n mark ε hε base) :
    CharacteristicWitnessData U n ((characteristicCascadeStep U n mark ε hε base) j.1).D (((characteristicCascadeStep U n mark ε hε base) j.1).δ/8) :=
  ((characteristicCascadeStep U n mark ε hε base) j.1).part.witness j.2

noncomputable def cascadeEvaluate (b : base.Cells)
    (v : CascadeWitnessIndex U n mark ε hε base → ℂ) : (k : ℕ) → ((characteristicCascade U n mark ε hε base) k).Cells
  | 0 => b
  | k+1 => ((characteristicCascadeStep U n mark ε hε base) k).part.evaluate (by have := ((characteristicCascadeStep U n mark ε hε base) k).δpos; positivity)
      (cascadeEvaluate b v k) (fun j => v ⟨k,j⟩)

theorem cascadeEvaluate_empirical (i : ι) (x : TWord (n i)) (k : ℕ) :
    cascadeEvaluate U n mark ε hε base (base.label i x)
      (fun j => (cascadeWitnessData U n mark ε hε base j).value i x) k = ((characteristicCascade U n mark ε hε base) k).label i x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((characteristicCascadeStep U n mark ε hε base) k).part.evaluate _ (cascadeEvaluate U n mark ε hε base (base.label i x)
      (fun j => (cascadeWitnessData U n mark ε hε base j).value i x) k) _ =
      ((characteristicCascadeStep U n mark ε hε base) k).part.label _ ((characteristicCascade U n mark ε hε base) k).label i x
    rw [ih]
    exact ((characteristicCascadeStep U n mark ε hε base) k).part.evaluate_empirical _ ((characteristicCascade U n mark ε hε base) k).label i x

theorem cascadeEvaluate_coherent (b : base.Cells)
    (v : CascadeWitnessIndex U n mark ε hε base → ℂ) (k : ℕ) :
    characteristicCascadeProject U n mark ε hε base k
      (cascadeEvaluate U n mark ε hε base b v (k+1)) =
      cascadeEvaluate U n mark ε hε base b v k :=
  ((characteristicCascadeStep U n mark ε hε base) k).part.forget_evaluate _ _ _

end Cascade

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicTripleIdentification.lean
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy
open Classical

def roleWord {Y : Type*} (l x y : Y) : Fin 3 → Y := ![l,x,y]

noncomputable def jointTernaryCells {n : ℕ} {Y : Type*}
    (a : TWord n → Y) (b : Fin 3 → Y) : ℝ :=
  ∑ x : TWord n, ∑ y : TWord n, ∑ l : TWord n,
    if roleWord (a l) (a x) (a y) = b then productAtomMass (fun _ => ternaryBaseMass) l x y else 0

theorem jointTernaryCells_nonneg {n : ℕ} {Y : Type*} (a : TWord n → Y) (b : Fin 3 → Y) :
    0 ≤ jointTernaryCells a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split
    · exact Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
    · exact le_rfl

private theorem sum3_rotate {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid R] (F : A → B → C → R) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum4_move_first {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [AddCommMonoid R] (F : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => (sum3_rotate (fun c d a => F a b c d)).symm

private theorem oneSite_first (a : Fin 3) :
    (∑ x, ∑ y, ternaryBaseMass a x y) = ternaryNoiseWeight a := by
  fin_cases a <;> norm_num [Fin.sum_univ_three,ternaryBaseMass,ternaryAtomSupport,ternaryNoiseWeight]

private theorem oneSite_last (a : Fin 3) :
    (∑ l, ∑ x, ternaryBaseMass l x a) = ternaryNoiseWeight a := by
  fin_cases a <;> norm_num [Fin.sum_univ_three,ternaryBaseMass,ternaryAtomSupport,ternaryNoiseWeight]

theorem ternaryWord_first_marginal {n : ℕ} (l : TWord n) :
    (∑ x : TWord n, ∑ y : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight l := by
  unfold productAtomMass tensorWordMass
  rw [sum_two_words_prod (fun i x y => ternaryBaseMass (l i) x y)]
  exact Finset.prod_congr rfl fun i _ => oneSite_first (l i)

theorem ternaryWord_middle_marginal {n : ℕ} (x : TWord n) :
    (∑ y : TWord n, ∑ l : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight x := by
  rw [Finset.sum_comm]
  change leftMass (productAtomMass (fun _ => ternaryBaseMass)) x = _
  rw [productAtomMass_left]
  simp only [tensorWordMass,ternaryBaseMass_left_uniform,ternaryNoiseWeight]

theorem ternaryWord_last_marginal {n : ℕ} (y : TWord n) :
    (∑ x : TWord n, ∑ l : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight y := by
  rw [Finset.sum_comm]
  unfold productAtomMass tensorWordMass
  rw [sum_two_words_prod (fun i l x => ternaryBaseMass l x (y i))]
  exact Finset.prod_congr rfl fun i _ => oneSite_last (y i)

theorem jointTernaryCells_le_marginal {n : ℕ} {Y : Type*} (a : TWord n → Y) (b : Fin 3 → Y)
    (j : Fin 3) :
    jointTernaryCells a b ≤ cellMass (tensorWordMass ternaryNoiseWeight) a (b j) := by
  let w (l x y : TWord n) := productAtomMass (fun _ => ternaryBaseMass) l x y
  have hle : jointTernaryCells a b ≤ ∑ x, ∑ y, ∑ l,
      if roleWord (a l) (a x) (a y) j = b j then w l x y else 0 := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro l _
    have hw : 0 ≤ w l x y := Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
    by_cases h : roleWord (a l) (a x) (a y) = b
    · exact (by simp [h,w])
    · simp only [h,ite_false]
      split <;> simp [hw]
  refine hle.trans_eq ?_
  fin_cases j
  · change (∑ x, ∑ y, ∑ l, if a l = b 0 then w l x y else 0) = _
    rw [sum3_rotate]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : a l = b 0 <;> simp [h,w,ternaryWord_first_marginal]
  · change (∑ x, ∑ y, ∑ l, if a x = b 1 then w l x y else 0) = _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : a x = b 1 <;> simp [h,w,ternaryWord_middle_marginal]
  · change (∑ x, ∑ y, ∑ l, if a y = b 2 then w l x y else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a y = b 2 <;> simp [h,w,ternaryWord_last_marginal]

 
theorem selfTernaryCorr_cell_table {n : ℕ} {Y : Type*} [Fintype Y]
    (a : TWord n → Y) (m : Y → ℝ) :
    selfTernaryCorr (fun x => (m (a x) : ℂ)) =
      (↑(∑ b : Fin 3 → Y, jointTernaryCells a b * ∏ j : Fin 3, m (b j)) : ℂ) := by
  unfold selfTernaryCorr tensorCorr jointTernaryCells
  push_cast
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [sum4_move_first]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  symm
  rw [Finset.sum_eq_single (roleWord (a l) (a x) (a y))]
  · simp [roleWord,Fin.prod_univ_three]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem levelApproximation_cell_table {ι : Type} {n : ι → ℕ}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n) (i : ι) :
    selfTernaryCorr (levelApproximation mark A i) =
      (↑(∑ b : Fin 3 → A.Cells, jointTernaryCells (A.label i) b *
        ∏ j : Fin 3, cellMoment (tensorWordMass ternaryNoiseWeight)
          (fun x => if mark i x then 1 else 0) (A.label i) (b j) /
          cellMass (tensorWordMass ternaryNoiseWeight) (A.label i) (b j)) : ℂ) :=
  selfTernaryCorr_cell_table (A.label i)
    (cellMean (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0) (A.label i))

noncomputable def indicatorTableCount {ι : Type} {n : ι → ℕ} {l : Filter ι}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (T : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) A.label) (q : (Fin 3 → A.Cells) → ℝ) : ℂ :=
  (↑(∑ b : Fin 3 → A.Cells, q b * ∏ j : Fin 3, T.moments (b j) / T.masses (b j)) : ℂ)

 
theorem levelApproximation_tendsto_indicator_table {ι : Type} {n : ι → ℕ}
    {l : Filter ι} [l.NeBot] (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (T : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) A.label)
    (q : (Fin 3 → A.Cells) → ℝ)
    (hq : ∀ b, Tendsto (fun i => jointTernaryCells (A.label i) b) l (𝓝 (q b))) :
    Tendsto (fun i => selfTernaryCorr (levelApproximation mark A i)) l
      (𝓝 (indicatorTableCount mark A T q)) := by
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hbound (b : Fin 3 → A.Cells) : ∀ᶠ i in l, 0 ≤ jointTernaryCells (A.label i) b ∧
      ∀ j : Fin 3, jointTernaryCells (A.label i) b ≤ cellMass (w i) (A.label i) (b j) ∧
        0 ≤ cellMoment (w i) (f i) (A.label i) (b j) ∧
        cellMoment (w i) (f i) (A.label i) (b j) ≤ cellMass (w i) (A.label i) (b j) := by
    apply Filter.Eventually.of_forall
    intro i
    refine ⟨jointTernaryCells_nonneg _ _,fun j => ⟨jointTernaryCells_le_marginal _ _ _,?_⟩⟩
    exact cellMoment_mem (w i) (f i) _ (ternaryWordMass_mem (n i)).1
      (fun x => by unfold f; split <;> norm_num) (fun x => by unfold f; split <;> norm_num) _
  have H := tendsto_triple_table hq T.mass_tendsto T.moment_tendsto hbound
  exact ((Complex.continuous_ofReal.tendsto _).comp H).congr' (.of_forall fun i =>
    (levelApproximation_cell_table mark A i).symm)

 
theorem characteristicCascade_indicator_table_limit {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (c : ℂ) (hzero : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) =>
      if mark i x then 1 else 0)) (U : Filter ι) (𝓝 c))
    (T : ∀ k, TableLimit (U : Filter ι) (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0)
      (characteristicCascade U n mark ε hε base (k+1)).label)
    (q : ∀ k, (Fin 3 → (characteristicCascade U n mark ε hε base (k+1)).Cells) → ℝ)
    (hq : ∀ k b, Tendsto (fun i => jointTernaryCells
      ((characteristicCascade U n mark ε hε base (k+1)).label i) b) (U : Filter ι) (𝓝 (q k b))) :
    Tendsto (fun k => indicatorTableCount mark (characteristicCascade U n mark ε hε base (k+1))
      (T k) (q k)) atTop (𝓝 c) :=
  characteristicCascade_counting_limit U n mark ε hε base c _ hzero hc fun k =>
    levelApproximation_tendsto_indicator_table mark _ (T k) (q k) (hq k)

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicCascadeCells.lean
section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17

variable {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
variable (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel n)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

 
theorem cascadeEvaluate_cell_regular
    (μ : Measure Ω) (b : Ω → base.Cells) (v : (CascadeWitnessIndex U n mark ε hε base) → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ μ (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (hn : ∀ j, μ ((fun z => ‖v j z‖) ⁻¹' {((cascadeWitnessData U n mark ε hε base) j).clip}) = 0)
    (hr : ∀ j (e : ℤ), μ ((Complex.re ∘ v j) ⁻¹' {((cascadeWitnessData U n mark ε hε base) j).shiftRe+(e : ℝ)*(((characteristicCascadeStep U n mark ε hε base) j.1).δ/8)}) = 0)
    (hi : ∀ j (e : ℤ), μ ((Complex.im ∘ v j) ⁻¹' {((cascadeWitnessData U n mark ε hε base) j).shiftIm+(e : ℝ)*(((characteristicCascadeStep U n mark ε hε base) j.1).δ/8)}) = 0)
    (k : ℕ) (a : ((characteristicCascade U n mark ε hε base) k).Cells) :
    MeasurableSet {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a} ∧
      μ (frontier {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a}) = 0 := by
  induction k with
  | zero => exact hb a
  | succ k ih =>
    let B z := cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k
    exact ((characteristicCascadeStep U n mark ε hε base) k).part.evaluate_cell_regular (by have := ((characteristicCascadeStep U n mark ε hε base) k).δpos; positivity)
      μ B (fun j => v ⟨k,j⟩) ih (fun j => hv ⟨k,j⟩)
      (fun j => hn ⟨k,j⟩) (fun j e => hr ⟨k,j⟩ e) (fun j e => hi ⟨k,j⟩ e) a

 
theorem cascadeEvaluate_cell_regular_of_joint
    (μ : ProbabilityMeasure Ω) (b : Ω → base.Cells) (v : (CascadeWitnessIndex U n mark ε hε base) → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ (μ : Measure Ω) (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (E : ∀ i, TWord (n i) → Ω)
    (hμ : Tendsto (fun i => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (n i)).1 (ternaryWordMass_mem (n i)).2 (E i))
        (U : Filter ι) (𝓝 μ))
    (he : ∀ j, ∀ᶠ i in (U : Filter ι), v j ∘ E i = ((cascadeWitnessData U n mark ε hε base) j).value i)
    (k : ℕ) (a : ((characteristicCascade U n mark ε hε base) k).Cells) :
    MeasurableSet {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a} ∧
      (μ : Measure Ω) (frontier {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a}) = 0 := by
  have H (j : (CascadeWitnessIndex U n mark ε hε base)) := ((cascadeWitnessData U n mark ε hε base) j).grid.boundary_of_joint E μ hμ (v j) (hv j) (he j)
  exact cascadeEvaluate_cell_regular U n mark ε hε base μ b v hb hv
    (fun j => (H j).1) (fun j e => (H j).2.1 e) (fun j e => (H j).2.2 e) k a

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicJointEmpirical.lean
section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17
open Classical

abbrev EmpiricalTernaryTriple (n : ℕ) := TWord n × TWord n × TWord n

noncomputable def empiricalTernaryWeight {n : ℕ} (z : EmpiricalTernaryTriple n) : ℝ :=
  productAtomMass (fun _ => ternaryBaseMass) z.1 z.2.1 z.2.2

theorem empiricalTernaryWeight_nonneg {n : ℕ} (z : EmpiricalTernaryTriple n) :
    0 ≤ empiricalTernaryWeight z := by
  unfold empiricalTernaryWeight productAtomMass
  exact Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _

theorem empiricalTernaryWeight_total (n : ℕ) :
    ∑ z : EmpiricalTernaryTriple n, empiricalTernaryWeight z = 1 := by
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight]
  simp_rw [ternaryWord_first_marginal]
  exact (ternaryWordMass_mem n).2

noncomputable def tripleEmpiricalProbability {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) : ProbabilityMeasure (Fin 3 → Ω) :=
  empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
    (empiricalTernaryWeight_total n) (fun z => roleWord (A z.1) (A z.2.1) (A z.2.2))

theorem tripleEmpiricalProbability_role {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) (j : Fin 3) :
    (tripleEmpiricalProbability A).map (fun z => z j) =
      empiricalProbability (tensorWordMass ternaryNoiseWeight)
        (ternaryWordMass_mem n).1 (ternaryWordMass_mem n).2 A := by
  unfold tripleEmpiricalProbability
  rw [empiricalProbability_map _ _ _ _ _ (measurable_pi_apply j)]
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  let g (z : EmpiricalTernaryTriple n) := roleWord (A z.1) (A z.2.1) (A z.2.2) j
  change (empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
    (empiricalTernaryWeight_total n) g : Measure Ω) s =
      (empiricalProbability (tensorWordMass ternaryNoiseWeight)
        (ternaryWordMass_mem n).1 (ternaryWordMass_mem n).2 A : Measure Ω) s
  rw [empiricalProbability_apply _ _ _ _ hs,empiricalProbability_apply _ _ _ _ hs]
  congr 1
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight, Function.comp_apply]
  fin_cases j
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A l ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : A l ∈ s
    · simpa only [h,ite_true] using ternaryWord_first_marginal l
    · simp [h]
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A x ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : A x ∈ s
    · simpa only [h,ite_true] using
        (Finset.sum_comm.trans (ternaryWord_middle_marginal x))
    · simp [h]
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    have H (l : TWord n) : (∑ x : TWord n, ∑ y : TWord n,
        if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) =
        ∑ y : TWord n, ∑ x : TWord n,
          if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0 := Finset.sum_comm
    simp_rw [H]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : A y ∈ s
    · simpa only [h,ite_true] using (Finset.sum_comm.trans (ternaryWord_last_marginal y))
    · simp [h]

theorem tripleEmpiricalProbability_cell {n : ℕ} {Ω Y : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) (a : Ω → Y) (b : Fin 3 → Y)
    (hb : MeasurableSet {z : Fin 3 → Ω | ∀ j, a (z j) = b j}) :
    (tripleEmpiricalProbability A : Measure (Fin 3 → Ω)).real {z | ∀ j, a (z j) = b j} =
      jointTernaryCells (a ∘ A) b := by
  change ((tripleEmpiricalProbability A : Measure (Fin 3 → Ω)) _).toReal = _
  unfold tripleEmpiricalProbability
  rw [empiricalProbability_toReal _ _ _ _ hb]
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight, jointTernaryCells]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  have he : (∀ j, a (roleWord (A l) (A x) (A y) j) = b j) ↔
      roleWord ((a ∘ A) l) ((a ∘ A) x) ((a ∘ A) y) = b := by
    rw [funext_iff]
    exact forall_congr' fun j => by fin_cases j <;> rfl
  simp only [mem_ofPred_eq,he]

end Green17.CharacteristicRefinement
end

-- Green17/CharacteristicModelCellMean.lean
section
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Filter Set MeasureTheory
open Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable def modelCellMean {Y : Type*} (μ : Measure Ω) (a : Ω → Y)
    (mark : Set Ω) (y : Y) : ℝ :=
  μ.real ((a ⁻¹' {y}) ∩ mark) / μ.real (a ⁻¹' {y})

theorem modelCellMean_mem {Y : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (mark : Set Ω) (y : Y) :
    0 ≤ modelCellMean μ a mark y ∧ modelCellMean μ a mark y ≤ 1 :=
  CharacteristicRefinement.cell_ratio_mem measureReal_nonneg (measureReal_mono inter_subset_left)

theorem modelCellMean_balance {Y : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (mark : Set Ω) (y : Y) :
    μ.real (a ⁻¹' {y}) * modelCellMean μ a mark y = μ.real ((a ⁻¹' {y}) ∩ mark) := by
  let p := μ.real (a ⁻¹' {y})
  let m := μ.real ((a ⁻¹' {y}) ∩ mark)
  change p*(m/p) = m
  by_cases hp : p = 0
  · have hm : m = 0 := le_antisymm (hp ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    simp [hm]
  · field_simp

private theorem integral_cell_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (v : Y → ℝ) (s : Set Ω) :
    (∫ x in s, v (a x) ∂μ) = ∑ y, (μ.restrict s).real (a ⁻¹' {y}) * v y := by
  have he (x : Ω) : v (a x) = ∑ y : Y, (a ⁻¹' {y}).indicator (fun _ => v y) x := by
    symm
    rw [Finset.sum_eq_single (a x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (v y)).indicator
    ((measurableSet_singleton y).preimage ha))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ ((measurableSet_singleton y).preimage ha),smul_eq_mul]

private theorem integral_mark_cell_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (mark s : Set Ω) (hmark : MeasurableSet mark) :
    (∫ x in s, mark.indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∑ y, (μ.restrict s).real ((a ⁻¹' {y}) ∩ mark) := by
  have he (x : Ω) : mark.indicator (fun _ => (1 : ℝ)) x =
      ∑ y : Y, ((a ⁻¹' {y}) ∩ mark).indicator (fun _ => (1 : ℝ)) x := by
    symm
    rw [Finset.sum_eq_single (a x)]
    · by_cases hx : x ∈ mark <;> simp [hx]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (1 : ℝ)).indicator
    (((measurableSet_singleton y).preimage ha).inter hmark))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ (((measurableSet_singleton y).preimage ha).inter hmark),smul_eq_mul,mul_one]

 
theorem modelCellMean_ae_eq_condExp {Y : Type*} [Fintype Y] [mY : MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (mark : Set Ω) (hmark : MeasurableSet mark) :
    (fun x => modelCellMean μ a mark (a x)) =ᵐ[μ]
      μ[mark.indicator (fun _ => (1 : ℝ)) | mY.comap a] := by
  have hm : mY.comap a ≤ mΩ := ha.comap_le
  have hv : Measurable (modelCellMean μ a mark) := measurable_of_countable _
  have hvSmall : @Measurable Ω ℝ (mY.comap a) _ (fun x => modelCellMean μ a mark (a x)) :=
    hv.comp (fun _ hs => MeasurableSpace.measurableSet_comap.mpr ⟨_,hs,rfl⟩)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hmark)
    (fun _ _ _ => ?_) (fun s hs _ => ?_) hvSmall.stronglyMeasurable.aestronglyMeasurable
  · exact (Integrable.of_bound (hv.comp ha).aestronglyMeasurable 1 <| .of_forall fun x => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (modelCellMean_mem μ a mark (a x)).1]
      exact (modelCellMean_mem μ a mark (a x)).2).integrableOn
  · rw [integral_cell_sum μ a ha, integral_mark_cell_sum μ a ha mark s hmark]
    obtain ⟨B,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    apply Finset.sum_congr rfl
    intro y _
    have hCell := (measurableSet_singleton y).preimage ha
    rw [measureReal_restrict_apply hCell, measureReal_restrict_apply (hCell.inter hmark)]
    by_cases hy : y ∈ B
    · have he : (a ⁻¹' {y}) ∩ a ⁻¹' B = a ⁻¹' {y} := by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
        exact and_iff_left_of_imp (fun h => h.symm ▸ hy)
      have ht : ((a ⁻¹' {y}) ∩ mark) ∩ a ⁻¹' B = (a ⁻¹' {y}) ∩ mark := by
        rw [inter_right_comm,he]
      rw [he,ht,modelCellMean_balance]
    · have he : (a ⁻¹' {y}) ∩ a ⁻¹' B = ∅ := by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun h => hy (h.1 ▸ h.2)
      have ht : ((a ⁻¹' {y}) ∩ mark) ∩ a ⁻¹' B = ∅ := by
        rw [inter_right_comm,he,empty_inter]
      simp [he,ht]

 
theorem modelCellMean_three_role_table {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Ω) (ν : Measure Θ) [IsFiniteMeasure ν]
    (a : Ω → Y) (ha : Measurable a) (mark : Set Ω)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) :
    let Q (x : Θ) : Fin 3 → Y :=
      CharacteristicRefinement.roleWord (a (r₀ x)) (a (r₁ x)) (a (r₂ x))
    (∫ x, modelCellMean μ a mark (a (r₀ x)) * modelCellMean μ a mark (a (r₁ x)) *
      modelCellMean μ a mark (a (r₂ x)) ∂ν) =
      ∑ b : Fin 3 → Y, ν.real (Q ⁻¹' {b}) * ∏ j : Fin 3, modelCellMean μ a mark (b j) := by
  dsimp only
  let Q (x : Θ) : Fin 3 → Y :=
    CharacteristicRefinement.roleWord (a (r₀ x)) (a (r₁ x)) (a (r₂ x))
  have hQ : Measurable Q := by
    apply Measurable.of_eval
    intro j
    fin_cases j
    · exact ha.comp hr₀
    · exact ha.comp hr₁
    · exact ha.comp hr₂
  have H := integral_cell_sum ν Q hQ
    (fun b => ∏ j : Fin 3, modelCellMean μ a mark (b j)) Set.univ
  simpa [Q,CharacteristicRefinement.roleWord,Fin.prod_univ_three] using H

end Green17.CharacteristicModel
end
