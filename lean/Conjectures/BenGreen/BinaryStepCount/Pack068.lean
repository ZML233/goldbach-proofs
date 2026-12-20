import Mathlib.MeasureTheory.Function.FactorsThrough
import Conjectures.BenGreen.BinaryStepCount.Pack051
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack061
import Conjectures.BenGreen.BinaryStepCount.Pack066
import Conjectures.BenGreen.BinaryStepCount.Pack067

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CharacteristicModelReconstruction.lean
section
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Filter Set MeasureTheory

variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]

 
def labelFiltration {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x) : Filtration ℕ mΩ where
  seq k := MeasurableSpace.comap (a k) (inferInstance : MeasurableSpace (Y k))
  le' k := (ha k).comap_le
  mono' := monotone_nat_of_le_succ fun k => by
    have he : a k = π k ∘ a (k+1) := (funext (hcoh k)).symm
    conv_lhs => rw [he]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hπ k).comap_le

 
theorem nested_modelCellMean_three_role_limit {Y : ℕ → Type*}
    [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (mark : Set Ω) (hmark : MeasurableSet mark)
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ) :
    let ℱ := labelFiltration a ha π hπ hcoh
    let G := μ[mark.indicator (fun _ => (1 : ℝ)) | ⨆ k, ℱ k]
    StronglyMeasurable[⨆ k, ℱ k] G ∧ (∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∫ x, G x ∂μ) = μ.real mark ∧
    Tendsto (fun k => ∫ x, modelCellMean μ (a k) mark (a k (r₀ x)) *
      modelCellMean μ (a k) mark (a k (r₁ x)) *
      modelCellMean μ (a k) mark (a k (r₂ x)) ∂ν) atTop
      (𝓝 (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν)) := by
  dsimp only
  let ℱ := labelFiltration a ha π hπ hcoh
  let g := mark.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g μ := (integrable_const _).indicator hmark
  have h0 : ∀ᵐ x ∂μ, 0 ≤ g x := .of_forall fun x => by by_cases hx : x ∈ mark <;> simp [g,hx]
  have h1 : ∀ᵐ x ∂μ, g x ≤ 1 := .of_forall fun x => by by_cases hx : x ∈ mark <;> simp [g,hx]
  obtain ⟨hG,hInt,hLim⟩ := martingale_three_role_limit μ ν g ℱ r₀ r₁ r₂
    hr₀ hr₁ hr₂ hm₀ hm₁ hm₂ hg h0 h1
  refine ⟨stronglyMeasurable_condExp,hG,hInt.trans ?_,?_⟩
  · simp [g,integral_indicator_const _ hmark,smul_eq_mul]
  · apply hLim.congr
    intro k
    apply integral_congr_ae
    have H := modelCellMean_ae_eq_condExp μ (a k) (ha k) mark hmark
    have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ) :
        ∀ᵐ x ∂ν, modelCellMean μ (a k) mark (a k (r x)) = μ[g | ℱ k] (r x) := by
      have hm' : ∀ᵐ y ∂ν.map r, modelCellMean μ (a k) mark (a k y) = μ[g | ℱ k] y := by
        rw [hm]
        exact H
      exact ae_of_ae_map hr.aemeasurable hm'
    filter_upwards [pull hr₀ hm₀,pull hr₁ hm₁,pull hr₂ hm₂] with x hA hB hC
    rw [← hA,← hB,← hC]

end Green17.CharacteristicModel
end

-- Green17/PositiveTerminalCounts.lean
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Green17.PrefixHitting

 
theorem tripleIntegral_pos_of_sameSet {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Fin 3 → Ω → A) (hY : ∀ j, Measurable (Y j))
    (hHit : ∀ Q : Set A, MeasurableSet Q → 0 < μ Q →
      0 < ν {ω | ∀ j, Y j ω ∈ Q})
    (f : A → ℝ) (hf : Measurable f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < ∫ x, f x ∂μ) :
    0 < ∫ x, f (Y 0 x) * f (Y 1 x) * f (Y 2 x) ∂ν := by
  have hbound (x : A) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall hbound)
  let D : Set A := {x | 0 < f x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf
  have hSupp : Function.support f = D := by
    ext x
    exact ⟨fun h => lt_of_le_of_ne (h01 x).1 (Ne.symm h), fun h => ne_of_gt h⟩
  have hpD : 0 < μ D := by
    rw [← hSupp]
    exact (integral_pos_iff_support_of_nonneg (fun x => (h01 x).1) hi).mp hp
  let P (ω : Ω) := f (Y 0 ω) * f (Y 1 ω) * f (Y 2 ω)
  have hP : Measurable P := ((hf.comp (hY 0)).mul (hf.comp (hY 1))).mul (hf.comp (hY 2))
  have hP0 (ω : Ω) : 0 ≤ P ω :=
    mul_nonneg (mul_nonneg (h01 _).1 (h01 _).1) (h01 _).1
  have hP1 (ω : Ω) : ‖P ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hP0 ω)]
    exact (mul_le_mul (mul_le_mul (h01 _).2 (h01 _).2 (h01 _).1 zero_le_one)
      (h01 _).2 (h01 _).1 (by positivity)).trans_eq (by norm_num)
  have hPi : Integrable P ν :=
    (integrable_const (1:ℝ)).mono' hP.aestronglyMeasurable (.of_forall hP1)
  apply (integral_pos_iff_support_of_nonneg hP0 hPi).2
  apply (hHit D hD hpD).trans_le (measure_mono ?_)
  intro x hx
  exact (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)).ne'

end Green17.PrefixHitting
end

-- Green17/MarkedCharacteristicTransfer.lean
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.CharacteristicModel
open Green17.PrefixHitting

 
theorem marked_characteristic_count_pos {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableSingletonClass (Y n)]
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 3 → X × Bool)) [IsProbabilityMeasure ν]
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (a : ∀ n, X → Y n) (ha : ∀ n, Measurable (a n))
    (π : ∀ n, Y (n+1) → Y n) (hπ : ∀ n, Measurable (π n))
    (hcoh : ∀ n x, π n (a (n+1) x) = a n x)
    (hHit : ∀ Q : Set X, MeasurableSet Q → 0 < (μ.map Prod.fst) Q →
      0 < ν {z | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < μ.real (Prod.snd ⁻¹' ({true} : Set Bool))) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n => ∫ z,
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 0).1) *
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 1).1) *
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 2).1) ∂ν)
      atTop (𝓝 L) := by
  let mark : Set (X × Bool) := Prod.snd ⁻¹' ({true} : Set Bool)
  have hmark : MeasurableSet mark := measurable_snd (measurableSet_singleton _)
  let b := fun n => a n ∘ (Prod.fst : X × Bool → X)
  have hb (n : ℕ) : Measurable (b n) := (ha n).comp measurable_fst
  let F := labelFiltration b hb π hπ (fun n x => hcoh n x.1)
  let g := μ[mark.indicator (fun _ => (1:ℝ)) | ⨆ n, F n]
  obtain ⟨hgm,hg01,hgint,hlim⟩ := nested_modelCellMean_three_role_limit μ ν mark hmark
    b hb π hπ (fun n x => hcoh n x.1) (fun z => z 0) (fun z => z 1) (fun z => z 2)
    (measurable_pi_apply 0) (measurable_pi_apply 1) (measurable_pi_apply 2) (hRole 0) (hRole 1) (hRole 2)
  have hle : (⨆ n, F n) ≤ MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance := by
    apply iSup_le
    intro n
    change MeasurableSpace.comap (b n) inferInstance ≤ _
    unfold b
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ha n).comap_le
  have hgm' : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance] g :=
    StronglyMeasurable.mono hgm hle
  obtain ⟨f,hf,hfEq⟩ := hgm'.exists_eq_measurable_comp
  let c (x : X) := max 0 (min 1 (f x))
  have hc : Measurable c := measurable_const.max (measurable_const.min hf.measurable)
  have hc01 (x : X) : c x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have he : (c ∘ Prod.fst : X × Bool → ℝ) =ᵐ[μ] g := by
    filter_upwards [hg01] with z hz
    change c z.1 = g z
    have hge : g z = f z.1 := congrFun hfEq z
    change 0 ≤ g z ∧ g z ≤ 1 at hz
    change max 0 (min 1 (f z.1)) = g z
    rw [← hge,min_eq_right hz.2,max_eq_right hz.1]
  have : IsProbabilityMeasure (μ.map (Prod.fst : X × Bool → X)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hμc : 0 < ∫ x, c x ∂μ.map Prod.fst := by
    rw [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    exact (integral_congr_ae he).trans hgint ▸ hpos
  have hνc := tripleIntegral_pos_of_sameSet (μ.map Prod.fst) ν
    (fun j x => (x j).1) (fun j => measurable_fst.comp (measurable_pi_apply j)) hHit c hc hc01 hμc
  have hpull (j : Fin 3) : ∀ᵐ z ∂ν, c (z j).1 = g (z j) := by
    have H : ∀ᵐ z ∂ν.map (fun x => x j), c z.1 = g z := by
      rw [hRole j]
      exact he
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable H
  have hInt : (∫ z, c (z 0).1 * c (z 1).1 * c (z 2).1 ∂ν) =
      ∫ z, g (z 0) * g (z 1) * g (z 2) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hpull 0,hpull 1,hpull 2] with z h0 h1 h2
    rw [h0,h1,h2]
  exact ⟨_,hInt ▸ hνc,hlim⟩

 
theorem marked_hitting_from_unmarkedLaw {X A Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure (X × Bool)) (ν : Measure (Fin 3 → X × Bool))
    (α : Measure A) (η : Measure Ω)
    (Y : Fin 3 → Ω → A) (hY : ∀ j, Measurable (Y j))
    (f : A → X) (hf : Measurable f)
    (hμ : α.map f = μ.map Prod.fst)
    (hν : η.map (fun z j => f (Y j z)) = ν.map (fun z j => (z j).1))
    (hHit : ∀ Q : Set A, MeasurableSet Q → 0 < α Q → 0 < η {z | ∀ j, Y j z ∈ Q})
    (Q : Set X) (hQ : MeasurableSet Q) (hp : 0 < (μ.map Prod.fst) Q) :
    0 < ν {z | ∀ j, (z j).1 ∈ Q} := by
  have hα : 0 < α (f ⁻¹' Q) := by
    rw [← Measure.map_apply hf hQ,hμ]
    exact hp
  let E := {x : Fin 3 → X | ∀ j, x j ∈ Q}
  have hE : MeasurableSet E := by
    have he : E = ⋂ j : Fin 3, (fun z : Fin 3 → X => z j) ⁻¹' Q := by
      ext x
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun _ => measurable_pi_apply _ hQ
  have h1 : Measurable (fun (z : Ω) j => f (Y j z)) :=
    Measurable.of_eval fun j => hf.comp (hY j)
  have h2 : Measurable (fun (z : Fin 3 → X × Bool) j => (z j).1) :=
    Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)
  change 0 < ν ((fun z j => (z j).1) ⁻¹' E)
  rw [← Measure.map_apply h2 hE,← hν,Measure.map_apply h1 hE]
  exact hHit (f ⁻¹' Q) (hf hQ) hα

end Green17.CharacteristicModel
end

-- Green17/CharacteristicTerminalContradiction.lean
section
open MeasureTheory Filter Set
open scoped Topology
namespace Green17.CharacteristicModel
open Green17.CharacteristicRefinement

 
theorem characteristicCascade_ne_zero_of_marked_terminal {I : Type}
    (U : Ultrafilter I) (n : I → ℕ) (mark : ∀ i, TWord (n i) → Bool)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hzero : Tendsto ε atTop (𝓝 0))
    (base : CharacteristicLevel n) (c : ℂ)
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) => if mark i x then 1 else 0))
      (U : Filter I) (𝓝 c))
    {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)]
    [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 3 → X × Bool)) [IsProbabilityMeasure ν]
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (a : ∀ k, X → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (hHit : ∀ Q : Set X, MeasurableSet Q → 0 < (μ.map Prod.fst) Q →
      0 < ν {z | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < μ.real (Prod.snd ⁻¹' ({true} : Set Bool)))
    (hTables : ∀ k, Tendsto (fun i => selfTernaryCorr
        (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i))
        (U : Filter I) (𝓝 (Complex.ofReal (∫ z,
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 0).1) *
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 1).1) *
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 2).1) ∂ν)))) :
    0 < c.re := by
  obtain ⟨L,hL,hlim⟩ := marked_characteristic_count_pos μ ν hRole a ha π hπ hcoh hHit hpos
  have hm := characteristicCascade_counting_limit U n mark ε hε base c _ hzero hc hTables
  have hlim' := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  have he : c = Complex.ofReal L := tendsto_nhds_unique hm hlim'
  rw [he,Complex.ofReal_re]
  exact hL

end Green17.CharacteristicModel
end

-- Green17/CascadeCountingClosure.lean
section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement CharacteristicModel

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)

abbrev MarkedCascadeLimit (α : Type*) := Fin 3 → ((α → ℂ) × Bool)

noncomputable def cascadeLimitMarginal
    (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base))) :
    ProbabilityMeasure (((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool) := ξ.map (fun z => z 0)

theorem cascadeLimit_role_eq (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base)))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ)) (a : Fin 3) :
    ξ.map (fun z => z a) = cascadeLimitMarginal N U mark ε hε base ξ := by
  have H (j : Fin 3) := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ
      (continuous_apply j)).congr'
    (.of_forall fun n => tripleEmpiricalProbability_role (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)) j)
  exact tendsto_nhds_unique (H a) (H 0)

theorem cascadeLimit_marginal_tendsto (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base)))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ)) :
    Tendsto (fun n => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (N n)).1 (ternaryWordMass_mem (N n)).2 (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 (cascadeLimitMarginal N U mark ε hε base ξ)) :=
  (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ (continuous_apply 0)).congr'
    (.of_forall fun n => tripleEmpiricalProbability_role (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)) 0)

set_option maxHeartbeats 900000 in

 
theorem cascadePositive_of_unmarked_hitting
    (b : base.Cells) (hb : ∀ n w, base.label n w = b)
    (hzero : Tendsto ε atTop (𝓝 0))
    (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base)))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ))
    (c : ℂ) (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (N i) => if mark i x then 1 else 0))
      (U : Filter ℕ) (𝓝 c))
    (hHit : ∀ Q : Set ((CascadeWitnessIndex U N mark ε hε base) → ℂ), MeasurableSet Q →
      0 < ((cascadeLimitMarginal N U mark ε hε base ξ : Measure (((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool)).map Prod.fst) Q →
      0 < (ξ : Measure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base))) {z : MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base) | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < (cascadeLimitMarginal N U mark ε hε base ξ : Measure (((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool)).real (Prod.snd ⁻¹' ({true} : Set Bool))) :
    0 < c.re := by
  classical
  let Ω := ((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool
  let μ := cascadeLimitMarginal N U mark ε hε base ξ
  let Y (k : ℕ) := ((characteristicCascade U N mark ε hε base) (k+1)).Cells
  letI (k : ℕ) : Fintype (Y k) := inferInstanceAs (Fintype (((characteristicCascade U N mark ε hε base) (k+1)).Cells))
  letI (k : ℕ) : MeasurableSpace (Y k) := ⊤
  letI (k : ℕ) : MeasurableSingletonClass (Y k) := ⟨fun _ => trivial⟩
  let a (k : ℕ) (v : (CascadeWitnessIndex U N mark ε hε base) → ℂ) : Y k := cascadeEvaluate U N mark ε hε base b v (k+1)
  let p (k : ℕ) : Y (k+1) → Y k := characteristicCascadeProject U N mark ε hε base (k+1)
  have hReg (k : ℕ) (y : Y k) := cascadeEvaluate_cell_regular_of_joint U N mark ε hε base μ
    (fun _ : Ω => b) (fun j z => z.1 j)
    (fun b' => by by_cases e : b = b' <;> simp [e])
    (fun j => (continuous_apply j).comp continuous_fst)
    (fun n w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)) (cascadeLimit_marginal_tendsto N U mark ε hε base ξ hξ)
    (fun j => (modifiedCascadeWitness_eventually N U mark ε hε base j).mono (fun _ h => funext h)) (k+1) y
  have ha (k : ℕ) : Measurable (a k) := by
    intro s hs
    let e : ((CascadeWitnessIndex U N mark ε hε base) → ℂ) → Ω := fun v => (v,false)
    have he : Measurable e := measurable_id.prodMk measurable_const
    have H (y : Y k) : MeasurableSet {v | a k v = y} := he (hReg k y).1
    have hE : a k ⁻¹' s = ⋃ y : s, {v | a k v = y.val} := by
      ext v
      simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨a k v,h⟩,rfl⟩,fun ⟨y,h⟩ => h.symm ▸ y.property⟩
    rw [hE]
    exact MeasurableSet.iUnion fun y => H y.val
  have hRole (a : Fin 3) : (ξ : Measure (Fin 3 → Ω)).map (fun z => z a) = (μ : Measure Ω) :=
    congrArg ProbabilityMeasure.toMeasure (cascadeLimit_role_eq N U mark ε hε base ξ hξ a)
  refine characteristicCascade_ne_zero_of_marked_terminal U N mark ε hε hzero base c hc
    (μ : Measure Ω) (ξ : Measure (Fin 3 → Ω)) hRole a ha p
    (fun _ => measurable_of_finite _) (fun k v => cascadeEvaluate_coherent U N mark ε hε base b v (k+1))
    hHit hpos ?_
  intro k
  exact levelApproximation_of_joint_marked mark ((characteristicCascade U N mark ε hε base) (k+1)) (modifiedCascadeWitness N U mark ε hε base) (a k) (ha k)
    ((modifiedCascadeLabel_eventually N U mark ε hε base (k+1)).mono (fun n h w => by
      simpa only [hb] using h w)) μ ξ hξ
    (cascadeLimit_role_eq N U mark ε hε base ξ hξ) (fun y => (hReg k y).2)

end Green17.PhaseHaar
end

-- Green17/TernaryUltrafilterPositivity.lean
section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement CharacteristicModel

def trivialCharacteristicLevel {N : ℕ → ℕ} : CharacteristicLevel N where
  Cells := Unit
  finiteCells := inferInstance
  label := fun _ _ => ()

set_option maxHeartbeats 1700000 in

 
theorem ternaryUltrafilter_positive
    (N : ℕ → ℕ) (U : Ultrafilter ℕ)
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (mark : ∀ i, TWord (N i) → Bool) (α : ℝ) (hα : 0 < α)
    (hDense : ∀ᶠ i in (U : Filter ℕ),
      α ≤ ∑ x : TWord (N i), if mark i x then tensorWordMass ternaryNoiseWeight x else 0)
    (c : ℂ) (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (N i) => if mark i x then 1 else 0))
      (U : Filter ℕ) (𝓝 c)) :
    0 < c.re := by
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b : CharacteristicLevel N := trivialCharacteristicLevel
  let J := CascadeWitnessIndex U N mark e he b
  let A := cascadePhaseArray N U mark e he b
  obtain ⟨r,hr⟩ := exists_boundedPhase_retraction N (U : Filter ℕ)
  obtain ⟨ν,hν⟩ := exists_cascadeJointLimit N U mark e he b r
  let R := cascadeMarkedReadout N U mark e he b r
  let ξ := ν.map R
  let μ := cascadeLimitMarginal N U mark e he b ξ
  let W := modifiedCascadeWitness N U mark e he b
  have hR : Continuous R := continuous_cascadeMarkedReadout N U mark e he b r
  have hξ := cascadeMarkedReadout_tendsto N U mark e he b r ν hν
  have hMarg := cascadeLimit_marginal_tendsto N U mark e he b ξ hξ
  refine cascadePositive_of_unmarked_hitting N U mark e he b () (fun _ _ => rfl) h0 ξ hξ c hc ?_ ?_
  · intro Q hQ hp
    let j₀ := progressionCountingRole.symm 0
    have hσ : progressionCountingRole j₀ = 0 := progressionCountingRole.apply_symm_apply 0
    have hRole := congrArg ProbabilityMeasure.toMeasure (cascadeLimit_role_eq N U mark e he b ξ hξ j₀)
    have hm : (ξ : Measure (MarkedCascadeLimit J)).map (fun z => z j₀) = (μ : Measure ((J → ℂ) × Bool)) := hRole
    have hp' : 0 < (ν : Measure _) {z | cascadeRoleReadout N U mark e he b r z 0 ∈ Q} := by
      change 0 < ((μ : Measure ((J → ℂ) × Bool)).map Prod.fst) Q at hp
      rw [← hm, Measure.map_map measurable_fst (measurable_pi_apply j₀),
        Measure.map_apply (measurable_fst.comp (measurable_pi_apply j₀)) hQ] at hp
      change 0 < ((ν : Measure _).map R) _ at hp
      rw [Measure.map_apply hR.measurable ((measurable_fst.comp (measurable_pi_apply j₀)) hQ)] at hp
      change 0 < (ν : Measure _) {z | cascadeRoleReadout N U mark e he b r z (progressionCountingRole j₀) ∈ Q} at hp
      rwa [hσ] at hp
    have hHit := cascadeUnmarkedLaw_sameSet N U mark e he b r hN hU hGrow hr ν hν Q hQ hp'
    let B : Set (MarkedCascadeLimit J) := {z | ∀ j, (z j).1 ∈ Q}
    have hB : MeasurableSet B := by
      rw [show B = ⋂ j : Fin 3, (fun z : MarkedCascadeLimit J => (z j).1) ⁻¹' Q from Set.ofPred_forall _]
      exact MeasurableSet.iInter fun j => (measurable_fst.comp (measurable_pi_apply j)) hQ
    change 0 < ((ν : Measure _).map R) B
    rw [Measure.map_apply hR.measurable hB]
    exact hHit
  · let G : Set ((J → ℂ) × Bool) := Prod.snd ⁻¹' {true}
    have hG : IsClopen G := (isClopen_discrete ({true} : Set Bool)).preimage continuous_snd
    have hLim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hMarg (show (μ : Measure _ ) (frontier G) = 0 by simp [hG.frontier_eq])
    have hReal := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ((J → ℂ) × Bool)) G)).comp hLim
    change 0 < ((μ : Measure ((J → ℂ) × Bool)) G).toReal
    apply hα.trans_le
    refine ge_of_tendsto hReal ?_
    filter_upwards [hDense] with i hi
    change α ≤ ((empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (N i)).1 (ternaryWordMass_mem (N i)).2
      (fun w => (W i w,mark i w)) : Measure ((J → ℂ) × Bool)) G).toReal
    rw [empiricalProbability_toReal _ _ _ _ hG.1.measurableSet]
    refine hi.trans_eq ?_
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : mark i x = true <;> simp [G,hx]

end Green17.PhaseHaar
end

-- Green17/FinalCounting.lean
section
open Filter
open scoped Topology
namespace Green17
open PhaseHaar CharacteristicRefinement

theorem diagonalIncludedSupersaturation : DiagonalIncludedSupersaturation := by
  by_contra h
  obtain ⟨α,hα,N,hN,A,hBad⟩ := bad_sequence_of_not_diagonalIncluded h
  let d (i : ℕ) := N (i+1)
  let sets (i : ℕ) := A (i+1)
  let V : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hd (i : ℕ) : 0 < d i := (Nat.zero_lt_succ i).trans_le (hN (i+1))
  have hg : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    exact hi.trans ((Nat.le_succ i).trans (hN (i+1)))
  let mark (i : ℕ) := markF3 (sets i)
  have hDense : ∀ᶠ i in (V : Filter ℕ), α ≤
      ∑ x : TWord (d i), if mark i x then tensorWordMass ternaryNoiseWeight x else 0 := by
    apply Filter.Eventually.of_forall
    intro i
    change α ≤ ∑ x : TWord (d i), if markF3 (sets i) x then _ else 0
    rw [markF3_density]
    exact (le_div_iff₀ (by positivity : 0 < (3 : ℝ)^d i)).mpr (hBad (i+1)).1
  let f (i : ℕ) := (numRestrictedAPsWithDiagonal (sets i) : ℝ) / (6 : ℝ)^d i
  have hUpper (i : ℕ) : f i ≤ 1 / (((i+1 : ℕ) : ℝ)+1) :=
    ((div_lt_iff₀ (by positivity : 0 < (6 : ℝ)^d i)).mpr (hBad (i+1)).2).le
  have hPos (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hSmall : Tendsto (fun i : ℕ => 1 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
  have hFin : Tendsto f atTop (𝓝 0) := squeeze_zero hPos hUpper hSmall
  have hCorr : Tendsto (fun i => selfTernaryCorr (fun x : TWord (d i) => if mark i x then 1 else 0))
      (V : Filter ℕ) (𝓝 0) := by
    have H := (Complex.continuous_ofReal.tendsto 0).comp (hFin.mono_left hV)
    rw [Complex.ofReal_zero] at H
    exact H.congr' (.of_forall fun i => (selfTernaryCorr_markF3 (sets i)).symm)
  have hh := ternaryUltrafilter_positive d V hd hV (hg.mono_left hV) mark α hα hDense 0 hCorr
  simpa using hh

theorem fixedDensityCounting : CountingClaim :=
  countingClaim_of_diagonalIncluded diagonalIncludedSupersaturation

end Green17
end
