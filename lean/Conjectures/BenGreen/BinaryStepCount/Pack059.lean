import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Conjectures.BenGreen.BinaryStepCount.Pack005
import Conjectures.BenGreen.BinaryStepCount.Pack006
import Conjectures.BenGreen.BinaryStepCount.Pack013
import Conjectures.BenGreen.BinaryStepCount.Pack016
import Conjectures.BenGreen.BinaryStepCount.Pack020
import Conjectures.BenGreen.BinaryStepCount.Pack052
import Conjectures.BenGreen.BinaryStepCount.Pack057

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/GaussianHaarClass.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Green17.GaussianPrefix

private theorem pi_const_ac_fin (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ (Measure.pi fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.map_eq
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm.map_eq
    rw [← hm, ← hn]
    exact (h.prod ih).map e.symm.measurable

private theorem pi_const_ac {ι : Type*} [Fintype ι] (μ ν : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : ι => μ) ≪ (Measure.pi fun _ : ι => ν) := by
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e (fun _ => μ),
    ← Measure.pi_map_piCongrLeft e (fun _ => ν)]
  exact (pi_const_ac_fin μ ν h _).map (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).measurable

private theorem stdGaussian_euclidean_eq {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2) := by
  classical
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
  congr 1
  funext x
  exact (EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 x)

theorem stdGaussian_euclidean_ac_volume {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) ≪ volume ∧
    volume ≪ stdGaussian (EuclideanSpace ℝ ι) := by
  rw [stdGaussian_euclidean_eq, ← (PiLp.volume_preserving_toLp ι).map_eq]
  constructor
  · exact (pi_const_ac _ _ (gaussianReal_absolutelyContinuous 0 one_ne_zero)).map
      (PiLp.volume_preserving_toLp ι).measurable
  · exact (pi_const_ac _ _ (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).map
      (PiLp.volume_preserving_toLp ι).measurable

theorem commonDraw_ac_volume {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 < c) :
    commonDraw (ι := ι) c ≪ volume ∧ volume ≪ commonDraw (ι := ι) c := by
  unfold commonDraw
  have hc' := (Real.sqrt_pos.mpr hc).ne'
  have hm : Measurable (fun x : EuclideanSpace ℝ ι => √c • x) := by fun_prop
  obtain ⟨h₁, h₂⟩ := stdGaussian_euclidean_ac_volume (ι := ι)
  have h₁ := h₁.map hm
  have h₂ := h₂.map hm
  have hmap : (volume : Measure (EuclideanSpace ℝ ι)).map (fun x => √c • x) =
      ENNReal.ofReal |(√c ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹| • volume :=
    Measure.map_addHaar_smul volume hc'
  rw [hmap] at h₁ h₂
  have hne : ENNReal.ofReal (|(√c ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹|) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc')))
  exact ⟨h₁.trans Measure.smul_absolutelyContinuous, (Measure.absolutelyContinuous_smul hne).trans h₂⟩

end Green17.GaussianPrefix
end

-- Green17/ProductShiftHitting.lean
section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17.PrefixHitting

theorem sameSetHit_prod_common_add
    {G E : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (μG γG : Measure G) (μE γE : Measure E)
    [IsProbabilityMeasure γG] [IsProbabilityMeasure γE]
    [SigmaFinite μG] [SigmaFinite μE]
    [(μG.prod μE).IsAddLeftInvariant] [(μG.prod μE).InnerRegular]
    [IsLocallyFiniteMeasure (μG.prod μE)]
    (ξG : Measure (G × G × G)) (ξE : Measure (E × E × E))
    [IsProbabilityMeasure ξG] [IsProbabilityMeasure ξE]
    (hG : μG ≪ γG) (hG' : γG ≪ μG)
    (hE : μE ≪ γE) (hE' : γE ≪ μE)
    (hsG : chargesNeighborhoods ξG (0,0,0))
    (hsE : chargesNeighborhoods ξE (0,0,0))
    (B : Set (G × E)) (hm : MeasurableSet B) (hp : 0 < (γG.prod γE) B) :
    0 < ((γG.prod γE).prod (ξG.prod ξE))
      {q | (q.2.1.1 + q.1.1, q.2.2.1 + q.1.2) ∈ B ∧
        (q.2.1.2.1 + q.1.1, q.2.2.2.1 + q.1.2) ∈ B ∧
        (q.2.1.2.2 + q.1.1, q.2.2.2.2 + q.1.2) ∈ B} := by
  let T := (G × G × G) × (E × E × E)
  let W := G × E
  let f : T → W × W × W := fun z =>
    ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  let ξ := (ξG.prod ξE).map f
  have : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hs : chargesNeighborhoods ξ (0,0,0) := by
    have h := chargesNeighborhoods_prod ξG ξE (0,0,0) (0,0,0) hsG hsE
    exact chargesNeighborhoods_map _ f hf.measurable hf _ h
  have HH := sameSetHit_common_add (μG.prod μE) (γG.prod γE) ξ (hG.prod hE)
    (triple_zero_neighborhood ξ hs) B hm hp (hG'.prod hE')
  let D : Set (W × (W × W × W)) := {q |
    q.2.1 + q.1 ∈ B ∧ q.2.2.1 + q.1 ∈ B ∧ q.2.2.2 + q.1 ∈ B}
  have hD : MeasurableSet D := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < ((γG.prod γE).prod ξ) D at HH
  rw [show (γG.prod γE).prod ξ = ((γG.prod γE).prod (ξG.prod ξE)).map (Prod.map id f) by
    simpa [ξ] using (Measure.map_prod_map (γG.prod γE) (ξG.prod ξE) measurable_id hf.measurable),
    Measure.map_apply (measurable_id.prodMap hf.measurable) hD] at HH
  exact HH

end Green17.PrefixHitting
end

-- Green17/GaussianSameSet.lean
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Green17.GaussianPrefix

variable {ι : Type*} [Fintype ι]

 
def role (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3 × ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => x (j,i))

omit [Fintype ι] in
theorem continuous_role (j : Fin 3) : Continuous (role (ι := ι) j) := by
  unfold role
  exact (PiLp.continuous_toLp 2 (β := fun _ : ι => ℝ)).comp
    (continuous_pi fun _ => (EuclideanSpace.proj _).continuous)

omit [Fintype ι] in
@[simp] theorem role_zero (j : Fin 3) :
    role (ι := ι) j 0 = 0 := by ext i; rfl

theorem gaussian_sameSet [DecidableEq ι] (c : ℝ) (hc : 0 < c)
    (S : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (hS : (S - commonCov c).PosSemidef)
    (B : Set (EuclideanSpace ℝ ι)) (hm : MeasurableSet B) (hB : 0 < volume B) :
    0 < multivariateGaussian 0 S
      {x | role 0 x ∈ B ∧ role 1 x ∈ B ∧ role 2 x ∈ B} := by
  let E := EuclideanSpace ℝ ι
  let F := EuclideanSpace ℝ (Fin 3 × ι)
  let γ : Measure E := commonDraw c
  let ξ₀ : Measure F := multivariateGaussian 0 (S - commonCov c)
  let r : F → E × E × E := fun x => (role 0 x,role 1 x,role 2 x)
  let ξ : Measure (E × E × E) := ξ₀.map r
  have hr : Continuous r := (continuous_role 0).prodMk ((continuous_role 1).prodMk (continuous_role 2))
  have : IsProbabilityMeasure γ := commonDraw_isProbability c
  have : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hr.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hga,hag⟩ := commonDraw_ac_volume (ι := ι) c hc
  have hξ₀ : PrefixHitting.chargesNeighborhoods ξ₀ 0 := fun _ hU hu =>
    multivariateGaussian_zero_neighborhood_pos _ (hU.mem_nhds hu)
  have hξ : PrefixHitting.chargesNeighborhoods ξ (0,0,0) := by
    have h := PrefixHitting.chargesNeighborhoods_map ξ₀ r hr.measurable hr 0 hξ₀
    simpa [r] using h
  have hgB : 0 < γ B := by
    by_contra! h
    exact hB.ne' (hag (nonpos_iff_eq_zero.mp h))
  have hp := PrefixHitting.sameSetHit_common_add volume γ ξ hag
    (PrefixHitting.triple_zero_neighborhood ξ hξ) B hm hgB hga
  let D : Set (E × (E × E × E)) :=
    {q | q.2.1 + q.1 ∈ B ∧ q.2.2.1 + q.1 ∈ B ∧ q.2.2.2 + q.1 ∈ B}
  have hD : MeasurableSet D := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < (γ.prod ξ) D at hp
  rw [show γ.prod ξ = (γ.prod ξ₀).map (Prod.map id r) by
    simpa [ξ] using (Measure.map_prod_map γ ξ₀ measurable_id hr.measurable),
    Measure.map_apply (measurable_id.prodMap hr.measurable) hD] at hp
  let C : Set F := {x | role 0 x ∈ B ∧ role 1 x ∈ B ∧ role 2 x ∈ B}
  have hC : MeasurableSet C := (hm.preimage (continuous_role 0).measurable).inter
    ((hm.preimage (continuous_role 1).measurable).inter (hm.preimage (continuous_role 2).measurable))
  change 0 < multivariateGaussian 0 S C
  rw [← common_residual_split c hc.le S hS, Measure.map_apply (by fun_prop) hC]
  convert hp using 2
  ext q
  have hadd (j : Fin 3) : role j (repeatMap q.1 + q.2) = role j q.2 + q.1 := by
    ext i
    change q.1 i + q.2 (j,i) = q.2 (j,i) + q.1 i
    exact add_comm _ _
  change (role 0 (repeatMap q.1 + q.2) ∈ B ∧ _ ∧ _) ↔ _
  simp only [hadd]
  rfl

end Green17.GaussianPrefix
end

-- Green17/PairedPrefixHitting.lean
section
open MeasureTheory Set
open scoped ENNReal
namespace Green17.PrefixHitting

theorem sameSetHit_product_of_common_splits
    {G E : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (μG γG : Measure G) (μE γE : Measure E)
    [IsProbabilityMeasure γG] [IsProbabilityMeasure γE] [SigmaFinite μG] [SigmaFinite μE]
    [(μG.prod μE).IsAddLeftInvariant] [(μG.prod μE).InnerRegular]
    [IsLocallyFiniteMeasure (μG.prod μE)]
    (ξG : Measure (G × G × G)) (ξE : Measure (E × E × E))
    [IsProbabilityMeasure ξG] [IsProbabilityMeasure ξE]
    (hG : μG ≪ γG) (hG' : γG ≪ μG) (hE : μE ≪ γE) (hE' : γE ≪ μE)
    (hsG : chargesNeighborhoods ξG (0,0,0)) (hsE : chargesNeighborhoods ξE (0,0,0))
    (B : Set (G × E)) (hm : MeasurableSet B) (hp : 0 < (γG.prod γE) B) :
    0 < (((γG.prod ξG).map (fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1))).prod
      ((γE.prod ξE).map (fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1))))
      {q | (q.1.1,q.2.1) ∈ B ∧ (q.1.2.1,q.2.2.1) ∈ B ∧ (q.1.2.2,q.2.2.2) ∈ B} := by
  let FG : G × (G × G × G) → G × G × G := fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)
  let FE : E × (E × E × E) → E × E × E := fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)
  have hg : Measurable FG := by dsimp [FG]; fun_prop
  have he : Measurable FE := by dsimp [FE]; fun_prop
  let T : Set ((G × G × G) × (E × E × E)) :=
    {q | (q.1.1,q.2.1) ∈ B ∧ (q.1.2.1,q.2.2.1) ∈ B ∧ (q.1.2.2,q.2.2.2) ∈ B}
  have hT : MeasurableSet T := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < (((γG.prod ξG).map FG).prod ((γE.prod ξE).map FE)) T
  rw [Measure.map_prod_map _ _ hg he]
  let f : ((G×E) × ((G×G×G)×(E×E×E))) → _ :=
    fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2))
  have hf : MeasurePreserving f ((γG.prod γE).prod (ξG.prod ξE)) ((γG.prod ξG).prod (γE.prod ξE)) :=
    measurePreserving_interleave γG γE ξG ξE
  rw [← hf.map_eq,Measure.map_map (hg.prodMap he) hf.measurable,
    Measure.map_apply ((hg.prodMap he).comp hf.measurable) hT]
  exact sameSetHit_prod_common_add μG γG μE γE ξG ξE hG hG' hE hE' hsG hsE B hm hp

end Green17.PrefixHitting
end

-- Green17/PhaseGaussianPrefix.lean
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Green17.PrefixHitting

theorem map_roles_of_common_split {K W : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure K) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (law : Measure W) (D : K → W) (hD : Continuous D)
    (r : W →+ (K × K × K)) (hr : Continuous r)
    (hdiag : ∀ x, r (D x) = (x,x,x))
    (hLaw : (μ.prod ν).map (fun q => D q.1 + q.2) = law) :
    law.map r = (μ.prod (ν.map r)).map (fun q =>
      (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)) := by
  rw [← hLaw,Measure.map_map hr.measurable (by fun_prop)]
  rw [show μ.prod (ν.map r) = (μ.prod ν).map (Prod.map id r) by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν measurable_id hr.measurable]
  rw [Measure.map_map (by fun_prop) (measurable_id.prodMap hr.measurable)]
  congr 1
  funext q
  simp only [Function.comp_apply,map_add,hdiag]
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

open PhaseHaar GaussianPrefix

variable {G S B ι : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
  [Fintype ι] [DecidableEq ι]

noncomputable def allPhaseRoles (F : G →+ (S → B)) (L : Set (Fin 3 → S)) :
    phaseDual (phaseResonance F L) →+ (phaseDual (⊥ : AddSubgroup G) ×
      phaseDual (⊥ : AddSubgroup G) × phaseDual (⊥ : AddSubgroup G)) :=
  (phaseRole F L 0).prod ((phaseRole F L 1).prod (phaseRole F L 2))

omit [Countable G] in
theorem continuous_allPhaseRoles (F : G →+ (S → B)) (L : Set (Fin 3 → S)) :
    Continuous (allPhaseRoles F L) := by
  have hf (j : Fin 3) : Continuous (phaseRole F L j) := by
    unfold phaseRole
    exact continuous_pullbackPhase _ _ _ _
  change Continuous (fun x => (phaseRole F L 0 x,phaseRole F L 1 x,phaseRole F L 2 x))
  exact (hf 0).prodMk ((hf 1).prodMk (hf 2))

def allGaussianRoles :
    EuclideanSpace ℝ (Fin 3 × ι) →+ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  toFun x := (role 0 x,role 1 x,role 2 x)
  map_zero' := by simp
  map_add' x y := by
    have hr (j : Fin 3) : role j (x+y) = role j x + role j y := by ext k; rfl
    simp [hr]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_allGaussianRoles : Continuous (allGaussianRoles (ι := ι)) :=
  (continuous_role 0).prodMk ((continuous_role 1).prodMk (continuous_role 2))

theorem phase_gaussian_sameSet
    (F : G →+ (S → B)) (hF : Function.Injective F)
    (L : Set (Fin 3 → S)) (hL : ∀ s, (fun _ => s) ∈ L)
    (c : ℝ) (hc : 0 < c) (cov : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ)
    (hcov : (cov - commonCov c).PosSemidef)
    (W : Set (phaseDual (⊥ : AddSubgroup G) × EuclideanSpace ℝ ι)) (hW : MeasurableSet W)
    (hpos : 0 < ((phaseHaar (⊥ : AddSubgroup G)).prod (commonDraw (ι := ι) c)) W) :
    0 < (((phaseHaar (phaseResonance F L)).map (allPhaseRoles F L)).prod
      ((multivariateGaussian 0 cov).map allGaussianRoles))
        {q | (q.1.1,q.2.1) ∈ W ∧ (q.1.2.1,q.2.2.1) ∈ W ∧ (q.1.2.2,q.2.2.2) ∈ W} := by
  let γG := phaseHaar (⊥ : AddSubgroup G)
  let γE := commonDraw (ι := ι) c
  let lawG := phaseHaar (phaseResonance F L)
  let lawE := multivariateGaussian 0 cov
  let νE := multivariateGaussian 0 (cov - commonCov c)
  let rG := allPhaseRoles F L
  let rE := allGaussianRoles (ι := ι)
  let νG' := lawG.map rG
  let νE' := νE.map rE
  have : IsProbabilityMeasure γE := commonDraw_isProbability c
  have hrG : Continuous rG := continuous_allPhaseRoles F L
  have hrE : Continuous rE := continuous_allGaussianRoles
  have : IsProbabilityMeasure νG' :=
    (Measure.isProbabilityMeasure_map_iff hrG.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νE' :=
    (Measure.isProbabilityMeasure_map_iff hrE.measurable.aemeasurable).mpr inferInstance
  have hsG : chargesNeighborhoods νG' (0,0,0) := by
    have h := chargesNeighborhoods_map lawG rG hrG.measurable hrG 0
      (phaseHaar_charges_zero (phaseResonance F L))
    simpa only [map_zero, Prod.zero_eq_mk] using h
  have hsE : chargesNeighborhoods νE' (0,0,0) := by
    have h := chargesNeighborhoods_map νE rE hrE.measurable hrE 0
      (fun U hU hu => multivariateGaussian_zero_neighborhood_pos _ (hU.mem_nhds hu))
    simpa only [map_zero, Prod.zero_eq_mk] using h
  obtain ⟨he,he'⟩ := commonDraw_ac_volume (ι := ι) c hc
  have hgTransfer := map_roles_of_common_split γG lawG lawG (phaseDiagonal F hF L hL)
    (continuous_pullbackPhase _ _ _ _) rG hrG
    (fun x => by
      change (phaseRole F L 0 (phaseDiagonal F hF L hL x),
        phaseRole F L 1 (phaseDiagonal F hF L hL x),phaseRole F L 2 (phaseDiagonal F hF L hL x)) = _
      simp only [phaseRole_diagonal]) (map_phase_common_add F hF L hL)
  have heTransfer := map_roles_of_common_split γE νE lawE (repeatMap (J := Fin 3) (ι := ι))
    repeatMap.continuous rE hrE
    (fun _ => rfl) (common_residual_split c hc.le cov hcov)
  change 0 < ((lawG.map rG).prod (lawE.map rE)) _
  rw [hgTransfer,heTransfer]
  exact sameSetHit_product_of_common_splits γG γG volume γE νG' νE' .rfl .rfl he' he hsG hsE W hW hpos

end Green17.PrefixHitting
end

-- Green17/TernaryProjectedHeadLaw.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]

 
theorem RoleProjectedCatalogue_headLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b) :
    ∃ μ : Measure (EuclideanSpace ℝ J), ∃ ρ : Measure (EuclideanSpace ℝ (Fin 3 × J)),
      IsProbabilityMeasure ρ ∧ μ.IsOpenPosMeasure ∧ (∀ O : Set (EuclideanSpace ℝ (Fin 3 × J)), O ∈ 𝓝 0 → 0 < ρ O) ∧
      (μ.prod ρ).map (fun q => Green17.GaussianPrefix.repeatMap q.1 + q.2) =
        (ν.map (fun x => toLp 2 (fun p : Fin 3 × J =>
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))) :
            Measure (EuclideanSpace ℝ (Fin 3 × J))) := by
  let idx (p : Fin 3 × J) := ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1
  change ∃ μ : Measure (EuclideanSpace ℝ J), ∃ ρ : Measure (EuclideanSpace ℝ (Fin 3 × J)),
      IsProbabilityMeasure ρ ∧ μ.IsOpenPosMeasure ∧ (∀ O : Set (EuclideanSpace ℝ (Fin 3 × J)), O ∈ 𝓝 0 → 0 < ρ O) ∧
      (μ.prod ρ).map (fun q => Green17.GaussianPrefix.repeatMap q.1 + q.2) =
        (ν.map (fun x => toLp 2 (fun p => x (idx p))) : Measure (EuclideanSpace ℝ (Fin 3 × J)))
  rw [hν (Fin 3 × J) idx]
  have hc : 0 < (1/2 : ℝ)^b := by positivity
  have hfloor := RoleProjectedCatalogue_finiteHeadFloor S U D A v m R n b f hb
  let C : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
    Matrix.of (primitiveListCovariance _ U
      ((ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R)) ∘ idx)
      (fun p => ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
        (RoleProjectedLabel.family S U D A v m R) (idx p)))
  refine ⟨Green17.GaussianPrefix.commonDraw ((1/2 : ℝ)^b),
    multivariateGaussian 0 (C - Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^b)), inferInstance,
    Green17.GaussianPrefix.commonDraw_open_pos _ hc, ?_, ?_⟩
  · exact fun _ hO => Green17.GaussianPrefix.multivariateGaussian_zero_neighborhood_pos _ hO
  · exact Green17.GaussianPrefix.common_residual_split _ hc.le _ hfloor

 
theorem RoleProjectedCatalogue_headLaw_positive (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b)
    (O : Set (EuclideanSpace ℝ (Fin 3 × J))) (hO : IsOpen O)
    (z : EuclideanSpace ℝ J) (hz : Green17.GaussianPrefix.repeatMap z ∈ O) :
    0 < (ν.map (fun x => toLp 2 (fun p : Fin 3 × J =>
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))) :
            Measure (EuclideanSpace ℝ (Fin 3 × J))) O := by
  obtain ⟨μ,ρ,hprob,hμ,hρ,he⟩ := RoleProjectedCatalogue_headLaw S U D A v m R ν hν n b f hb
  rw [← he]
  let T (q : EuclideanSpace ℝ J × EuclideanSpace ℝ (Fin 3 × J)) :=
    Green17.GaussianPrefix.repeatMap q.1 + q.2
  have hT : Continuous T := (Green17.GaussianPrefix.repeatMap.continuous.comp continuous_fst).add continuous_snd
  have h : T ⁻¹' O ∈ 𝓝 (z,0) :=
    (hO.preimage hT).mem_nhds (by simpa [T] using hz)
  obtain ⟨V,W,hV,hVz,hW,hW0,hVW⟩ := mem_nhds_prod_iff'.mp h
  have hpp : 0 < (μ.prod ρ) (V ×ˢ W) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hV.measure_pos μ ⟨z,hVz⟩).ne' (hρ W (hW.mem_nhds hW0)).ne'
  rw [Measure.map_apply hT.measurable hO.measurableSet]
  exact hpp.trans_le (measure_mono hVW)

end Green17.PhaseHaar
end

-- Green17/TernaryProjectedPrefixHitting.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Topology ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting Green17.GaussianPrefix

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def projectedFiniteHead (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n)
    (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin 3 × J) :=
  toLp 2 (fun p => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))

 
theorem RoleProjectedCatalogue_finiteHead_independent
    (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n) :
    IndepFun (projectedFiniteHead S U D A v m R n f)
      (fun (x : ℕ → ℝ) (z : K × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n z.1) z.2))
      (ν : Measure (ℕ → ℝ)) := by
  let Q (x : RoleProjectedHead S U D A v m R n × Fin 3 → ℝ) :=
    toLp 2 (fun z : Fin 3 × J => x (f z.2,z.1))
  have hQ : Continuous Q := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_apply _)
  exact (RoleProjectedCatalogue_independent S U hU D A v m R ν hν n).comp hQ.measurable measurable_id

variable {G L B : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]

 
theorem RoleProjectedCatalogue_phaseRaw_sameSet (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b a : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b)
    (F : G →+ (L → B)) (hF : Function.Injective F)
    (P : Set (Fin 3 → L)) (hP : ∀ s, (fun _ => s) ∈ P)
    (β : Measure (Fin a → Fin 3)) [SFinite β]
    (W : Set ((phaseDual (⊥ : AddSubgroup G) × EuclideanSpace ℝ J) × (Fin a → Fin 3)))
    (hW : MeasurableSet W)
    (hpos : 0 < (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β) W) :
    0 < ((((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
      (((ν : Measure (ℕ → ℝ)).map (projectedFiniteHead S U D A v m R n f)).map
        allGaussianRoles)).prod
        (Measure.pi (fun _ : Fin a => (ternaryPhaseProbability : Measure ternaryPhaseSupport))))
      {q | ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0) ∈ W ∧
        ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1) ∈ W ∧
        ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2) ∈ W} := by
  let γ := phaseHaar (⊥ : AddSubgroup G)
  let c : ℝ := (1/2)^b
  let idx (p : Fin 3 × J) := ternaryMixedRoleLabel
    (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1
  let C : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
    Matrix.of (primitiveListCovariance _ U
      (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R) ∘ idx)
      (fun j => ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
        (RoleProjectedLabel.family S U D A v m R) (idx j)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : (C - commonCov c).PosSemidef :=
    RoleProjectedCatalogue_finiteHeadFloor S U D A v m R n b f hb
  have hm : (ν : Measure (ℕ → ℝ)).map (projectedFiniteHead S U D A v m R n f) =
      multivariateGaussian 0 C := hν (Fin 3 × J) idx
  have := commonDraw_isProbability (ι := J) c
  have hac : (stdGaussian (EuclideanSpace ℝ J)) ≪ commonDraw c :=
    stdGaussian_euclidean_ac_volume.1.trans (commonDraw_ac_volume c hc).2
  rw [hm]
  let X (j : Fin 3) (q : (phaseDual (⊥ : AddSubgroup G) × phaseDual (⊥ : AddSubgroup G)
      × phaseDual (⊥ : AddSubgroup G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) :=
    if j = 0 then (q.1.1,q.2.1) else if j = 1 then (q.1.2.1,q.2.2.1) else (q.1.2.2,q.2.2.2)
  have hall (p : Fin 3 → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
    refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
    intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let Y (j : Fin 3) (q : Fin a → ternaryPhaseSupport) := fun i => (q i).val j
  have hX (V : Set _) (hV : MeasurableSet V) (hp : 0 < (γ.prod (stdGaussian (EuclideanSpace ℝ J))) V) :
      0 < (((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
        ((multivariateGaussian 0 C).map allGaussianRoles)) {q | ∀ j, X j q ∈ V} := by
    have hpos' : 0 < (γ.prod (commonDraw c)) V := by
      by_contra! hz
      exact hp.ne' ((Measure.AbsolutelyContinuous.rfl.prod hac) (nonpos_iff_eq_zero.mp hz))
    have h := phase_gaussian_sameSet F hF P hP c hc C hC V hV hpos'
    simpa [hall,X] using h
  have hY (w : Fin a → Fin 3) :
      0 < (Measure.pi (fun _ : Fin a => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
        {q | ∀ j, Y j q = w} := by
    rw [show _ = (1/6 : ℝ≥0∞)^a from ternaryRawPrefix_diagonal_mass a w]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (1/6 : ℝ≥0∞) ≠ 0))
  simpa [hall,X,Y] using
    (sameSetHit_prod_discreteDiagonal _ β _ _ X Y hX hY W hW hpos)

end Green17.PhaseHaar
end

-- Green17/NestedProjectedIdentity.lean
section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

include hU in

 
theorem RoleProjectedCatalogue_ae_in_window
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (l : RoleProjectedLabel S U D A v m R) (j : Fin 3)
    (d : {d : ℕ // 0 < d}) (hd : RoleProjectedLabel.degree S U D A v m R l = d.val)
    (c : Fin (R.size n d.val) → ℝ)
    (hc : gradeClass _ U d.val
      (transportGradeFamilies (fun i => S i × Fin 2) hd (RoleProjectedLabel.family S U D A v m R l))
      = ∑ a, c a • gradeClass _ U d.val (R.head n d.val a)) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), x (ternaryMixedRoleLabel l j) =
      ∑ a, c a * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) := by
  classical
  let J := Unit ⊕ Fin (R.size n d.val)
  let f : J → RoleProjectedLabel S U D A v m R :=
    Sum.elim (fun _ => l) (fun a => RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩)
  let b : J → ℝ := Sum.elim (fun _ => 1) (fun a => -c a)
  let D' := RoleProjectedLabel.degree S U D A v m R
  let B' := RoleProjectedLabel.family S U D A v m R
  have hf (a : J) : D' (f a) = d.val := by
    cases a
    · exact hd
    · rfl
  have hz : ∑ a, b a • gradeClass _ U d.val
      (transportGradeFamilies (fun i => S i × Fin 2) (hf a) (B' (f a))) = 0 := by
    change (∑ a : J, _) = _
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique,b,Sum.elim_inl,one_smul]
    change gradeClass _ U d.val (transportGradeFamilies (fun i => S i × Fin 2) hd (B' l)) +
      (∑ a : Fin (R.size n d.val), (-c a) • gradeClass _ U d.val (R.head n d.val a)) = 0
    rw [hc]
    simp only [neg_smul,Finset.sum_neg_distrib,add_neg_cancel]
  have H := ternaryMixedRole_linearIdentity_ae S U hU D' B' ν hν j d.val f hf b hz
  filter_upwards [H] with x hx
  rw [Fintype.sum_sum_type] at hx
  simp only [Fintype.sum_unique,b,f,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,Finset.sum_neg_distrib] at hx
  linarith

include hU in

 
theorem exists_nestedProjectedIdentities (hm : ∀ d, Monotone (m · d))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∃ C : ∀ n l, n ≤ l → ∀ d : PositiveDegree, Fin (R.size n d.val) → Fin (R.size l d.val) → ℝ,
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n l (h : n ≤ l) d a j,
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
        ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
  classical
  have hC (n l : ℕ) (h : n ≤ l) (d : PositiveDegree) (a : Fin (R.size n d.val)) :=
    R.head_span l d.val _ ((ternaryRolePrefix_mono S U d.val (v d.val) (hm d.val h))
      (R.head_mem n d.val a))
  choose C hC using hC
  refine ⟨C,?_⟩
  have H (n l : ℕ) (d : PositiveDegree) (a : Fin (R.size n d.val)) (j : Fin 3) :
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ h : n ≤ l,
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
        ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
    by_cases h : n ≤ l
    · have hh := RoleProjectedCatalogue_ae_in_window S U hU D A v m R ν hν l
        (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j d rfl (C n l h d a) (hC n l h d a)
      filter_upwards [hh] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  have H' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n l d a j h,
      x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
      ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
    simp only [ae_all_iff]
    intro n l d a j h
    exact (H n l d a j).mono (fun _ hx => hx h)
  exact H'.mono (fun _ hx n l h d a j => hx n l d a j h)

end Green17.PhaseHaar
end

-- Green17/ProjectedGaussianPath.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

abbrev GaussianHeadCoefficients := ∀ n l, n ≤ l → ∀ d : PositiveDegree,
  Fin (R.size n d.val) → Fin (R.size l d.val) → ℝ

noncomputable def gaussianHeadTransition (C : GaussianHeadCoefficients S U D A v m R)
    (n l : ℕ) (h : n ≤ l) (z : RoleProjectedHead S U D A v m R l → ℝ)
    (k : RoleProjectedHead S U D A v m R n) : ℝ :=
  ∑ b, C n l h k.1 k.2 b * z ⟨k.1,b⟩

theorem measurable_gaussianHeadTransition (C : GaussianHeadCoefficients S U D A v m R)
    (n l : ℕ) (h : n ≤ l) : Measurable (gaussianHeadTransition S U D A v m R C n l h) := by
  apply Measurable.of_eval
  intro k
  exact Finset.measurable_sum _ fun b _ => measurable_const.mul (measurable_pi_apply (⟨k.1,b⟩ : RoleProjectedHead S U D A v m R l))

def gaussianHeadPath (j : Fin 3) (x : ℕ → ℝ) (n : ℕ)
    (k : RoleProjectedHead S U D A v m R n) : ℝ :=
  x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n k) j)

theorem measurable_gaussianHeadPath (j : Fin 3) : Measurable (gaussianHeadPath S U D A v m R j) :=
  Measurable.of_eval fun n => Measurable.of_eval fun k => measurable_pi_apply _

 
theorem exists_gaussianHeadPath_compatible (hU : (U : Filter ℕ) ≤ atTop)
    (hm : ∀ d, Monotone (m · d)) (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∃ C : GaussianHeadCoefficients S U D A v m R,
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ j,
        gaussianHeadPath S U D A v m R j x ∈ compatibleHeadPaths (gaussianHeadTransition S U D A v m R C) := by
  obtain ⟨C,hC⟩ := exists_nestedProjectedIdentities S U hU D A v m R hm ν hν
  refine ⟨C,hC.mono ?_⟩
  intro x hx j n l h
  funext k
  exact (hx n l h k.1 k.2 j).symm

variable (C : GaussianHeadCoefficients S U D A v m R)

noncomputable abbrev GaussianCompatibleHeadPath := compatibleHeadPaths (gaussianHeadTransition S U D A v m R C)

noncomputable def gaussianCompatibleHeadFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (GaussianCompatibleHeadPath S U D A v m R C)) :=
  compatibleHeadFiltration _ (measurable_gaussianHeadTransition S U D A v m R C)

theorem gaussianCompatibleHeadFiltration_exhausts :
    (⨆ n, gaussianCompatibleHeadFiltration S U D A v m R C n) =
      (inferInstance : MeasurableSpace (GaussianCompatibleHeadPath S U D A v m R C)) :=
  compatibleHeadFiltration_exhausts _ _

end Green17.PhaseHaar
end

-- Green17/ProjectedGaussianTerminal.lean
section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

 
theorem gaussianHeadPath_sameMarginal_at (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (n : ℕ) (j l : Fin 3) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j x n)) =
      ((ν : Measure (ℕ → ℝ)).map (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R l x n)) := by
  classical
  obtain ⟨e,_⟩ := exists_projectedHead_finiteEquiv S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n (originalWindowSizes_cutoff n)
  let J := RoleProjectedBoundedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq _
  let b (x : EuclideanSpace ℝ J) (a : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n) := x (e.symm a)
  have hb : Measurable b := Measurable.of_eval fun a => (PiLp.continuous_apply _ _ _).measurable
  let Q (p : Fin 3) (x : ℕ → ℝ) : EuclideanSpace ℝ J :=
    toLp 2 (fun a => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n (e a)) p))
  have hQ (p : Fin 3) : Measurable (Q p) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  have he (p : Fin 3) : (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R p x n) = b ∘ Q p := by
    funext x a
    simp [b,Q,gaussianHeadPath]
  have hq (p : Fin 3) : (ν : Measure (ℕ → ℝ)).map (Q p) = stdGaussian (EuclideanSpace ℝ J) :=
    RoleProjectedCatalogue_finiteHead_roleLaw S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n e.toEmbedding p
  rw [he j,he l,← Measure.map_map hb (hQ j),← Measure.map_map hb (hQ l),hq j,hq l]

 
theorem exists_gaussianTerminal (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν) :
    ∃ C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R,
    ∃ X : Fin 3 → (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C,
      (∀ j, Measurable (X j)) ∧
      (∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) ∧
      ∀ j l, (ν : Measure (ℕ → ℝ)).map (X j) = (ν : Measure (ℕ → ℝ)).map (X l) := by
  obtain ⟨C,hC⟩ := exists_gaussianHeadPath_compatible S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R hU originalWindowSizes_mono ν hν
  let r := gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C
  have hr := measurable_gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C
  let z : compatibleHeadPaths r := ⟨fun _ _ => 0,fun n l h => by
    funext a
    simp [r,gaussianHeadTransition]⟩
  have H (j : Fin 3) := exists_compatibleHeadLift r hr (ν : Measure (ℕ → ℝ))
    (gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) (measurable_gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) z
    (hC.mono fun _ hx => hx j)
  choose X hX hXa using H
  refine ⟨C,X,hX,hXa,?_⟩
  intro j l
  have : IsProbabilityMeasure ((ν : Measure (ℕ → ℝ)).map (X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν : Measure (ℕ → ℝ)).map (X l)) :=
    (Measure.isProbabilityMeasure_map_iff (hX l).aemeasurable).mpr inferInstance
  apply compatibleHead_measure_ext r hr
  intro n
  rw [Measure.map_map (measurable_compatibleHead r n) (hX j),
      Measure.map_map (measurable_compatibleHead r n) (hX l)]
  have HE (p : Fin 3) : compatibleHead r n ∘ X p =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R p x n) := (hXa p).mono fun _ hx => congrFun hx n
  rw [Measure.map_congr (HE j),Measure.map_congr (HE l)]
  exact gaussianHeadPath_sameMarginal_at S U D A R hU ν hν n j l

noncomputable def gaussianTerminalOriginal (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k)
    (z : GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) (k : K) : ℝ :=
  let n := max (D k) (Encodable.encode k + 1)
  ∑ j, R.coeff n k j * z.val n ⟨⟨D k,hD k⟩,j⟩

theorem measurable_gaussianTerminalOriginal (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) : Measurable (gaussianTerminalOriginal S U D A R C hD) := by
  apply Measurable.of_eval
  intro k
  unfold gaussianTerminalOriginal
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_pi_apply (⟨⟨D k,hD k⟩,j⟩ : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R
      (max (D k) (Encodable.encode k + 1)))).comp
    (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) _)

noncomputable def gaussianTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) (k : K) : ℝ :=
  gaussianTerminalOriginal S U D A R C hD z k -
    ∑ j, R.coeff n k j * z.val n ⟨⟨D k,hD k⟩,j⟩

theorem measurable_gaussianTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (gaussianTerminalTail S U D A R C hD n) := by
  apply Measurable.of_eval
  intro k
  refine ((measurable_pi_apply k).comp (measurable_gaussianTerminalOriginal S U D A R C hD)).sub ?_
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_pi_apply (⟨⟨D k,hD k⟩,j⟩ : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n)).comp
    (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n)

theorem gaussianTerminalOriginal_actual (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (j : Fin 3) (X : (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C)
    (hX : (Subtype.val ∘ X) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ k,
      gaussianTerminalOriginal S U D A R C hD (X x) k =
        x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R k) j) := by
  filter_upwards [hX,originalWindow_recovers_ae S U D A R hU hD ν hν] with x hx hrec
  intro k
  let n := max (D k) (Encodable.encode k + 1)
  change (∑ a, R.coeff n k a * (X x).val n ⟨⟨D k,hD k⟩,a⟩) = _
  change (X x).val = _ at hx
  rw [hx]
  exact (hrec n k j (Nat.le_max_left _ _) ((Nat.lt_succ_self _).trans_le (Nat.le_max_right _ _))).symm

theorem gaussianTerminalTail_actual (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (j : Fin 3) (X : (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C)
    (hX : (Subtype.val ∘ X) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k,
      gaussianTerminalTail S U D A R C hD n (X x) k =
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n k) j) := by
  filter_upwards [hX,gaussianTerminalOriginal_actual S U D A R C hD hU ν hν j X hX,
    RoleProjectedCatalogue_split_ae S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R hD ν hν] with x hx hbase hsplit
  intro n k
  unfold gaussianTerminalTail
  change (X x).val = _ at hx
  rw [hbase k,hx,hsplit n k j]
  simp only [gaussianHeadPath]
  abel

 
theorem gaussianTerminal_jointHead_independent (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (X : Fin 3 → (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (n : ℕ) (j : Fin 3) :
    IndepFun (fun (x : ℕ → ℝ) (l : Fin 3) => (X l x).val n)
      (gaussianTerminalTail S U D A R C hD n ∘ X j) (ν : Measure (ℕ → ℝ)) := by
  let Q : (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n × Fin 3 → ℝ) →
      (Fin 3 → RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ) := fun z l a => z (a,l)
  let T : (K × Fin 3 → ℝ) → (K → ℝ) := fun z a => z (a,j)
  have hQ : Measurable Q := Measurable.of_eval fun l => Measurable.of_eval fun a => measurable_pi_apply _
  have hT : Measurable T := Measurable.of_eval fun a => measurable_pi_apply _
  have hi := (RoleProjectedCatalogue_independent S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n).comp hQ hT
  have hX' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ l,
      (Subtype.val ∘ X l) x = gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R l x := by
    simp only [ae_all_iff]
    exact hX
  apply hi.congr
  · filter_upwards [hX'] with x hx
    funext l a
    have he := congrFun (congrFun (hx l) n) a
    exact he.symm
  · filter_upwards [gaussianTerminalTail_actual S U D A R C hD hU ν hν j (X j) (hX j)] with x hx
    funext a
    exact (hx n a).symm

 
noncomputable def gaussianObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ) × (K → ℝ)) (k : K) : ℝ :=
  (∑ j, R.coeff n k j * z.1 ⟨⟨D k,hD k⟩,j⟩) + z.2 k

theorem measurable_gaussianObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (gaussianObserveSplit S U D A R hD n) := by
  refine Measurable.of_eval fun k => Measurable.add ?_ ((measurable_pi_apply k).comp measurable_snd)
  refine Finset.measurable_sum (f := fun a (z : (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ) × (K → ℝ)) =>
    R.coeff n k a * z.1 ⟨⟨D k,hD k⟩,a⟩) Finset.univ ?_
  intro a _
  apply Measurable.mul measurable_const
  exact
    ((measurable_pi_apply (⟨⟨D k,hD k⟩,a⟩ : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n)).comp measurable_fst)

theorem gaussianObserveSplit_recovers (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) (n : ℕ) (z : GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) :
    gaussianObserveSplit S U D A R hD n (z.val n,gaussianTerminalTail S U D A R C hD n z) =
      gaussianTerminalOriginal S U D A R C hD z := by
  funext k
  unfold gaussianObserveSplit gaussianTerminalTail
  simp only [Prod.fst, Prod.snd]
  linarith

end Green17.PhaseHaar
end
