import Mathlib.Probability.Independence.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack005
import Conjectures.BenGreen.BinaryStepCount.Pack006
import Conjectures.BenGreen.BinaryStepCount.Pack052
import Conjectures.BenGreen.BinaryStepCount.Pack054
import Conjectures.BenGreen.BinaryStepCount.Pack059

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/IndependentHeadProducts.lean
section
open MeasureTheory ProbabilityTheory
namespace Green17.PrefixHitting

 
theorem indepFun_product_heads_tails
    {Ω Ξ H T I J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H]
    [MeasurableSpace T] [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (p : Ω → H) (t : Ω → T) (q : Ξ → I) (s : Ξ → J)
    (hp : Measurable p) (ht : Measurable t) (hq : Measurable q) (hs : Measurable s)
    (h0 : IndepFun p t μ) (h1 : IndepFun q s ν) :
    IndepFun (fun x : Ω × Ξ => (p x.1,q x.2)) (fun x => (t x.1,s x.2)) (μ.prod ν) := by
  let A := μ.map p
  let B := μ.map t
  let C := ν.map q
  let D := ν.map s
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure D := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hA : μ.map (fun x => (p x,t x)) = A.prod B := h0.map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable
  have hC : ν.map (fun x => (q x,s x)) = C.prod D := h1.map_prod_eq_prod_map_map hq.aemeasurable hs.aemeasurable
  let f : Ω → H × T := fun x => (p x,t x)
  let g : Ξ → I × J := fun x => (q x,s x)
  let e : (H × T) × (I × J) → (H × I) × (T × J) :=
    fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have he : MeasurePreserving e ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) :=
    Green17.measurePreserving_interleave A B C D
  apply (indepFun_iff_map_prod_eq_prod_map_map
    ((hp.comp measurable_fst).prodMk (hq.comp measurable_snd)).aemeasurable
    ((ht.comp measurable_fst).prodMk (hs.comp measurable_snd)).aemeasurable).2
  change (μ.prod ν).map (e ∘ Prod.map f g) =
    ((μ.prod ν).map (Prod.map p q)).prod ((μ.prod ν).map (Prod.map t s))
  rw [← Measure.map_map he.measurable ((hp.prodMk ht).prodMap (hq.prodMk hs)),
    ← Measure.map_prod_map μ ν (hp.prodMk ht) (hq.prodMk hs), hA,hC,
    ← Measure.map_prod_map μ ν hp hq, ← Measure.map_prod_map μ ν ht hs]
  exact he.map_eq

end Green17.PrefixHitting
end

-- Green17/IndependentObservedHitting.lean
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PrefixHitting

 
theorem sameSetHit_of_independent_observations
    {M Ω : Type*} [mM : MeasurableSpace M] [mΩ : MeasurableSpace Ω]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mM) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mM)
    (X : Fin 3 → Ω → M) (hXm : ∀ j, MeasurePreserving (X j) ν μ)
    (P T H : ℕ → Type*) [∀ n, MeasurableSpace (P n)] [∀ n, MeasurableSpace (T n)]
    [∀ n, MeasurableSpace (H n)]
    (p : ∀ n, M → P n) (t : ∀ n, M → T n) (q : ∀ n, Ω → H n)
    (hp : ∀ n, Measurable (p n)) (ht : ∀ n, Measurable (t n)) (hq : ∀ n, Measurable (q n))
    (hFp : ∀ n, F n = MeasurableSpace.comap (p n) inferInstance)
    (hJq : ∀ n, J n = MeasurableSpace.comap (q n) inferInstance)
    (s : ∀ n, Fin 3 → H n → P n) (hs : ∀ n j, Measurable (s n j))
    (hsel : ∀ n j, (p n) ∘ X j = (s n j) ∘ q n)
    (hmarg : ∀ n, IndepFun (p n) (t n) μ) (hjoint : ∀ n j, IndepFun (q n) ((t n) ∘ X j) ν)
    (hHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set M) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (V : ∀ n, Set (P n × T n)) (hV : ∀ n, MeasurableSet (V n))
    (hrec : ∀ n, ∀ᵐ x ∂μ, (p n x,t n x) ∈ V n ↔ x ∈ D) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  refine sameSetHit_of_prefix_conditionals μ ν F J hF X (fun j => (hXm j).measurable)
    ?_ hHit D hD hpos ?_
  · intro n j
    rw [hFp,hJq]
    intro B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(s n j) ⁻¹' B, hs n j hB, ?_⟩
    change (s n j ∘ q n) ⁻¹' B = (p n ∘ X j) ⁻¹' B
    rw [hsel]
  · intro n j
    rw [hFp,hJq]
    let f := Dᶜ.indicator (fun _ : M => (1:ℝ))
    let g := (V n)ᶜ.indicator (fun _ => (1:ℝ))
    have hf : Integrable f μ := (integrable_const _).indicator hD.compl
    have hg : StronglyMeasurable g :=
      (measurable_const.indicator ((hV n).compl)).stronglyMeasurable
    have he : (fun x => g (p n x,t n x)) =ᵐ[μ] f := by
      filter_upwards [hrec n] with x hx
      classical
      simp [g,f,Set.indicator_apply,hx]
    have he' := ae_of_ae_map (hXm j).measurable.aemeasurable (by rwa [(hXm j).map_eq] :
      ∀ᵐ x ∂ν.map (X j), g (p n x,t n x) = f x)
    have h := condExp_jointHead_eq_marginal ν μ (X j) (hXm j) (q n) (hq n)
      (p n) (hp n) (t n) (ht n) (s n j) (hs n j) (hsel n j) (hmarg n) (hjoint n j)
      g hg (hf.congr he.symm)
    have hL : (fun x => g (p n (X j x),t n (X j x))) =ᵐ[ν]
        (X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) := by
      filter_upwards [he'] with x hx
      classical
      simpa [f, Set.indicator_apply] using hx
    have hR := ae_of_ae_map (hXm j).measurable.aemeasurable
      (show ∀ᵐ x ∂ν.map (X j), (μ[(fun x => g (p n x,t n x)) | MeasurableSpace.comap (p n) inferInstance]) x =
        (μ[f | MeasurableSpace.comap (p n) inferInstance]) x by
        rw [(hXm j).map_eq]
        exact condExp_congr_ae he)
    exact (condExp_congr_ae hL.symm).trans (h.trans hR)

end Green17.PrefixHitting
end

-- Green17/PhaseRawGaussianTerminal.lean
section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

abbrev PhaseMargin := phaseDual (⊥ : AddSubgroup G)
abbrev PhaseJoint := phaseDual (phaseResonance F P)

noncomputable abbrev GaussianTerm (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) :=
  GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C

abbrev ProductTerminalMargin (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) :=
  ((PhaseMargin (G := G) × GaussianTerm S U D A R C) × (ℕ → Fin 3))

abbrev ProductTerminalJoint :=
  ((PhaseJoint F P × (ℕ → ℝ)) × (ℕ → ternaryPhaseSupport))

noncomputable def productTerminalJointLaw (ν : ProbabilityMeasure (ℕ → ℝ)) :
    Measure (ProductTerminalJoint F P) :=
  ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw

instance productTerminalJointProbability (ν : ProbabilityMeasure (ℕ → ℝ)) :
    IsProbabilityMeasure (productTerminalJointLaw F P ν) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (phaseResonance F P)).prod
    (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw))

noncomputable def productTerminalMarginalLaw (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (γ : Measure (GaussianTerm S U D A R C)) :
    Measure (ProductTerminalMargin S U D A R (G := G) C) :=
  ((phaseHaar (⊥ : AddSubgroup G)).prod γ).prod rawMarginalWordLaw

instance productTerminalMarginalProbability (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (γ : Measure (GaussianTerm S U D A R C)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (productTerminalMarginalLaw S U D A R (G := G) C γ) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (⊥ : AddSubgroup G)).prod γ).prod rawMarginalWordLaw))

noncomputable def productTerminalRole (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (j : Fin 3) :
    ProductTerminalJoint F P → ProductTerminalMargin S U D A R (G := G) C :=
  Prod.map (Prod.map (phaseRole F P j) (X j)) (rawWordRole j)

theorem measurePreserving_productTerminalRole (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (γ : Measure (GaussianTerm S U D A R C))
    [IsProbabilityMeasure γ] (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C)
    (hX : ∀ j, MeasurePreserving (X j) (ν : Measure (ℕ → ℝ)) γ)
    (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P) (j : Fin 3) :
    MeasurePreserving (productTerminalRole S U D A R F P C X j) (productTerminalJointLaw F P ν)
      (productTerminalMarginalLaw S U D A R (G := G) C γ) := by
  have hφ : MeasurePreserving (phaseRole F P j) (phaseHaar (phaseResonance F P))
      (phaseHaar (⊥ : AddSubgroup G)) :=
    ⟨(continuous_pullbackPhase _ _ _ _).measurable,map_phaseRole_haar F hF P hP j⟩
  exact (hφ.prod (hX j)).prod (measurePreserving_rawWordRole j)

abbrev ProductTerminalHead (n : ℕ) :=
  (PhaseMargin (G := G) × (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ)) × (Fin n → Fin 3)

abbrev ProductTerminalTail (n : ℕ) := (K → ℝ) × ({i : ℕ // n ≤ i} → Fin 3)

noncomputable def productTerminalHead (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (n : ℕ) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalHead S U D A R (G := G) n :=
  Prod.map (Prod.map id (compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n)) (rawPrefix n)

theorem measurable_productTerminalHead (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (n : ℕ) :
    Measurable (productTerminalHead S U D A R (G := G) C n) :=
  (measurable_id.prodMap (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n)).prodMap
    (measurable_rawPrefix n)

noncomputable def productTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) (n : ℕ) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalTail (K := K) n :=
  Prod.map (gaussianTerminalTail S U D A R C hD n ∘ Prod.snd) (rawTail n)

theorem measurable_productTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (productTerminalTail S U D A R (G := G) C hD n) :=
  ((measurable_gaussianTerminalTail S U D A R C hD n).comp measurable_snd).prodMap (measurable_rawTail n)

noncomputable def productTerminalTransition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (n l : ℕ) (h : n ≤ l) :
    ProductTerminalHead S U D A R (G := G) l → ProductTerminalHead S U D A R (G := G) n :=
  Prod.map (Prod.map id (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C n l h)) (rawPrefixTransition n l h)

theorem measurable_productTerminalTransition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (n l : ℕ) (h : n ≤ l) : Measurable (productTerminalTransition S U D A R (G := G) C n l h) :=
  (measurable_id.prodMap (measurable_gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C n l h)).prodMap
    (measurable_rawPrefixTransition n l h)

theorem productTerminalHead_transition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (n l : ℕ) (h : n ≤ l) :
    productTerminalHead S U D A R (G := G) C n =
      productTerminalTransition S U D A R (G := G) C n l h ∘ productTerminalHead S U D A R (G := G) C l := by
  funext p
  change ((p.1.1,p.1.2.val n),rawPrefix n p.2) =
    ((p.1.1,gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C n l h (p.1.2.val l)),rawPrefix n p.2)
  rw [p.1.2.property n l h]

theorem productTerminalHead_exhausts (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) :
    (⨆ n, MeasurableSpace.comap (productTerminalHead S U D A R (G := G) C n) inferInstance) =
      (inferInstance : MeasurableSpace (ProductTerminalMargin S U D A R (G := G) C)) :=
  observations_prod_exhaust _ _
    (observations_prod_exhaust _ _ observations_id_exhaust
      (compatibleHeadFiltration_exhausts _ (measurable_gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C))) rawPrefix_exhaust

end Green17.PhaseHaar
end

-- Green17/TerminalJointObservations.lean
section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

noncomputable def productTerminalJointHead (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (n : ℕ) (x : ProductTerminalJoint F P)
    (j : Fin 3) : ProductTerminalHead S U D A R (G := G) n :=
  productTerminalHead S U D A R C n (productTerminalRole S U D A R F P C X j x)

theorem productTerminalJointHead_transition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (n l : ℕ) (h : n ≤ l) :
    productTerminalJointHead S U D A R F P C X n =
      (fun f j => productTerminalTransition S U D A R (G := G) C n l h (f j)) ∘
      productTerminalJointHead S U D A R F P C X l := by
  funext x j
  exact congrFun (productTerminalHead_transition S U D A R (G := G) C n l h)
    (productTerminalRole S U D A R F P C X j x)

theorem productTerminalJointHead_indep (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (hU : (U : Filter ℕ) ≤ atTop) (hD : ∀ k, 0 < D k) (n : ℕ) (j : Fin 3) :
    IndepFun (productTerminalJointHead S U D A R F P C X n)
      (productTerminalTail S U D A R C hD n ∘ productTerminalRole S U D A R F P C X j)
      (productTerminalJointLaw F P ν) := by
  let p (φ : PhaseJoint F P) (j : Fin 3) := phaseRole F P j φ
  let g (x : ℕ → ℝ) (j : Fin 3) := (X j x).val n
  let t := gaussianTerminalTail S U D A R C hD n ∘ X j
  let raw (x : {i : ℕ // n ≤ i} → ternaryPhaseSupport) (i : {i : ℕ // n ≤ i}) := rawRole j (x i)
  have hp : Measurable p := Measurable.of_eval fun _ => (continuous_pullbackPhase _ _ _ _).measurable
  have hg : Measurable g := Measurable.of_eval fun j =>
    (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n).comp (hXm j)
  have ht : Measurable t := (measurable_gaussianTerminalTail S U D A R C hD n).comp (hXm j)
  have hr : Measurable raw := Measurable.of_eval fun i => (measurable_rawRole j).comp (measurable_pi_apply i)
  have ha := indepFun_product_heads_tails (phaseHaar (phaseResonance F P)) (ν : Measure (ℕ → ℝ))
    p (fun _ => ()) g t hp measurable_const hg ht (indepFun_const_right p ())
    (gaussianTerminal_jointHead_independent S U D A R C hD hU ν hν X hX n j)
  have ha' := ha.comp measurable_id measurable_snd
  have hb := (infiniteRawPrefix_independent (ternaryPhaseProbability : Measure ternaryPhaseSupport) n).comp
    measurable_id hr
  let e (z : ((Fin 3 → PhaseMargin (G := G)) ×
      (Fin 3 → RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ)) × (Fin n → ternaryPhaseSupport))
      (l : Fin 3) : ProductTerminalHead S U D A R (G := G) n :=
    ((z.1.1 l,z.1.2 l),fun i => rawRole l (z.2 i))
  have he : Measurable e := by
    apply Measurable.of_eval
    intro l
    refine (((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst))).prodMk ?_
    exact Measurable.of_eval fun i => (measurable_rawRole l).comp ((measurable_pi_apply i).comp measurable_snd)
  have h := indepFun_product_heads_tails
    ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))) rawJointWordLaw
    (fun z => (p z.1,g z.2)) (fun z => t z.2)
    (rawPrefix n) (raw ∘ rawTail n)
    ((hp.comp measurable_fst).prodMk (hg.comp measurable_snd)) (ht.comp measurable_snd)
    (measurable_rawPrefix n) (hr.comp (measurable_rawTail n)) ha' hb
  exact h.comp he measurable_id

end Green17.PhaseHaar
end

-- Green17/TerminalFiniteHitting.lean
section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting Green17.GaussianPrefix

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

 
theorem productTerminal_finite_sameSet (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (n : ℕ) (E : Set (ProductTerminalHead S U D A R (G := G) n)) (hE : MeasurableSet E)
    (hpos : 0 < (productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure (ℕ → ℝ)).map (X 0)))
      (productTerminalHead S U D A R C n ⁻¹' E)) :
    0 < (productTerminalJointLaw F P ν) {x | ∀ j,
      productTerminalJointHead S U D A R F P C X n x j ∈ E} := by
  classical
  obtain ⟨e,he⟩ := exists_projectedHead_finiteEquiv S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n (originalWindowSizes_cutoff n)
  let J := RoleProjectedBoundedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq _
  let b (x : EuclideanSpace ℝ J) (i : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n) := x (e.symm i)
  have hb : Measurable b := Measurable.of_eval fun i => (PiLp.continuous_apply 2 _ _).measurable
  let resize : ((PhaseMargin (G := G) × EuclideanSpace ℝ J) × (Fin n → Fin 3)) →
      ProductTerminalHead S U D A R (G := G) n :=
    Prod.map (Prod.map id b) id
  have hresize : Measurable resize := (measurable_id.prodMap hb).prodMap measurable_id
  let E' := resize ⁻¹' E
  have hE' : MeasurableSet E' := hresize hE
  let β := Measure.pi (fun _ : Fin n => rawSingleMarginal)
  let γ := (ν : Measure (ℕ → ℝ)).map (X 0)
  have hγ : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  let roleG (j : Fin 3) (x : ℕ → ℝ) : EuclideanSpace ℝ J :=
    toLp 2 (fun i => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n (e i)) j))
  have hroleG (j : Fin 3) : Measurable (roleG j) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  have hroleG_std (j : Fin 3) : (ν : Measure (ℕ → ℝ)).map (roleG j) = stdGaussian (EuclideanSpace ℝ J) :=
    RoleProjectedCatalogue_finiteHead_roleLaw S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n e.toEmbedding j
  let AHead := compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n
  have hAHead : Measurable AHead := measurable_compatibleHead _ _
  have hHead (j : Fin 3) : AHead ∘ X j =ᵐ[(ν : Measure (ℕ → ℝ))] b ∘ roleG j := by
    filter_upwards [hX j] with x hx
    funext i
    change (X j x).val = _ at hx
    change (X j x).val n i = _
    rw [hx]
    simp [gaussianHeadPath,b,roleG]
  have hγmap : γ.map AHead = (stdGaussian (EuclideanSpace ℝ J)).map b := by
    rw [show γ = (ν : Measure (ℕ → ℝ)).map (X 0) from rfl,Measure.map_map hAHead (hXm 0),
      Measure.map_congr (hHead 0),← Measure.map_map hb (hroleG 0),hroleG_std 0]
  have hmarg : (productTerminalMarginalLaw S U D A R (G := G) C γ).map
        (productTerminalHead S U D A R C n) =
      (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β).map resize := by
    unfold productTerminalMarginalLaw productTerminalHead resize
    rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hAHead) (measurable_rawPrefix n),
      ← Measure.map_prod_map _ _ (measurable_id.prodMap hb) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id hAHead,
      ← Measure.map_prod_map _ _ measurable_id hb, hγmap,
      show rawMarginalWordLaw.map (rawPrefix n) = β from infiniteRawPrefix_map _ n]
    simp only [Measure.map_id]
  have hp' : 0 < (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β) E' := by
    rw [← Measure.map_apply hresize hE,← hmarg,Measure.map_apply (measurable_productTerminalHead S U D A R C n) hE]
    exact hpos
  have hfin := RoleProjectedCatalogue_phaseRaw_sameSet S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n n n e.toEmbedding he F hF P hP β E' hE' hp'
  let FF := projectedFiniteHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n e.toEmbedding
  have hFF : Measurable FF :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  let gg := (allGaussianRoles (ι := J)) ∘ FF
  have hgg : Measurable gg := continuous_allGaussianRoles.measurable.comp hFF
  let M := Prod.map (Prod.map (allPhaseRoles F P) gg) (rawPrefix (B := ternaryPhaseSupport) n)
  have hM : Measurable M := ((continuous_allPhaseRoles F P).measurable.prodMap hgg).prodMap (measurable_rawPrefix n)
  let E'' := {q : ((PhaseMargin (G := G) × PhaseMargin (G := G) × PhaseMargin (G := G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) × (Fin n → ternaryPhaseSupport) |
    ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0) ∈ E' ∧
    ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1) ∈ E' ∧
    ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2) ∈ E'}
  have hmE : MeasurableSet E'' := by
    let F0 := fun q : ((PhaseMargin (G := G) × PhaseMargin (G := G) × PhaseMargin (G := G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) × (Fin n → ternaryPhaseSupport) => ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0)
    have H0 : Measurable F0 := by
      unfold F0
      refine Measurable.prodMk ?_ ?_
      · fun_prop
      exact Measurable.of_eval fun i => (measurable_rawRole 0).comp ((measurable_pi_apply i).comp measurable_snd)
    let F1 := fun q : ((PhaseMargin (G := G) × PhaseMargin (G := G) × PhaseMargin (G := G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) × (Fin n → ternaryPhaseSupport) => ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1)
    have H1 : Measurable F1 := by
      unfold F1
      refine Measurable.prodMk ?_ ?_
      · fun_prop
      exact Measurable.of_eval fun i => (measurable_rawRole 1).comp ((measurable_pi_apply i).comp measurable_snd)
    let F2 := fun q : ((PhaseMargin (G := G) × PhaseMargin (G := G) × PhaseMargin (G := G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) × (Fin n → ternaryPhaseSupport) => ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2)
    have H2 : Measurable F2 := by
      unfold F2
      refine Measurable.prodMk ?_ ?_
      · fun_prop
      exact Measurable.of_eval fun i => (measurable_rawRole 2).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (hE'.preimage H0).inter ((hE'.preimage H1).inter (hE'.preimage H2))
  have hmap : (productTerminalJointLaw F P ν).map M =
      ((((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
      (((ν : Measure (ℕ → ℝ)).map FF).map allGaussianRoles)).prod
        (Measure.pi (fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))) := by
    unfold productTerminalJointLaw M
    rw [← Measure.map_prod_map _ _ ((continuous_allPhaseRoles F P).measurable.prodMap hgg) (measurable_rawPrefix n),
      ← Measure.map_prod_map _ _ (continuous_allPhaseRoles F P).measurable hgg,
      ← Measure.map_map continuous_allGaussianRoles.measurable hFF,
      show rawJointWordLaw.map (rawPrefix n) = _ from infiniteRawPrefix_map _ n]
  have hposJ : 0 < (productTerminalJointLaw F P ν) (M ⁻¹' E'') := by
    rw [← Measure.map_apply hM hmE,hmap]
    exact hfin
  have hfull (j : Fin 3) : ∀ᵐ x ∂(productTerminalJointLaw F P ν),
      AHead (X j x.1.2) = b (roleG j x.1.2) := by
    have hp : MeasurePreserving (fun x : ProductTerminalJoint F P => x.1.2)
        (productTerminalJointLaw F P ν) (ν : Measure (ℕ → ℝ)) :=
      MeasurePreserving.comp measurePreserving_snd measurePreserving_fst
    have h : ∀ᵐ y ∂(productTerminalJointLaw F P ν).map (fun x : ProductTerminalJoint F P => x.1.2),
        AHead (X j y) = b (roleG j y) := by
      rw [hp.map_eq]
      exact hHead j
    exact ae_of_ae_map hp.measurable.aemeasurable h
  have hs : (M ⁻¹' E'') =ᵐ[productTerminalJointLaw F P ν]
      {x | ∀ j, productTerminalJointHead S U D A R F P C X n x j ∈ E} := by
    filter_upwards [hfull 0,hfull 1,hfull 2] with x h0 h1 h2
    have h0' : resize (((allPhaseRoles F P x.1.1).1,(gg x.1.2).1), fun i => (x.2 i.val).val 0) =
        productTerminalJointHead S U D A R F P C X n x 0 := by
      change ((phaseRole F P 0 x.1.1,b (roleG 0 x.1.2)),_) = ((phaseRole F P 0 x.1.1,AHead (X 0 x.1.2)),_)
      rw [h0] <;> rfl
    have h1' : resize (((allPhaseRoles F P x.1.1).2.1,(gg x.1.2).2.1), fun i => (x.2 i.val).val 1) =
        productTerminalJointHead S U D A R F P C X n x 1 := by
      change ((phaseRole F P 1 x.1.1,b (roleG 1 x.1.2)),_) = ((phaseRole F P 1 x.1.1,AHead (X 1 x.1.2)),_)
      rw [h1] <;> rfl
    have h2' : resize (((allPhaseRoles F P x.1.1).2.2,(gg x.1.2).2.2), fun i => (x.2 i.val).val 2) =
        productTerminalJointHead S U D A R F P C X n x 2 := by
      change ((phaseRole F P 2 x.1.1,b (roleG 2 x.1.2)),_) = ((phaseRole F P 2 x.1.1,AHead (X 2 x.1.2)),_)
      rw [h2] <;> rfl
    change
      (resize (((allPhaseRoles F P x.1.1).1,(gg x.1.2).1), fun i => (x.2 i.val).val 0) ∈ E ∧
       resize (((allPhaseRoles F P x.1.1).2.1,(gg x.1.2).2.1), fun i => (x.2 i.val).val 1) ∈ E ∧
       resize (((allPhaseRoles F P x.1.1).2.2,(gg x.1.2).2.2), fun i => (x.2 i.val).val 2) ∈ E) ↔ _
    rw [h0',h1',h2']
    refine ⟨?_,fun h => ⟨h 0,h 1,h 2⟩⟩
    intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rwa [← measure_congr hs]

end Green17.PhaseHaar
end

-- Green17/TerminalCompleteHitting.lean
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

private theorem indepFun_push_preserving {Ω M H T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace H] [MeasurableSpace T]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure M) [IsProbabilityMeasure μ]
    (f : Ω → M) (hf : MeasurePreserving f ν μ) (p : M → H) (t : M → T)
    (hp : Measurable p) (ht : Measurable t) (h : IndepFun (p ∘ f) (t ∘ f) ν) :
    IndepFun p t μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable).2
  have H := h.map_prod_eq_prod_map_map
    (hp.comp hf.measurable).aemeasurable (ht.comp hf.measurable).aemeasurable
  rw [show (fun x => ((p ∘ f) x,(t ∘ f) x)) = (fun x => (p x,t x)) ∘ f from rfl,
    ← Measure.map_map (hp.prodMk ht) hf.measurable, ← Measure.map_map hp hf.measurable,
    ← Measure.map_map ht hf.measurable, hf.map_eq] at H
  exact H

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

abbrev ProductTerminalObservation := (PhaseMargin (G := G) × (K → ℝ)) × (ℕ → Fin 3)

noncomputable def productTerminalObserve (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalObservation (G := G) (K := K) :=
  Prod.map (Prod.map id (gaussianTerminalOriginal S U D A R C hD)) id

theorem measurable_productTerminalObserve (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) : Measurable (productTerminalObserve S U D A R (G := G) C hD) :=
  (measurable_id.prodMap (measurable_gaussianTerminalOriginal S U D A R C hD)).prodMap measurable_id

noncomputable def productTerminalObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : ProductTerminalHead S U D A R (G := G) n × ProductTerminalTail (K := K) n) :
    ProductTerminalObservation (G := G) (K := K) :=
  ((z.1.1.1,gaussianObserveSplit S U D A R hD n (z.1.1.2,z.2.1)),rawJoin n (z.1.2,z.2.2))

theorem measurable_productTerminalObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (productTerminalObserveSplit S U D A R (G := G) hD n) := by
  let T := ProductTerminalHead S U D A R (G := G) n × ProductTerminalTail (K := K) n
  have h1 : Measurable (fun z : T => z.1.1.1) := by fun_prop
  have h2 : Measurable (fun z : T => gaussianObserveSplit S U D A R hD n (z.1.1.2,z.2.1)) :=
    (measurable_gaussianObserveSplit S U D A R hD n).comp (by fun_prop)
  have h3 : Measurable (fun z : T => rawJoin n (z.1.2,z.2.2)) :=
    (measurable_rawJoin n).comp (by fun_prop)
  exact (h1.prodMk h2).prodMk h3

 
theorem productTerminal_sameSet (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (hγ : ∀ j, (ν : Measure (ℕ → ℝ)).map (X j) = (ν : Measure (ℕ → ℝ)).map (X 0))
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (hD : ∀ k, 0 < D k) (Q : Set (ProductTerminalObservation (G := G) (K := K))) (hQ : MeasurableSet Q)
    (hpos : 0 < (productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure (ℕ → ℝ)).map (X 0)))
      (productTerminalObserve S U D A R C hD ⁻¹' Q)) :
    0 < (productTerminalJointLaw F P ν) {x | ∀ j,
      productTerminalObserve S U D A R C hD (productTerminalRole S U D A R F P C X j x) ∈ Q} := by
  let γ := (ν : Measure (ℕ → ℝ)).map (X 0)
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  let μ := productTerminalMarginalLaw S U D A R (G := G) C γ
  let η := productTerminalJointLaw F P ν
  have : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (productTerminalMarginalLaw S U D A R (G := G) C γ))
  have : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (productTerminalJointLaw F P ν))
  let Y := productTerminalRole S U D A R F P C X
  have hY (j : Fin 3) : MeasurePreserving (Y j) η μ :=
    measurePreserving_productTerminalRole S U D A R F P C ν γ X (fun l => ⟨hXm l,hγ l⟩) hF hP j
  let p := productTerminalHead S U D A R (G := G) C
  let t := productTerminalTail S U D A R (G := G) C hD
  let q := productTerminalJointHead S U D A R F P C X
  have hp := measurable_productTerminalHead S U D A R (G := G) C
  have ht := measurable_productTerminalTail S U D A R (G := G) C hD
  have hq (n : ℕ) : Measurable (q n) := Measurable.of_eval fun j => (hp n).comp (hY j).measurable
  let r := productTerminalTransition S U D A R (G := G) C
  have hr := measurable_productTerminalTransition S U D A R (G := G) C
  let A' := observedPrefixFiltration p hp r hr (productTerminalHead_transition S U D A R C)
  let J' := observedPrefixFiltration q hq (fun n l h f j => r n l h (f j))
    (fun n l h => Measurable.of_eval fun j => (hr n l h).comp (measurable_pi_apply j))
    (productTerminalJointHead_transition S U D A R F P C X)
  have hA' : (⨆ n, A' n) = (inferInstance :
      MeasurableSpace (ProductTerminalMargin S U D A R (G := G) C)) :=
    productTerminalHead_exhausts S U D A R C
  have hI := productTerminalJointHead_indep S U D A R F P C X hXm ν hν hX hU hD
  have hmarg (n : ℕ) : IndepFun (p n) (t n) μ :=
    indepFun_push_preserving η μ (Y 0) (hY 0) (p n) (t n) (hp n) (ht n)
      ((hI n 0).comp (measurable_pi_apply 0) measurable_id)
  have hall (u : Fin 3 → Prop) : (∀ j, u j) ↔ (u 0 ∧ u 1) ∧ u 2 := by
    refine ⟨fun h => ⟨⟨h 0,h 1⟩,h 2⟩,?_⟩
    intro h j
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have hHit (n : ℕ) (B : Set _) (hB : MeasurableSet[A' n] B) (hpos : 0 < μ B) :
      0 < η (Y 0 ⁻¹' B ∩ Y 1 ⁻¹' B ∩ Y 2 ⁻¹' B) := by
    obtain ⟨E,hE,rfl⟩ := hB
    have he := productTerminal_finite_sameSet S U D A R F P C X hXm ν hν hX hU hF hP n E hE hpos
    simp only [hall] at he
    exact he
  let O := productTerminalObserve S U D A R (G := G) C hD
  let O' := productTerminalObserveSplit S U D A R (G := G) hD
  have hrec (n : ℕ) (x : ProductTerminalMargin S U D A R (G := G) C) :
      O' n (p n x,t n x) = O x := by
    change ((x.1.1,gaussianObserveSplit S U D A R hD n (x.1.2.val n,
      gaussianTerminalTail S U D A R C hD n x.1.2)),rawJoin n (rawPrefix n x.2,rawTail n x.2)) =
      ((x.1.1,gaussianTerminalOriginal S U D A R C hD x.1.2),x.2)
    rw [gaussianObserveSplit_recovers,rawJoin_recovers]
  have hH := sameSetHit_of_independent_observations μ η A' J' hA' Y hY _ _ _ p t q hp ht hq
    (fun _ => rfl) (fun _ => rfl) (fun _ j x => x j) (fun _ j => measurable_pi_apply j)
    (fun _ _ => rfl) hmarg hI hHit (O ⁻¹' Q)
    ((measurable_productTerminalObserve S U D A R C hD) hQ) hpos
    (fun n => O' n ⁻¹' Q) (fun n => (measurable_productTerminalObserveSplit S U D A R hD n) hQ)
    (fun n => Filter.Eventually.of_forall fun x => by
      change O' n (p n x,t n x) ∈ Q ↔ O x ∈ Q
      rw [hrec])
  simp only [hall]
  exact hH

end Green17.PhaseHaar
end
