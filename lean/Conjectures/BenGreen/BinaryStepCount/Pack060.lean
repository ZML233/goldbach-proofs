import Conjectures.BenGreen.BinaryStepCount.Pack012
import Conjectures.BenGreen.BinaryStepCount.Pack043
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack058

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PrescribedJointWithRealizations.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

 
theorem prescribed_graded_joint_phase_model_with_realizations
    (X : ℕ → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j)) (hD : ∀ j, 0 < D j)
    (hB : ∀ j, gradeClass ιn U (D j) (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιn U D B ν)
    (M : ℕ → ℕ → AmbientWickExpression) (S : ℕ → Set ℕ)
    (hM : ∀ r n j, (M r n).idx j ∈ S r)
    (ε : ℕ → ℝ) (hz : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ r n, ∀ᶠ i in (U : Filter ℕ), dist ((M r n).physical ιn D B i) (X r i) ≤ ε n) :
    ∃ (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      (∀ r, V r ∈ Set.range (wickRestrictLp (S r) (ν : Measure (ℕ → ℝ)))) ∧
      (∃ v : ℕ → ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
        (∀ r a, (v r a : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
          (M r a).eval ιn U D B) ∧ ∀ r, Tendsto (v r) atTop (𝓝 (V r))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, c r • X r i) x) ∂std (ιn i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  choose V hVdata hphase using fun r =>
    ambient_wick_completion_controlled ιn U D hD B hB ν hν (X r) (M r) ε hz (hclose r)
  choose v hv hV hvdist using hVdata
  refine ⟨V, ?_, ⟨v,hv,hV⟩, fun s c t => ?_⟩
  · intro r
    exact ambientWickCompletion_mem_restrictLp_range ιn U D B (ν : Measure (ℕ → ℝ))
      (S r) (M r) (hM r) (v r) (V r) (hv r) (hV r)
  · choose P hP hPv using fun n => ambient_expression_realize_sum U ιn D B ν s c (fun r => M r n)
      (fun r => v r n) (fun r => hv r n)
    let δ n := (∑ r ∈ s, ‖c r‖) * ε n
    have hδ : Tendsto δ atTop (𝓝 0) := by simpa only [δ,mul_zero] using hz.const_mul (∑ r ∈ s, ‖c r‖)
    have hPclose (n : ℕ) :
        ∀ᶠ i in (U : Filter ℕ), dist ((P n).physical ιn D B i) (∑ r ∈ s, c r • X r i) ≤ δ n := by
      have hall := (eventually_all_finset s).mpr (fun r _ => hclose r n)
      filter_upwards [hall] with i hi
      rw [hP,dist_eq_norm,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      change _ ≤ (∑ r ∈ s, ‖c r‖) * ε n
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r hr
      rw [← smul_sub,norm_smul]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi r hr) (norm_nonneg _)
    obtain ⟨W,⟨w,hw,hwlim,_⟩,hW⟩ := ambient_wick_completion_controlled ιn U D hD B hB ν hν
      (fun i => ∑ r ∈ s, c r • X r i) P δ hδ hPclose
    have hsame (n : ℕ) : w n = ∑ r ∈ s, c r • v r n :=
      Lp.ext ((hw n).trans (hPv n).symm)
    have hsum : Tendsto (fun n => ∑ r ∈ s, c r • v r n) atTop (𝓝 (∑ r ∈ s, c r • V r)) :=
      tendsto_finsetSum _ (fun r _ => (hV r).const_smul (c r))
    have hWV : W = ∑ r ∈ s,c r • V r := tendsto_nhds_unique hwlim (by rw [funext hsame]; exact hsum)
    rw [hWV] at hW
    exact hW t

end Green17.SymmetricChaos
end

-- Green17/AmbientSingletonExpression.lean
section
open MeasureTheory Filter
namespace Green17.SymmetricChaos
open HermiteProduct

def ambientSingletonExpression (n : ℕ) : AmbientWickExpression where
  J := Unit
  idx := fun _ => n
  terms := [(1,[()])]

theorem ambientSingletonExpression_eval {I : Type*} (S : I → Type*)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ n, GradeFamilies S (D n))
    (n : ℕ) (x : ℕ → ℝ) :
    (ambientSingletonExpression n).eval S U D B x = x n := by
  simp [ambientSingletonExpression,AmbientWickExpression.eval,wickLinearEval,covarianceWick_cons]

theorem ambientSingletonExpression_physical {I : Type*} (S : I → Type*)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (D : ℕ → ℕ) (B : ∀ n, GradeFamilies S (D n)) (n : ℕ) (i : I) :
    (ambientSingletonExpression n).physical S D B i =
      chaosL2 ((B n).val i).val.ofLp := by
  classical
  let tag (_ : Fin (D n)) : Fin 1 := 0
  let e (j : Fin 1) : Fin (D n) ≃ {x // tag x = j} :=
    (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).symm
  have he := chaosL2_literalTensor_eq_canonical tag (fun _ => D n) e
    (fun _ => ((B n).val i).val.ofLp)
  have hT : literalTensorOfArrays tag (fun _ => D n) e
    (fun _ => ((B n).val i).val.ofLp) = ((B n).val i).val.ofLp := by
    funext w
    simp [literalTensorOfArrays,labeledTensor,e,Equiv.subtypeUnivEquiv]
    rfl
  rw [hT] at he
  unfold ambientSingletonExpression AmbientWickExpression.physical
  simp only [canonicalWickLinear,one_smul,add_zero,canonicalListWickL2]
  exact he.symm

end Green17.SymmetricChaos
end

-- Green17/GlobalComplementForms.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)

abbrev LocalComplementSpace (m i : ℕ) := physicalTailSites N m i × Fin 2
abbrev FullRoleSpace (i : ℕ) := Fin (N i) × Fin 2
abbrev FullAtomSpace (i : ℕ) := Fin (N i) × ternaryPhaseSupport

instance tailSitesDecidable (m i : ℕ) : DecidablePred (· ∈ physicalTailSites N m i) :=
  fun a => inferInstanceAs (Decidable (m ≤ a.val))
instance tailSitesFintype (m i : ℕ) : Fintype (physicalTailSites N m i) := inferInstance

def physicalComplementMatrix (m i : ℕ) :
    Matrix (FullRoleSpace N i) (LocalComplementSpace N m i) ℝ :=
  physicalEmbeddingMatrix (physicalSiteEmbedding (physicalTailSites N m i))

theorem physicalComplementMatrix_isometry (m i : ℕ) :
    (physicalComplementMatrix N m i)ᵀ * physicalComplementMatrix N m i = 1 :=
  physicalEmbeddingMatrix_isometry _

noncomputable def physicalPadForm (m : ℕ) (F : PrimitiveFiniteForm U (LocalComplementSpace N m)) :
    PrimitiveFiniteForm U (FullRoleSpace N) :=
  F.roleMap U _ _ (physicalComplementMatrix N m) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (physicalComplementMatrix_isometry N m i))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (physicalComplementMatrix_isometry N m i))

theorem physicalPadForm_physical (m : ℕ) (F : PrimitiveFiniteForm U (LocalComplementSpace N m)) (i : ℕ) :
    (physicalPadForm N U m F).physical U _ i =
      roleGaussianPullback (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
        (F.physical U _ i) :=
  PrimitiveFiniteForm.roleMap_physical U _ _ F _ _ _ _ _ (physicalComplementMatrix_isometry N m) i

theorem physicalPadForm_supported (m : ℕ) (F : PrimitiveFiniteForm U (LocalComplementSpace N m))
    (j : (physicalPadForm N U m F).J) (i : ℕ) :
    gradeSiteSupported (physicalTailSites N m i) (((physicalPadForm N U m F).B j).val i) := by
  unfold physicalPadForm PrimitiveFiniteForm.roleMap
  exact padding_siteSupported (physicalTailSites N m i) ((F.B j).val i)

variable (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))

theorem globalComplementForms_supported (m k i : ℕ) :
    gradeSiteSupported (physicalTailSites N m i) ((((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) m k).val i) := by
  let PF := fun j => physicalPadForm N U m (F m j)
  have H (o : Option (Σ r, (PF r).J)) :
      gradeSiteSupported (physicalTailSites N m i)
        ((primitiveCatalogueFamily U (FullRoleSpace N) PF o).val i) := by
    cases o with
    | none =>
      change gradeSiteSupported (physicalTailSites N m i) (0 : symmetricGrade (ι := FullRoleSpace N i) 1)
      intro _ _
      rfl
    | some j =>
      exact physicalPadForm_supported N U m (F m j.1) j.2 i
  exact H _

theorem exists_globalComplementForms_model :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      GlobalPhysicalMarginals N hN U ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ν := by
  apply exists_globalPhysicalCatalogue N hN U ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))
  · exact fun m => catalogueDegrees_pos U _ _
  · exact fun m => catalogueFamilies_primitive U _ _

 
noncomputable def globalComplementExpression (m r : ℕ) (l : Fin 3) : AmbientWickExpression where
  J := (F m r).J
  idx := fun j => ternaryMixedRoleLabel
    ((Sum.inr ⟨m,(catalogueExpression U (FullRoleSpace N)
      (fun a => physicalPadForm N U m (F m a)) r).idx j⟩) : GlobalPhysicalLabel ((fun _ : ℕ => ℕ))) l
  terms := (F m r).terms

theorem globalComplementExpression_physical (m r : ℕ) (l : Fin 3) (i : ℕ) :
    (globalComplementExpression N U F m r l).physical (FullAtomSpace N) ((ternaryMixedRoleDegree (globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) ((ternaryMixedRoleCatalogue (fun i => Fin (N i)) (globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) (globalPhysicalFamily N hN ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) i =
      roleGaussianPullback (ternaryRoleSite (Fin (N i)) l) (ternaryRoleSite_isometry l)
        (roleGaussianPullback (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
          ((F m r).physical U _ i)) := by
  let PF := fun a => physicalPadForm N U m (F m a)
  let E := globalComplementExpression N U F m r l
  let k (j : E.J) : GlobalPhysicalLabel ((fun _ : ℕ => ℕ)) :=
    Sum.inr ⟨m,(catalogueExpression U (FullRoleSpace N) PF r).idx j⟩
  let Q := globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))
  let H := ternaryMixedRoleFamily (fun i => Fin (N i)) Q (globalPhysicalFamily N hN ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))))
  let L : PrimitiveFiniteForm U (FullAtomSpace N) :=
    (PF r).roleMap U _ _ (fun i => ternaryRoleSite (Fin (N i)) l) zero_le_one
      (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry l)) zero_le_one
      (fun i => roleMatrix_transpose_opNorm_le_one _ (ternaryRoleSite_isometry l))
  have he (j : E.J) : ((ternaryMixedRoleDegree (globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) (E.idx j) = L.D j := by
    exact (dependentCatalogueDegrees_encode (Q ∘ Prod.fst) (k j,l)).trans
      (catalogueDegrees_index U (FullRoleSpace N) PF r j)
  have heF (j : E.J) :
      transportGradeFamilies (FullAtomSpace N) (he j) (((ternaryMixedRoleCatalogue (fun i => Fin (N i)) (globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) (globalPhysicalFamily N hN ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) (E.idx j)) = L.B j := by
    let x := dependentCatalogueDegrees_encode (Q ∘ Prod.fst) (k j,l)
    let y := catalogueDegrees_index U (FullRoleSpace N) PF r j
    have hx := dependentCatalogueFamily_encode (FullAtomSpace N) (Q ∘ Prod.fst) H (k j,l)
    have htrans {d e f : ℕ} (a : d = e) (b : e = f) (z : GradeFamilies (FullAtomSpace N) d) :
        transportGradeFamilies (FullAtomSpace N) (a.trans b) z =
        transportGradeFamilies (FullAtomSpace N) b (transportGradeFamilies (FullAtomSpace N) a z) := by
      subst e f
      rfl
    change transportGradeFamilies (FullAtomSpace N) (x.trans y)
      (dependentCatalogueFamily (FullAtomSpace N) (Q ∘ Prod.fst) H (Encodable.encode (k j,l))) = L.B j
    rw [htrans x y,hx]
    have hmap {d e : ℕ} (h : d=e) (a : GradeFamilies (FullRoleSpace N) d) :
        transportGradeFamilies (FullAtomSpace N) h (ternaryRoleImage (fun i => Fin (N i)) l a) =
          ternaryRoleImage (fun i => Fin (N i)) l (transportGradeFamilies (FullRoleSpace N) h a) := by
      subst e
      rfl
    change transportGradeFamilies (FullAtomSpace N) y (ternaryRoleImage (fun i => Fin (N i)) l
      (catalogueFamilies U (FullRoleSpace N) PF ((catalogueExpression U (FullRoleSpace N) PF r).idx j))) =
      ternaryRoleImage (fun i => Fin (N i)) l ((PF r).B j)
    refine (hmap y _).trans ?_
    exact congrArg (ternaryRoleImage (fun i => Fin (N i)) l) (catalogueFamilies_index U (FullRoleSpace N) PF r j)
  have hEq : E.physical (FullAtomSpace N) ((ternaryMixedRoleDegree (globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) ((ternaryMixedRoleCatalogue (fun i => Fin (N i)) (globalPhysicalDegree ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) (globalPhysicalFamily N hN ((fun _ : ℕ => ℕ)) ((fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))) ((fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) i = L.physical U (FullAtomSpace N) i :=
    canonicalWickLinear_grade_congr (FullAtomSpace N) _ _ _ _ he heF i _
  rw [show globalComplementExpression N U F m r l = E from rfl,hEq]
  unfold L
  rw [PrimitiveFiniteForm.roleMap_physical U _ _ _ _ _ _ _ _ (fun _ => ternaryRoleSite_isometry l),
      physicalPadForm_physical]

end Green17.PhaseHaar
end

-- Green17/GlobalComplementLimits.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (X : ∀ m, ℕ → ∀ i, (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ)

noncomputable def complementPhysicalRole (m r : ℕ) (j : Fin 3) (i : ℕ) :
    (FullAtomSpace N i → ℝ) →₂[std (FullAtomSpace N i)] ℝ :=
  roleGaussianPullback (ternaryRoleSite (Fin (N i)) j) (ternaryRoleSite_isometry j)
    (roleGaussianPullback (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
      (X m r i))

def complementRoleCoordinates (m : ℕ) (j : Fin 3) : Set ℕ :=
  Set.range fun k : ℕ => ternaryMixedRoleLabel
    (Sum.inr ⟨m,k⟩ : GlobalPhysicalLabel (fun _ => ℕ)) j

 
theorem globalComplement_jointPhase_limit
    (hU : (U : Filter ℕ) ≤ atTop)
    (hX : ∀ m r, UniformlyGraded (LocalComplementSpace N m) (X m r))
    (R : ℕ → ℕ → ℝ) (hR : ∀ m r i, ‖X m r i‖ ≤ R m r)
    (q : ℕ → ℕ × ℕ × Fin 3) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (q r).1 (q r).2.2)
        (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, c r • complementPhysicalRole N X (q r).1 (q r).2.1 (q r).2.2 i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (a : ℕ) := (1:ℝ)/(a+1)
  have hε (a : ℕ) : 0 < ε a := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun m r a => primitiveApproximable_of_uniformlyGraded U
    (LocalComplementSpace N m) hU (X m r) (hX m r) (R m r) (hR m r) (ε a) (hε a)
  let F (m k : ℕ) := P m (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨ν,hν⟩ := exists_globalComplementForms_model N hN U F
  let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
  let d (m : ℕ) := catalogueDegrees U (FullRoleSpace N) (b m)
  let B (m : ℕ) := catalogueFamilies U (FullRoleSpace N) (b m)
  let D := globalPhysicalDegree (fun _ => ℕ) d
  let A := globalPhysicalFamily N hN (fun _ => ℕ) d B
  let hD := globalPhysicalDegree_pos (fun _ => ℕ) d (fun m => catalogueDegrees_pos U _ _)
  have hB (k : GlobalPhysicalLabel (fun _ => ℕ)) :
      gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D k) := by
    rcases k with ⟨r,k⟩ | ⟨m,k⟩
    · exact physicalRawPrimitive_primitive _ U _ k
    · exact catalogueFamilies_primitive U _ _ _
  let G := ternaryMixedRoleDegree D
  let W := ternaryMixedRoleCatalogue (fun i => Fin (N i)) D A
  have hG := dependentCatalogue_pos (D ∘ (Prod.fst : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3 → _))
    (fun k => hD k.1)
  have hW := dependentCatalogue_primitive (FullAtomSpace N) U (D ∘ (Prod.fst : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3 → _))
    (ternaryMixedRoleFamily (fun i => Fin (N i)) D A)
    (fun k => ternaryRoleImage_primitive _ U (D k.1) k.2 (A k.1) (hB k.1))
  let M (r a : ℕ) :=
    globalComplementExpression N U F (q r).1 (Nat.pair (q r).2.1 a) (q r).2.2
  let T (r i : ℕ) := complementPhysicalRole N X (q r).1 (q r).2.1 (q r).2.2 i
  have hM (r a : ℕ) (j : (M r a).J) : (M r a).idx j ∈ complementRoleCoordinates (q r).1 (q r).2.2 :=
    ⟨_,rfl⟩
  have hC (r a : ℕ) : ∀ᶠ i in (U : Filter ℕ),
      dist ((M r a).physical (FullAtomSpace N) G W i) (T r i) ≤ ε a := by
    filter_upwards [hP (q r).1 (q r).2.1 a] with i hi
    change dist ((globalComplementExpression N U F (q r).1 (Nat.pair (q r).2.1 a) (q r).2.2).physical
      (FullAtomSpace N) G W i) (T r i) ≤ _
    rw [globalComplementExpression_physical N hN U F]
    unfold T complementPhysicalRole
    rw [(roleGaussianPullback _ (ternaryRoleSite_isometry (q r).2.2)).isometry.dist_eq,
      (roleGaussianPullback _ (physicalComplementMatrix_isometry N (q r).1 i)).isometry.dist_eq]
    simpa only [F,Nat.unpair_pair] using hi
  obtain ⟨Z,hZ,hZ'⟩ := prescribed_graded_joint_phase_model U (FullAtomSpace N) T G W hG hW ν hν
    M (fun r => complementRoleCoordinates (q r).1 (q r).2.2) hM ε hz hC
  exact ⟨F,ν,Z,hν,hZ,hZ'⟩

end Green17.PhaseHaar
end

-- Green17/GlobalRawExpression.lean
section
open Filter MeasureTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))

def globalPhysicalRawNum (p : (ℕ × Fin 2) × Fin 3) : ℕ :=
  ternaryMixedRoleLabel (Sum.inl p.1 : GlobalPhysicalLabel (fun _ => ℕ)) p.2

theorem ambientSingletonExpression_physical_transport {I : Type*} (B : I → Type*)
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (d : ℕ → ℕ) (a : ∀ n, GradeFamilies B (d n)) (k e : ℕ) (h : d k = e)
    (c : GradeFamilies B e) (hc : transportGradeFamilies B h (a k) = c) (i : I) :
    (ambientSingletonExpression k).physical B d a i = chaosL2 (c.val i).val.ofLp := by
  subst e
  rw [← hc,ambientSingletonExpression_physical]
  rfl

theorem globalPhysicalRawExpression_physical
    (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    (ambientSingletonExpression (globalPhysicalRawNum p)).physical (FullAtomSpace N) ((ternaryMixedRoleDegree ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) ((ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) i =
      roleGaussianPullback (ternaryRoleSite (Fin (N i)) p.2) (ternaryRoleSite_isometry p.2)
        (chaosL2 ((gradeOneCoordinate (globalPhysicalSite N hN p.1.1 i,p.1.2)).val.ofLp)) := by
  let k : GlobalPhysicalLabel (fun _ => ℕ) := Sum.inl p.1
  have hD : ((ternaryMixedRoleDegree ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) (globalPhysicalRawNum p) = 1 :=
    dependentCatalogueDegrees_encode (((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) ∘ Prod.fst) (k,p.2)
  have hA := dependentCatalogueFamily_encode (FullAtomSpace N) (((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) ∘ Prod.fst)
    (ternaryMixedRoleFamily ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))))) (k,p.2)
  let a := ternaryRoleImage ((fun i => Fin (N i))) p.2 (physicalRawPrimitive ((fun i => Fin (N i))) (globalPhysicalSite N hN p.1.1) p.1.2)
  have hA' : transportGradeFamilies (FullAtomSpace N) hD (((ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) (globalPhysicalRawNum p)) = a := hA
  rw [ambientSingletonExpression_physical_transport (FullAtomSpace N) ((ternaryMixedRoleDegree ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) ((ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j))))))) _ 1 hD a hA',
    roleGaussianPullback_chaosL2]
  rfl

end Green17.PhaseHaar
end

-- Green17/GlobalComplementRawLimits.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (X : ∀ m, ℕ → ∀ i, (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ)

abbrev GlobalJointTest := (ℕ × ℕ × Fin 3) ⊕ ((ℕ × Fin 2) × Fin 3)

noncomputable def globalPhysicalRawRoleL2
    (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    (FullAtomSpace N i → ℝ) →₂[std (FullAtomSpace N i)] ℝ :=
  roleGaussianPullback (ternaryRoleSite (Fin (N i)) p.2) (ternaryRoleSite_isometry p.2)
    (chaosL2 ((gradeOneCoordinate (globalPhysicalSite N hN p.1.1 i,p.1.2)).val.ofLp))

noncomputable def globalJointPhysicalRole
    (v : GlobalJointTest) (i : ℕ) : (FullAtomSpace N i → ℝ) →₂[std (FullAtomSpace N i)] ℝ :=
  match v with
  | .inl p => complementPhysicalRole N X p.1 p.2.1 p.2.2 i
  | .inr p => globalPhysicalRawRoleL2 N hN p i

def globalJointCoords : GlobalJointTest → Set ℕ
  | .inl p => complementRoleCoordinates p.1 p.2.2
  | .inr p => {globalPhysicalRawNum p}

set_option maxHeartbeats 1000000 in

 
theorem globalComplement_jointRawPhase_limit
    (hU : (U : Filter ℕ) ≤ atTop)
    (hX : ∀ m r, UniformlyGraded (LocalComplementSpace N m) (X m r))
    (R : ℕ → ℕ → ℝ) (hR : ∀ m r i, ‖X m r i‖ ≤ R m r)
    (q : ℕ → GlobalJointTest) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (globalJointCoords (q r))
        (ν : Measure (ℕ → ℝ)))) ∧
      (∀ r p, q r = .inr p → (Z r : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => x (globalPhysicalRawNum p))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, c r • globalJointPhysicalRole N hN X (q r) i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (a : ℕ) := (1:ℝ)/(a+1)
  have hε (a : ℕ) : 0 < ε a := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun m r a => primitiveApproximable_of_uniformlyGraded U
    (LocalComplementSpace N m) hU (X m r) (hX m r) (R m r) (hR m r) (ε a) (hε a)
  let F (m k : ℕ) := P m (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨ν,hν⟩ := exists_globalComplementForms_model N hN U F
  let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
  let d (m : ℕ) := catalogueDegrees U (FullRoleSpace N) (b m)
  let B (m : ℕ) := catalogueFamilies U (FullRoleSpace N) (b m)
  let D := globalPhysicalDegree (fun _ => ℕ) d
  let A := globalPhysicalFamily N hN (fun _ => ℕ) d B
  let hD := globalPhysicalDegree_pos (fun _ => ℕ) d (fun m => catalogueDegrees_pos U _ _)
  have hB (k : GlobalPhysicalLabel (fun _ => ℕ)) :
      gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D k) := by
    rcases k with ⟨r,k⟩ | ⟨m,k⟩
    · exact physicalRawPrimitive_primitive _ U _ k
    · exact catalogueFamilies_primitive U _ _ _
  let G := ternaryMixedRoleDegree D
  let W := ternaryMixedRoleCatalogue (fun i => Fin (N i)) D A
  have hG := dependentCatalogue_pos (D ∘ (Prod.fst : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3 → _))
    (fun k => hD k.1)
  have hW := dependentCatalogue_primitive (FullAtomSpace N) U (D ∘ (Prod.fst : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3 → _))
    (ternaryMixedRoleFamily (fun i => Fin (N i)) D A)
    (fun k => ternaryRoleImage_primitive _ U (D k.1) k.2 (A k.1) (hB k.1))
  let M (r a : ℕ) := match q r with
    | .inl p => globalComplementExpression N U F p.1 (Nat.pair p.2.1 a) p.2.2
    | .inr p => ambientSingletonExpression (globalPhysicalRawNum p)
  let T (r i : ℕ) := globalJointPhysicalRole N hN X (q r) i
  have hM (r a : ℕ) (j : (M r a).J) : (M r a).idx j ∈ globalJointCoords (q r) := by
    revert j
    unfold M
    cases q r with
    | inl p => intro j; exact ⟨_,rfl⟩
    | inr p => intro j; exact Set.mem_singleton _
  have hC (r a : ℕ) : ∀ᶠ i in (U : Filter ℕ),
      dist ((M r a).physical (FullAtomSpace N) G W i) (T r i) ≤ ε a := by
    unfold M T
    generalize q r = p
    cases p with
    | inl p =>
      filter_upwards [hP p.1 p.2.1 a] with i hi
      change dist ((globalComplementExpression N U F p.1 (Nat.pair p.2.1 a) p.2.2).physical
        (FullAtomSpace N) G W i) (complementPhysicalRole N X p.1 p.2.1 p.2.2 i) ≤ _
      rw [globalComplementExpression_physical N hN U F]
      unfold complementPhysicalRole
      rw [(roleGaussianPullback _ (ternaryRoleSite_isometry p.2.2)).isometry.dist_eq,
        (roleGaussianPullback _ (physicalComplementMatrix_isometry N p.1 i)).isometry.dist_eq]
      simpa only [F,Nat.unpair_pair] using hi
    | inr p =>
      filter_upwards [] with i
      change dist ((ambientSingletonExpression (globalPhysicalRawNum p)).physical
        (FullAtomSpace N) G W i) (globalPhysicalRawRoleL2 N hN p i) ≤ _
      rw [globalPhysicalRawExpression_physical N hN U F]
      change dist (globalPhysicalRawRoleL2 N hN p i) (globalPhysicalRawRoleL2 N hN p i) ≤ _
      rw [dist_self]
      exact (hε a).le
  obtain ⟨Z,hZ,⟨v,hv,hvLim⟩,hZ'⟩ := prescribed_graded_joint_phase_model_with_realizations U
    (FullAtomSpace N) T G W hG hW ν hν M (fun r => globalJointCoords (q r)) hM ε hz hC
  refine ⟨F,ν,Z,hν,hZ,?_,hZ'⟩
  intro r p hp
  have hEq (a : ℕ) : v r a = v r 0 := by
    apply Lp.ext
    have h1 := hv r a
    have h0 := hv r 0
    simp only [M,hp] at h1 h0
    exact h1.trans h0.symm
  have hL : Z r = v r 0 := tendsto_nhds_unique (hvLim r) (by
    rw [funext hEq]
    exact tendsto_const_nhds)
  rw [hL]
  have H := hv r 0
  simp only [M,hp] at H
  refine H.trans (Eventually.of_forall ?_)
  intro x
  exact ambientSingletonExpression_eval (FullAtomSpace N) U G W (globalPhysicalRawNum p) x

end Green17.PhaseHaar
end
