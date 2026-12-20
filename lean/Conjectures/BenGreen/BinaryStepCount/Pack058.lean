import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Independence.InfinitePi
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack031
import Conjectures.BenGreen.BinaryStepCount.Pack032
import Conjectures.BenGreen.BinaryStepCount.Pack041
import Conjectures.BenGreen.BinaryStepCount.Pack055
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack057

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FiniteGroupProductLaw.lean
section
open MeasureTheory ProbabilityTheory
namespace Green17.PrefixHitting

universe u

abbrev FiniteGroupType {m : ℕ} (F T : Type u) : Fin m ⊕ Unit → Type u
  | .inl _ => F
  | .inr _ => T

instance finiteGroupMeasurable {m : ℕ} (F T : Type u) [MeasurableSpace F] [MeasurableSpace T]
    : ∀ i : Fin m ⊕ Unit, MeasurableSpace (FiniteGroupType F T i)
  | .inl _ => inferInstanceAs (MeasurableSpace F)
  | .inr _ => inferInstanceAs (MeasurableSpace T)

def finiteGroupRead {Ω : Type*} {F T : Type u} {m : ℕ}
    (X : Fin m → Ω → F) (Y : Ω → T) : ∀ i : Fin m ⊕ Unit, Ω → FiniteGroupType F T i
  | .inl j => X j
  | .inr _ => Y

 
theorem finiteGroup_productLaw {Ω : Type*} {F T : Type u} [MeasurableSpace Ω] [MeasurableSpace F]
    [MeasurableSpace T] {m : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Fin m → Ω → F) (Y : Ω → T)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hI : iIndepFun (finiteGroupRead X Y) ν) :
    ν.map (fun x => ((fun j => X j x),Y x)) =
      (Measure.pi (fun j => ν.map (X j))).prod (ν.map Y) := by
  let E : Fin m ⊕ Unit → Type u := FiniteGroupType F T
  let f := finiteGroupRead X Y
  have hf (i : Fin m ⊕ Unit) : Measurable (f i) := by cases i with
    | inl j => exact hX j
    | inr _ => exact hY
  have hI' : iIndepFun f ν := hI
  let μ (i : Fin m ⊕ Unit) := ν.map (f i)
  have hμ (i : Fin m ⊕ Unit) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have hpush : ν.map (fun x i => f i x) = Measure.pi μ :=
    hI'.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)
  let e := MeasurableEquiv.sumPiEquivProdPi E
  let q : ((Fin m → F) × (Unit → T)) → ((Fin m → F) × T) := Prod.map id (fun x => x ())
  have hq : Measurable q := measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)
  have he := measurePreserving_sumPiEquivProdPi μ
  have hf' : Measurable (fun x i => f i x) := Measurable.of_eval hf
  have heq : ν.map (q ∘ e ∘ (fun x i => f i x)) =
      (Measure.pi (fun j => ν.map (X j))).prod ((Measure.pi (fun _ : Unit => ν.map Y)).map (fun z => z ())) := by
    rw [← Measure.map_map hq (e.measurable.comp hf'),
      ← Measure.map_map e.measurable hf',hpush,he.map_eq]
    change (((Measure.pi (fun j : Fin m => ν.map (X j))).prod
      (Measure.pi (fun _ : Unit => ν.map Y))).map q) = _
    rw [show q = Prod.map id (fun z : Unit → T => z ()) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()),Measure.map_id]
  have hprob : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [(measurePreserving_eval (fun _ : Unit => ν.map Y) ()).map_eq] at heq
  exact heq

end Green17.PrefixHitting
end

-- Green17/PhysicalRoleSupport.lean
section
open Filter Matrix WithLp
open scoped BigOperators InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {S A B : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

 
def gradeSiteSupported {d : ℕ} (P : Set S) (a : symmetricGrade (ι := S × A) d) : Prop :=
  ∀ u : Fin d → S × A, (∃ j, (u j).1 ∉ P) → a.val.ofLp u = 0

theorem roleTensorGrade_siteSupported {d : ℕ} (M : Matrix B A ℝ) (P : Set S)
    (a : symmetricGrade (ι := S × A) d) (ha : gradeSiteSupported P a) :
    gradeSiteSupported P (roleTensorGrade (siteBlockLift M) a) := by
  classical
  rintro u ⟨j,hj⟩
  change (wordTensor (siteBlockLift M) d *ᵥ a.val.ofLp) u = 0
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : (u j).1 = (v j).1
  · rw [ha v ⟨j,h ▸ hj⟩,mul_zero]
  · have h' : wordTensor (siteBlockLift M) d u v = 0 := by
      unfold wordTensor
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [siteBlockLift,h]
    rw [h',zero_mul]

theorem gradeSiteSupported_inner_zero {d : ℕ} (hd : 0 < d)
    (P Q : Set S) (hPQ : Disjoint P Q)
    (a b : symmetricGrade (ι := S × A) d)
    (ha : gradeSiteSupported P a) (hb : gradeSiteSupported Q b) :
    ⟪a,b⟫_ℝ = 0 := by
  let j : Fin d := ⟨0,hd⟩
  change inner ℝ a.val b.val = 0
  simp only [PiLp.inner_apply,Real.inner_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : (u j).1 ∈ P
  · simp only [show b.val.ofLp u = 0 from hb u ⟨j, fun hq => Set.disjoint_left.mp hPQ h hq⟩,zero_mul,mul_zero]
  · simp only [show a.val.ofLp u = 0 from ha u ⟨j,h⟩,zero_mul,mul_zero]

 
theorem ternaryRoleSite_disjoint_inner {d : ℕ} (hd : 0 < d)
    (P Q : Set S) (hPQ : Disjoint P Q) (j l : Fin 3)
    (a b : symmetricGrade (ι := S × Fin 2) d)
    (ha : gradeSiteSupported P a) (hb : gradeSiteSupported Q b) :
    ⟪roleTensorGrade (ternaryRoleSite S j) a,roleTensorGrade (ternaryRoleSite S l) b⟫_ℝ = 0 :=
  gradeSiteSupported_inner_zero hd P Q hPQ _ _
    (roleTensorGrade_siteSupported _ P a ha) (roleTensorGrade_siteSupported _ Q b hb)

theorem ternaryRoleImage_disjoint_covariance
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (U : Ultrafilter ℕ) {d e : ℕ} (hd : 0 < d)
    (P Q : ∀ i, Set (S i)) (a : GradeFamilies (fun i => S i × Fin 2) d)
    (b : GradeFamilies (fun i => S i × Fin 2) e) (j l : Fin 3)
    (h : ∀ᶠ i in (U : Filter ℕ), Disjoint (P i) (Q i) ∧
       gradeSiteSupported (P i) (a.val i) ∧ gradeSiteSupported (Q i) (b.val i)) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 := by
  by_cases he : e=d
  · subst e
    rw [primitivePairCovariance_same_grade _ U d]
    have H := HilbertUltra.tendsto_inner_familyClass _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b)
    have hz : (fun i => inner ℝ ((ternaryRoleImage S j a).val i) ((ternaryRoleImage S l b).val i)) =ᶠ[(U : Filter ℕ)] (fun _ => 0) := by
      filter_upwards [h] with i hi
      exact ternaryRoleSite_disjoint_inner hd (P i) (Q i) hi.1 j l _ _ hi.2.1 hi.2.2
    rw [tendsto_nhds_unique (H.congr' hz) tendsto_const_nhds,mul_zero]
  · simp only [primitivePairCovariance,dite_eq_right he]

end Green17.PhaseHaar
end

-- Green17/PhysicalComplementEmbedding.lean
section
open Matrix Filter WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

def physicalEmbeddingMatrix (e : A ↪ B) : Matrix B A ℝ :=
  fun b a => if b = e a then 1 else 0

theorem physicalEmbeddingMatrix_isometry (e : A ↪ B) :
    (physicalEmbeddingMatrix e)ᵀ * physicalEmbeddingMatrix e = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · simp [physicalEmbeddingMatrix,Matrix.one_apply,e.injective.eq_iff]
  · intro b _ h
    simp [physicalEmbeddingMatrix,h]
  · simp

variable {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]

def physicalSiteEmbedding (P : Set S) : (P × C) ↪ (S × C) :=
  ⟨fun q => (q.1.val,q.2),fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : S × C => z.2) h)⟩

theorem padding_siteSupported (P : Set S) [Fintype P] [DecidablePred (· ∈ P)] {d : ℕ}
    (a : symmetricGrade (ι := P × C) d) :
    gradeSiteSupported P (roleTensorGrade (physicalEmbeddingMatrix (physicalSiteEmbedding P)) a) := by
  classical
  rintro w ⟨j,hj⟩
  change (wordTensor (physicalEmbeddingMatrix (physicalSiteEmbedding P)) d *ᵥ a.val.ofLp) w = 0
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro b _
  have hb : wordTensor (physicalEmbeddingMatrix (physicalSiteEmbedding P)) d w b = 0 := by
    unfold wordTensor
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold physicalEmbeddingMatrix
    have hn : w j ≠ physicalSiteEmbedding P (b j) := by
      intro he
      apply hj
      rw [he]
      exact (b j).1.property
    exact if_neg hn
  rw [hb,zero_mul]

variable (S' : ℕ → Type*) [∀ i, Fintype (S' i)] [∀ i, DecidableEq (S' i)]
  (P : ∀ i, Set (S' i)) [∀ i, Fintype (P i)] [∀ i, DecidablePred (· ∈ P i)]

noncomputable def padPhysicalFamilies {d : ℕ}
    (a : GradeFamilies (fun i => P i × Fin 2) d) : GradeFamilies (fun i => S' i × Fin 2) d :=
  roleTensorFamilies _ _ ((fun i => physicalEmbeddingMatrix (physicalSiteEmbedding (C := Fin 2) (P i)))) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (physicalEmbeddingMatrix_isometry _)) a

theorem padPhysicalFamilies_supported {d : ℕ} (a : GradeFamilies (fun i => P i × Fin 2) d) (i : ℕ) :
    gradeSiteSupported (P i) ((padPhysicalFamilies S' P a).val i) :=
  padding_siteSupported (P i) (a.val i)

theorem padPhysicalFamilies_primitive (U : Ultrafilter ℕ) {d : ℕ}
    (a : GradeFamilies (fun i => P i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ rolePrimitiveSpace (fun i => P i) U d) :
    gradeClass _ U d (padPhysicalFamilies S' P a) ∈ rolePrimitiveSpace S' U d :=
  roleTensorFamilies_primitive _ _ U ((fun i => physicalEmbeddingMatrix (physicalSiteEmbedding (C := Fin 2) (P i)))) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (physicalEmbeddingMatrix_isometry _))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (physicalEmbeddingMatrix_isometry _)) a ha

end Green17.PhaseHaar
end

-- Green17/PhysicalCoordinateGroups.lean
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

 
theorem ternaryMixedRole_physical_groups_independent
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (hD : ∀ k, 0 < D k)
    {T : Type} {Q : T → Type}
    (p : ∀ t, Q t → K) (P : ∀ t i, Set (S i))
    (hdisj : ∀ t u, t ≠ u → ∀ᶠ i in (U : Filter ℕ), Disjoint (P t i) (P u i))
    (hP : ∀ t a, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (P t i) ((A (p t a)).val i)) :
    iIndepFun (fun t (x : ℕ → ℝ) (j : Q t × Fin 3) =>
      x (ternaryMixedRoleLabel (p t j.1) j.2)) (ν : Measure (ℕ → ℝ)) := by
  refine primitiveCoordinateLaws_indep_groups (fun i => S i × ternaryPhaseSupport) U
    (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A) ν hν
    (fun t (j : Q t × Fin 3) => ternaryMixedRoleLabel (p t j.1) j.2) ?_
  intro t u h a b
  rw [ternaryMixedRole_covariance_label S U D A]
  apply ternaryRoleImage_disjoint_covariance S U (hD _) (P t) (P u)
  filter_upwards [hdisj t u h,hP t a.1,hP u b.1] with i h1 h2 h3
  exact ⟨h1,h2,h3⟩

end Green17.PhaseHaar
end

-- Green17/PhysicalRawPrimitives.lean
section
open Filter Matrix WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def gradeOneCoordinate (a : A) : symmetricGrade (ι := A) 1 :=
  ⟨EuclideanSpace.single (fun _ => a) 1, symmetric_degree_one _⟩

theorem gradeOneCoordinate_norm (a : A) : ‖gradeOneCoordinate a‖ = 1 := by
  change ‖EuclideanSpace.single (fun _ : Fin 1 => a) (1 : ℝ)‖ = 1
  rw [PiLp.norm_single, norm_one]

theorem gradeOneCoordinate_siteSupported {S B : Type*} [Fintype S] [DecidableEq S]
    [Fintype B] [DecidableEq B] (s : S) (k : B) :
    gradeSiteSupported {s} (gradeOneCoordinate (s,k)) := by
  rintro u ⟨i,hi⟩
  have hn : (fun _ : Fin 1 => (s,k)) ≠ u := by
    intro he
    apply hi
    change (u i).1 = s
    rw [← he]
  change ((EuclideanSpace.single (fun _ : Fin 1 => (s,k)) (1 : ℝ))) u = 0
  simp only [PiLp.single_apply, if_neg (Ne.symm hn)]

theorem roleTensorGrade_gradeOneCoordinate_cross {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : Matrix C A ℝ) (N : Matrix C B ℝ) (a : A) (b : B) :
    ⟪roleTensorGrade M (gradeOneCoordinate a),roleTensorGrade N (gradeOneCoordinate b)⟫_ℝ =
      (Mᵀ * N) a b := by
  rw [roleTensorGrade_crossInner]
  change (Pi.single (fun _ : Fin 1 => a) (1 : ℝ)) ⬝ᵥ
    (wordTensor (Mᵀ*N) 1 *ᵥ Pi.single (fun _ : Fin 1 => b) (1 : ℝ)) = _
  rw [single_dotProduct,one_mul]
  simp [Matrix.mulVec, dotProduct_single,wordTensor,Fin.prod_univ_one]

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

noncomputable def physicalRawPrimitive (s : ∀ i, S i) (k : Fin 2) :
    GradeFamilies (fun i => S i × Fin 2) 1 :=
  ⟨fun i => gradeOneCoordinate (s i,k),1,fun i => (gradeOneCoordinate_norm (s i,k)).le⟩

theorem physicalRawPrimitive_primitive (U : Ultrafilter ℕ) (s : ∀ i, S i) (k : Fin 2) :
    gradeClass _ U 1 (physicalRawPrimitive S s k) ∈ rolePrimitiveSpace S U 1 :=
  degree_one_is_primitive _ U _

 
theorem physicalRawPrimitive_covariance (U : Ultrafilter ℕ)
    (s t : ∀ i, S i) (j l : Fin 3) (k b : Fin 2) (a : Bool)
    (ha : ∀ᶠ i in (U : Filter ℕ), (s i = t i) ↔ a = true) :
    primitivePairCovariance _ U
      (ternaryRoleImage S j (physicalRawPrimitive S s k))
      (ternaryRoleImage S l (physicalRawPrimitive S t b)) =
      if a then ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k b else 0 := by
  rw [primitivePairCovariance_same_grade _ U 1]
  let R := ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k b
  have H := HilbertUltra.tendsto_inner_familyClass _ U
    (ternaryRoleImage S j (physicalRawPrimitive S s k))
    (ternaryRoleImage S l (physicalRawPrimitive S t b))
  have hh : (fun i => inner ℝ ((ternaryRoleImage S j (physicalRawPrimitive S s k)).val i)
      ((ternaryRoleImage S l (physicalRawPrimitive S t b)).val i)) =ᶠ[(U : Filter ℕ)]
        (fun _ => if a then R else 0) := by
    filter_upwards [ha] with i hi
    change ⟪roleTensorGrade (ternaryRoleSite (S i) j) (gradeOneCoordinate (s i,k)),
      roleTensorGrade (ternaryRoleSite (S i) l) (gradeOneCoordinate (t i,b))⟫_ℝ = _
    rw [roleTensorGrade_gradeOneCoordinate_cross]
    unfold ternaryRoleSite
    rw [siteBlockLift_transpose,← siteBlockLift_mul]
    simp only [siteBlockLift,hi]
    rfl
  rw [tendsto_nhds_unique (H.congr' hh) tendsto_const_nhds]
  simp [R]

 
theorem physicalRawPrimitive_complement_covariance (U : Ultrafilter ℕ)
    (s : ∀ i, S i) (Q : ∀ i, Set (S i)) (k : Fin 2) {d : ℕ}
    (b : GradeFamilies (fun i => S i × Fin 2) d) (j l : Fin 3)
    (h : ∀ᶠ i in (U : Filter ℕ), s i ∉ Q i ∧ gradeSiteSupported (Q i) (b.val i)) :
    primitivePairCovariance _ U (ternaryRoleImage S j (physicalRawPrimitive S s k))
      (ternaryRoleImage S l b) = 0 := by
  apply ternaryRoleImage_disjoint_covariance S U Nat.one_pos (fun i => {s i}) Q
  filter_upwards [h] with i hi
  exact ⟨Set.disjoint_singleton_left.mpr hi.1, gradeOneCoordinate_siteSupported (s i) k,hi.2⟩

end Green17.PhaseHaar
end

-- Green17/PhysicalHybridCatalogue.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K] (m : ℕ)
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (s : ∀ i, Fin m → S i)
variable (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

abbrev PhysicalHybridLabel := (Fin m × Fin 2) ⊕ K

def physicalHybridDegree : PhysicalHybridLabel (K := K) m → ℕ
  | .inl _ => 1
  | .inr a => D a

noncomputable def physicalHybridFamily :
    ∀ k, GradeFamilies (fun i => S i × Fin 2) (physicalHybridDegree m D k)
  | .inl ⟨a,b⟩ => physicalRawPrimitive S (fun i => s i a) b
  | .inr a => A a

abbrev PhysicalHybridMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals S U (physicalHybridDegree m D) (physicalHybridFamily m S s D A) ν

theorem exists_physicalHybridCatalogue (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), PhysicalHybridMarginals m S U s D A ν := by
  have hp (a : PhysicalHybridLabel (K := K) m) : 0 < physicalHybridDegree m D a := by
    cases a with
    | inl => exact Nat.one_pos
    | inr k => exact hD k
  have ha (a : PhysicalHybridLabel (K := K) m) :
      gradeClass _ U _ (physicalHybridFamily m S s D A a) ∈
        rolePrimitiveSpace S U (physicalHybridDegree m D a) := by
    rcases a with ⟨a,b⟩ | k
    · exact physicalRawPrimitive_primitive S U (fun i => s i a) b
    · exact hA k
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U _ _ hp ha
  exact ⟨ν,hν⟩

abbrev PhysicalHybridGroup := Fin m ⊕ Unit

def physicalHybridGroupIndex : PhysicalHybridGroup m → Type
  | .inl _ => Fin 2
  | .inr _ => K

def physicalHybridGroupLabel : ∀ a : PhysicalHybridGroup m, physicalHybridGroupIndex (K := K) m a →
    PhysicalHybridLabel (K := K) m
  | .inl a, b => .inl (a,b)
  | .inr _, k => .inr k

 
theorem physicalHybridCatalogue_independent (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : PhysicalHybridMarginals m S U s D A ν) (hD : ∀ k, 0 < D k)
    (Q : ∀ i, Set (S i))
    (hs : ∀ᶠ i in (U : Filter ℕ), Function.Injective (s i) ∧ ∀ a, s i a ∉ Q i)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (Q i) ((A k).val i)) :
    iIndepFun (fun t (x : ℕ → ℝ) (j : physicalHybridGroupIndex (K := K) m t × Fin 3) =>
      x (ternaryMixedRoleLabel (physicalHybridGroupLabel m t j.1) j.2)) (ν : Measure (ℕ → ℝ)) := by
  let P (t : PhysicalHybridGroup m) (i : ℕ) : Set (S i) :=
    match t with | .inl a => {s i a} | .inr _ => Q i
  refine ternaryMixedRole_physical_groups_independent S U _ _ ν hν ?_ (physicalHybridGroupLabel m) P ?_ ?_
  · rintro (⟨a,b⟩ | k)
    · exact Nat.one_pos
    · exact hD k
  · intro t u htu
    filter_upwards [hs] with i hi
    rcases t with t | ⟨⟩ <;> rcases u with u | ⟨⟩
    · refine Set.disjoint_singleton_left.mpr ?_
      intro he
      exact htu (congrArg Sum.inl (hi.1 he))
    · exact Set.disjoint_singleton_left.mpr (hi.2 t)
    · exact (Set.disjoint_singleton_left.mpr (hi.2 u)).symm
    · exact (htu rfl).elim
  · intro t a
    rcases t with t | ⟨⟩
    · change Fin 2 at a
      exact Filter.Eventually.of_forall fun i => gradeOneCoordinate_siteSupported (s i t) a
    · exact hQ a

end Green17.PhaseHaar
end

-- Green17/RawRotationCoordinates.lean
section
open Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem roleTensorGrade_gradeOneCoordinate_apply (M : Matrix B A ℝ) (a : A) (u : Fin 1 → B) :
    (roleTensorGrade M (gradeOneCoordinate a)).val.ofLp u = M (u 0) a := by
  change (wordTensor M 1 *ᵥ (Pi.single (fun _ : Fin 1 => a) (1:ℝ))) u = _
  simp [Matrix.mulVec,dotProduct_single,wordTensor]

 
theorem roleTensorGrade_gradeOneCoordinate_siteBlock
    {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix B A ℝ) (s : S) (k : A) :
    roleTensorGrade (siteBlockLift (S := S) M) (gradeOneCoordinate (s,k)) =
      ∑ b : B, M b k • gradeOneCoordinate (s,b) := by
  classical
  apply Subtype.ext
  ext u
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  change (roleTensorGrade (siteBlockLift (S := S) M) (gradeOneCoordinate (s,k))).val.ofLp u =
    EuclideanSpace.proj u (∑ b : B, M b k • (gradeOneCoordinate (s,b)).val)
  rw [roleTensorGrade_gradeOneCoordinate_apply,siteBlockLift]
  simp only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.coe_proj,gradeOneCoordinate,PiLp.single_apply]
  have hh (b : B) : u = (fun _ => (s,b)) ↔ u 0 = (s,b) := by
    refine ⟨fun h => congrFun h 0,fun h => ?_⟩
    funext i
    rwa [show i = 0 from Subsingleton.elim _ _]
  simp_rw [hh]
  by_cases h : (u 0).1 = s
  · rw [ite_eq_left h,Finset.sum_eq_single (u 0).2]
    · have he : u 0 = (s, (u 0).2) := Prod.ext h rfl
      rw [ite_eq_left he, mul_one]
    · intro b _ hb
      have hn : u 0 ≠ (s,b) := fun he => hb (congrArg Prod.snd he).symm
      simp [hn]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hn : u 0 ≠ (s,b) := fun he => h (congrArg Prod.fst he)
    simp [hn]

open Green17.HilbertUltra

theorem ternaryLimitRotation_physicalRawPrimitive
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (U : Ultrafilter ℕ) (s : ∀ i, S i) (k : Fin 2) :
    ternaryLimitRotation S U 1 (gradeClass _ U 1 (physicalRawPrimitive S s k)) =
      ∑ b : Fin 2, ternaryRotation b k • gradeClass _ U 1 (physicalRawPrimitive S s b) := by
  unfold ternaryLimitRotation
  rw [limitOperator_familyClass]
  change familyClassLinear (ternaryRoleGrade S 1) U _ =
    ∑ b : Fin 2, ternaryRotation b k •
      familyClassLinear (ternaryRoleGrade S 1) U (physicalRawPrimitive S s b)
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  funext i
  change roleTensorGrade (ternarySiteRotation (S i)) (gradeOneCoordinate (s i,k)) = _
  rw [ternarySiteRotation,roleTensorGrade_gradeOneCoordinate_siteBlock]
  simp only [Fin.sum_univ_two]
  rfl

end Green17.PhaseHaar
end

-- Green17/PhysicalHeadSites.lean
section
open Filter
namespace Green17.PhaseHaar

def physicalHeadSites (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (m : ℕ)
    (i : ℕ) (j : Fin m) : Fin (N i) :=
  if h : m ≤ N i then Fin.castLE h j else ⟨0,hN i⟩

def physicalTailSites (N : ℕ → ℕ) (m i : ℕ) : Set (Fin (N i)) :=
  {a | m ≤ a.val}

 
theorem physicalHeadSites_eventuallyDisjoint (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
    (U : Ultrafilter ℕ) (hgrow : Tendsto N (U : Filter ℕ) atTop) (m : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), Function.Injective (physicalHeadSites N hN m i) ∧
      ∀ a, physicalHeadSites N hN m i a ∉ physicalTailSites N m i := by
  filter_upwards [(tendsto_atTop.1 hgrow) m] with i hi
  constructor
  · intro a b h
    have he : Fin.castLE hi a = Fin.castLE hi b := by simpa only [physicalHeadSites,dite_eq_left hi] using h
    exact Fin.castLE_injective _ he
  · intro a
    simp only [physicalHeadSites,dite_eq_left hi,physicalTailSites,Set.mem_setOf_eq,Fin.val_castLE]
    exact Nat.not_le_of_lt a.isLt

end Green17.PhaseHaar
end

-- Green17/PhysicalRawGaussianLaw.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex
open scoped RealInnerProductSpace Topology MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

theorem matrixEuclideanMap_stdGaussian_gram {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ) :
    (stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap M) =
      multivariateGaussian 0 (M*Mᵀ) := by
  have hg : (M*Mᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  let f := matrixEuclideanMap M
  apply Measure.ext_of_charFun
  funext t
  have hpair (x : EuclideanSpace ℝ A) : ⟪f x,t⟫ = ⟪x,f.adjoint t⟫ :=
    (f.adjoint_inner_right x t).symm
  have hn : ‖f.adjoint t‖^2 = t ⬝ᵥ ((M*Mᵀ) *ᵥ t) := by
    rw [← real_inner_self_eq_norm_sq,← hpair]
    unfold f
    rw [matrixEuclideanMap_adjoint]
    change inner ℝ (toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp))) t = _
    rw [Matrix.mulVec_mulVec]
    simp [PiLp.inner_apply, Real.inner_apply, dotProduct, mul_comm]
  calc
    _ = charFun (stdGaussian (EuclideanSpace ℝ A)) (f.adjoint t) := by
      rw [charFun_apply,charFun_apply,integral_map f.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _ := by
      rw [charFun_stdGaussian,charFun_multivariateGaussian hg]
      simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, hn, neg_div]
      rw [← Complex.ofReal_pow,hn]

noncomputable def rawGaussianObservationMatrix :
    Matrix (Fin 2 × Fin 3) ternaryPhaseSupport ℝ :=
  fun j a => ternaryRoleGaussianMatrix j.2 a j.1

theorem rawGaussianObservation_matrixEval (x : EuclideanSpace ℝ ternaryPhaseSupport) (j : Fin 2 × Fin 3) :
    matrixEuclideanMap rawGaussianObservationMatrix x j = ternaryGaussianScore j.2 j.1 x := rfl

variable {K : Type} [Encodable K] (m : ℕ)
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (s : ∀ i, Fin m → S i)
variable (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

theorem physicalHybridCatalogue_raw_blockLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : PhysicalHybridMarginals m S U s D A ν) (r : Fin m) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j : Fin 2 × Fin 3 =>
      x (ternaryMixedRoleLabel (Sum.inl (r,j.1) : PhysicalHybridLabel (K := K) m) j.2)))) =
      (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
        (matrixEuclideanMap rawGaussianObservationMatrix) := by
  let f (j : Fin 2 × Fin 3) := ternaryMixedRoleLabel (Sum.inl (r,j.1) : PhysicalHybridLabel (K := K) m) j.2
  change (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3))) = _
  rw [hν (Fin 2 × Fin 3) f,matrixEuclideanMap_stdGaussian_gram]
  congr 1
  ext j l
  change primitiveListCovariance _ U
    (ternaryMixedRoleDegree (physicalHybridDegree m D))
    (ternaryMixedRoleCatalogue S (physicalHybridDegree m D) (physicalHybridFamily m S s D A))
    (f j) (f l) = _
  unfold f
  rw [ternaryMixedRole_covariance_label S U _ _]
  change primitivePairCovariance _ U (ternaryRoleImage S j.2 (physicalRawPrimitive S (fun i => s i r) j.1))
    (ternaryRoleImage S l.2 (physicalRawPrimitive S (fun i => s i r) l.1)) = _
  rw [physicalRawPrimitive_covariance S U _ _ _ _ _ _ true (Filter.Eventually.of_forall fun _ => by simp)]
  simp [rawGaussianObservationMatrix,Matrix.mul_apply]

end Green17.PhaseHaar
end

-- Green17/RawResidualRotation.lean
section
open Filter
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) {J : Type*} (s : J → ∀ i, S i)

noncomputable def rawScoreSpan : Submodule ℝ (GradeLimit (fun i => S i × Fin 2) U 1) :=
  Submodule.span ℝ (Set.range fun p : J × Fin 2 =>
    gradeClass _ U 1 (physicalRawPrimitive S (s p.1) p.2))

theorem rawScoreSpan_mem {j : J} {b : Fin 2} :
    gradeClass _ U 1 (physicalRawPrimitive S (s j) b) ∈ rawScoreSpan S U s :=
  Submodule.subset_span ⟨(j,b),rfl⟩

theorem rawScoreSpan_rotation {x : (GradeLimit (fun i => S i × Fin 2) U 1)} (hx : x ∈ rawScoreSpan S U s) :
    (ternaryLimitRotation S U 1) x ∈ rawScoreSpan S U s := by
  refine Submodule.span_induction (p := fun y _ => (ternaryLimitRotation S U 1) y ∈ rawScoreSpan S U s)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨j,b⟩,rfl⟩
    rw [ternaryLimitRotation_physicalRawPrimitive]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (rawScoreSpan_mem S U s)
  · simp
  · intro y z _ _ hy hz
    simpa only [map_add] using Submodule.add_mem _ hy hz
  · intro c y _ hy
    simpa only [map_smul] using Submodule.smul_mem (rawScoreSpan S U s) c hy

theorem rawScoreSpan_rotation_pow (k : ℕ) {x : (GradeLimit (fun i => S i × Fin 2) U 1)} (hx : x ∈ rawScoreSpan S U s) :
    ((ternaryLimitRotation S U 1) ^ k) x ∈ rawScoreSpan S U s := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact rawScoreSpan_rotation S U s ih

 
theorem rawScoreSpan_orthogonal_rotation (hU : (U : Filter ℕ) ≤ atTop)
    {x : (GradeLimit (fun i => S i × Fin 2) U 1)} (hx : x ∈ (rawScoreSpan S U s)ᗮ) :
    (ternaryLimitRotation S U 1) x ∈ (rawScoreSpan S U s)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left, ternaryLimitRotation_adjoint S U hU]
  exact hx _ (rawScoreSpan_rotation_pow S U s 5 hy)

end Green17.PhaseHaar
end

-- Green17/GlobalPhysicalCatalogue.lean
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ)

def globalPhysicalSite (r i : ℕ) : Fin (N i) :=
  if h : r < N i then ⟨r,h⟩ else ⟨0,hN i⟩

theorem globalPhysicalSite_window (hgrow : Tendsto N (U : Filter ℕ) atTop) (m : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), ∀ r : Fin m,
      globalPhysicalSite N hN r.val i = physicalHeadSites N hN m i r := by
  filter_upwards [(tendsto_atTop.1 hgrow) m] with i hi
  intro r
  simp only [globalPhysicalSite,physicalHeadSites,dite_eq_left (r.isLt.trans_le hi),dite_eq_left hi]
  rfl

variable (K : ℕ → Type) [∀ m, Encodable (K m)]
variable (D : ∀ m, K m → ℕ)
variable (A : ∀ m k, GradeFamilies (fun i => Fin (N i) × Fin 2) (D m k))

abbrev GlobalPhysicalLabel := (ℕ × Fin 2) ⊕ (Σ m, K m)

def globalPhysicalDegree : GlobalPhysicalLabel K → ℕ
  | .inl _ => 1
  | .inr ⟨m,k⟩ => D m k

noncomputable def globalPhysicalFamily :
    ∀ j, GradeFamilies (fun i => Fin (N i) × Fin 2) (globalPhysicalDegree K D j)
  | .inl ⟨r,k⟩ => physicalRawPrimitive (fun i => Fin (N i)) (globalPhysicalSite N hN r) k
  | .inr ⟨m,k⟩ => A m k

abbrev GlobalPhysicalMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals (fun i => Fin (N i)) U (globalPhysicalDegree K D)
    (globalPhysicalFamily N hN K D A) ν

theorem globalPhysicalDegree_pos (hD : ∀ m k, 0 < D m k) :
    ∀ j, 0 < globalPhysicalDegree K D j
  | .inl _ => Nat.one_pos
  | .inr ⟨m,k⟩ => hD m k

 
theorem exists_globalPhysicalCatalogue
    (hD : ∀ m k, 0 < D m k)
    (hA : ∀ m k, gradeClass _ U (D m k) (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D m k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), GlobalPhysicalMarginals N hN U K D A ν := by
  have hprim (j : GlobalPhysicalLabel K) :
      gradeClass _ U _ (globalPhysicalFamily N hN K D A j) ∈
        rolePrimitiveSpace (fun i => Fin (N i)) U (globalPhysicalDegree K D j) := by
    rcases j with ⟨r,k⟩ | ⟨m,k⟩
    · exact physicalRawPrimitive_primitive _ U _ k
    · exact hA m k
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model (fun i => Fin (N i)) U _ _
    (globalPhysicalDegree_pos K D hD) hprim
  exact ⟨ν,hν⟩

def globalPhysicalGroupLabel (m : ℕ) :
    ∀ t : PhysicalHybridGroup m, physicalHybridGroupIndex (K := K m) m t → GlobalPhysicalLabel K
  | .inl r, k => .inl (r.val,k)
  | .inr _, k => .inr ⟨m,k⟩

 
theorem globalPhysicalCatalogue_indep (m : ℕ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : GlobalPhysicalMarginals N hN U K D A ν)
    (hgrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < D m k)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i)) :
    iIndepFun (fun t (x : ℕ → ℝ)
      (j : physicalHybridGroupIndex (K := K m) m t × Fin 3) =>
      x (ternaryMixedRoleLabel (globalPhysicalGroupLabel K m t j.1) j.2)) (ν : Measure (ℕ → ℝ)) := by
  let P (t : PhysicalHybridGroup m) (i : ℕ) : Set (Fin (N i)) :=
    match t with | .inl r => {globalPhysicalSite N hN r.val i} | .inr _ => physicalTailSites N m i
  refine ternaryMixedRole_physical_groups_independent _ U _ _ ν hν
    (globalPhysicalDegree_pos K D hD) (globalPhysicalGroupLabel K m) P ?_ ?_
  · intro r t h
    filter_upwards [globalPhysicalSite_window N hN U hgrow m,
      physicalHeadSites_eventuallyDisjoint N hN U hgrow m] with i he hi
    rcases r with r | ⟨⟩ <;> rcases t with t | ⟨⟩
    · refine Set.disjoint_singleton_left.mpr ?_
      intro hz
      change globalPhysicalSite N hN r.val i ∈ ({globalPhysicalSite N hN t.val i} : Set (Fin (N i))) at hz
      exact h (congrArg Sum.inl (hi.1 (by simpa only [Set.mem_singleton_iff,he] using hz)))
    · exact Set.disjoint_singleton_left.mpr (by simpa only [he] using hi.2 r)
    · exact (Set.disjoint_singleton_left.mpr (by simpa only [he] using hi.2 t)).symm
    · exact (h rfl).elim
  · intro t k
    rcases t with r | ⟨⟩
    · change Fin 2 at k
      exact Filter.Eventually.of_forall fun i => gradeOneCoordinate_siteSupported _ k
    · exact hQ k

end Green17.PhaseHaar
end

-- Green17/RawResidualProjection.lean
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) {J : Type*} (s : J → ∀ i, S i)

noncomputable def physicalRawResidual : (GradeLimit (fun i => S i × Fin 2) U 1) →L[ℝ] (GradeLimit (fun i => S i × Fin 2) U 1) :=
  (rawScoreSpan S U s)ᗮ.starProjection

theorem physicalRawResidual_decompose (z : (GradeLimit (fun i => S i × Fin 2) U 1)) :
    physicalRawResidual S U s z + (Submodule.topologicalClosure (rawScoreSpan S U s)).starProjection z = z := by
  unfold physicalRawResidual
  let V := Submodule.topologicalClosure (rawScoreSpan S U s)
  have hz : z - V.starProjection z ∈ (rawScoreSpan S U s)ᗮ :=
    Submodule.orthogonal_closure (rawScoreSpan S U s) ▸ V.sub_starProjection_mem_orthogonal z
  have hv : V.starProjection z ∈ ((rawScoreSpan S U s)ᗮ)ᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact (V.orthogonalProjectionOnto z).property
  have he := Submodule.eq_starProjection_of_mem_orthogonal' hz hv
      (sub_add_cancel z (V.starProjection z)).symm
  change (rawScoreSpan S U s)ᗮ.starProjection z + V.starProjection z = z
  rw [he,sub_add_cancel]

theorem physicalRawResidual_rotate_orthogonal
    (hU : (U : Filter ℕ) ≤ atTop) (z : (GradeLimit (fun i => S i × Fin 2) U 1)) (k : ℕ) :
    ((ternaryLimitRotation S U 1) ^ k) (physicalRawResidual S U s z) ∈ (rawScoreSpan S U s)ᗮ := by
  induction k with
  | zero =>
    simpa only [pow_zero, ContinuousLinearMap.one_apply, physicalRawResidual, Submodule.starProjection_apply] using
      ((rawScoreSpan S U s)ᗮ.orthogonalProjectionOnto z).property
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact rawScoreSpan_orthogonal_rotation S U s hU ih

theorem physicalRawResidual_cross (hU : (U : Filter ℕ) ≤ atTop) (z : (GradeLimit (fun i => S i × Fin 2) U 1)) (k : ℕ)
    (j : J) (b : Fin 2) :
    ⟪gradeClass _ U 1 (physicalRawPrimitive S (s j) b),
      ((ternaryLimitRotation S U 1) ^ k) (physicalRawResidual S U s z)⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (physicalRawResidual_rotate_orthogonal S U s hU z k)
    _ (rawScoreSpan_mem S U s)

end Green17.PhaseHaar
end

-- Green17/GlobalPhysicalProduct.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (K : ℕ → Type) [∀ m, Encodable (K m)]
variable (D : ∀ m, K m → ℕ)
variable (A : ∀ m k, GradeFamilies (fun i => Fin (N i) × Fin 2) (D m k))

noncomputable def globalRawRead (r : ℕ) (x : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  toLp 2 (fun j => x (ternaryMixedRoleLabel (Sum.inl (r,j.1) : GlobalPhysicalLabel K) j.2))

def globalCoefficientRead (m : ℕ) (x : ℕ → ℝ) (j : K m × Fin 3) :=
  x (ternaryMixedRoleLabel (Sum.inr ⟨m,j.1⟩ : GlobalPhysicalLabel K) j.2)

theorem measurable_globalRawRead (r : ℕ) : Measurable (globalRawRead K r) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable

theorem measurable_globalCoefficientRead (m : ℕ) : Measurable (globalCoefficientRead K m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

noncomputable def gaussianRawObservationLaw : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3)) :=
  (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
    (Green17.matrixEuclideanMap rawGaussianObservationMatrix)

theorem globalPhysical_rawLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : GlobalPhysicalMarginals N hN U K D A ν) (r : ℕ) :
    (ν : Measure (ℕ → ℝ)).map (globalRawRead K r) = gaussianRawObservationLaw := by
  let f (j : Fin 2 × Fin 3) :=
    ternaryMixedRoleLabel (Sum.inl (r,j.1) : GlobalPhysicalLabel K) j.2
  change (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ (Fin 2 × Fin 3))) = _
  rw [hν (Fin 2 × Fin 3) f,gaussianRawObservationLaw,matrixEuclideanMap_stdGaussian_gram]
  congr 1
  ext j l
  change primitiveListCovariance _ U (ternaryMixedRoleDegree ((globalPhysicalDegree K D))) (ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree K D)) ((globalPhysicalFamily N hN K D A)))
    (f j) (f l) = _
  unfold f
  rw [ternaryMixedRole_covariance_label ((fun i => Fin (N i))) U _ _]
  change primitivePairCovariance _ U
    (ternaryRoleImage ((fun i => Fin (N i))) j.2 (physicalRawPrimitive ((fun i => Fin (N i))) (globalPhysicalSite N hN r) j.1))
    (ternaryRoleImage ((fun i => Fin (N i))) l.2 (physicalRawPrimitive ((fun i => Fin (N i))) (globalPhysicalSite N hN r) l.1)) = _
  rw [physicalRawPrimitive_covariance ((fun i => Fin (N i))) U _ _ _ _ _ _ true (Filter.Eventually.of_forall fun _ => by simp)]
  simp [rawGaussianObservationMatrix,Matrix.mul_apply]

 
set_option maxHeartbeats 900000 in
theorem globalPhysical_fixedHeadLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : GlobalPhysicalMarginals N hN U K D A ν)
    (hgrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < D m k) (m : ℕ)
    (hQ : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i)) :
    (ν : Measure (ℕ → ℝ)).map
      (fun x => ((fun r : Fin m => globalRawRead K r.val x),globalCoefficientRead K m x)) =
      (Measure.pi (fun _ : Fin m => gaussianRawObservationLaw)).prod
        ((ν : Measure (ℕ → ℝ)).map (globalCoefficientRead K m)) := by
  let X (r : Fin m) := globalRawRead K r.val
  let Y := globalCoefficientRead K m
  let Gp (i : PhysicalHybridGroup m) := physicalHybridGroupIndex (K := K m) m i × Fin 3 → ℝ
  let H (i : PhysicalHybridGroup m) := FiniteGroupType (EuclideanSpace ℝ (Fin 2 × Fin 3)) (K m × Fin 3 → ℝ) i
  let read (i : PhysicalHybridGroup m) (x : ℕ → ℝ)
      (j : physicalHybridGroupIndex (K := K m) m i × Fin 3) :=
    x (ternaryMixedRoleLabel (globalPhysicalGroupLabel K m i j.1) j.2)
  let q : ∀ i : PhysicalHybridGroup m, Gp i → H i := fun i => match i with
    | .inl _ => toLp 2
    | .inr _ => id
  have hq (i : PhysicalHybridGroup m) : Measurable (q i) := by
    rcases i with _ | _
    · change Measurable (toLp 2 : (Fin 2 × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2 × Fin 3))
      exact (PiLp.continuous_toLp 2 _).measurable
    · exact measurable_id
  have hind := globalPhysicalCatalogue_indep N hN U K D A m ν hν hgrow hD hQ
  have hi : iIndepFun (finiteGroupRead X Y) (ν : Measure (ℕ → ℝ)) := by
    have hc := hind.comp q hq
    have he : (fun i => q i ∘ read i) = finiteGroupRead X Y := by
      funext i
      rcases i with _ | _ <;> rfl
    rw [← he]
    exact hc
  have h := finiteGroup_productLaw (ν : Measure (ℕ → ℝ)) X Y
    (fun r => measurable_globalRawRead K r.val) (measurable_globalCoefficientRead K m) hi
  change (ν : Measure (ℕ → ℝ)).map (fun x => ((fun r => X r x),Y x)) = _
  rw [h]
  congr 1
  exact congrArg Measure.pi (funext (fun r : Fin m => globalPhysical_rawLaw N hN U K D A ν hν r.val))

 
theorem globalPhysical_allRawLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : GlobalPhysicalMarginals N hN U K D A ν)
    (hgrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < D m k) :
    (ν : Measure (ℕ → ℝ)).map (fun x r => globalRawRead K r x) =
      Measure.infinitePi (fun _ : ℕ => gaussianRawObservationLaw) := by
  have hd (r t : ℕ) (h : r ≠ t) : ∀ᶠ i in (U : Filter ℕ),
      Disjoint ({globalPhysicalSite N hN r i} : Set (Fin (N i))) {globalPhysicalSite N hN t i} := by
    filter_upwards [(tendsto_atTop.1 hgrow) (max r t + 1)] with i hi
    have hr : r < N i := (Nat.lt_succ_of_le (Nat.le_max_left _ _)).trans_le hi
    have ht : t < N i := (Nat.lt_succ_of_le (Nat.le_max_right _ _)).trans_le hi
    refine Set.disjoint_singleton_left.mpr ?_
    intro hh
    have he := congrArg Fin.val (Set.mem_singleton_iff.mp hh)
    exact h (by simpa only [globalPhysicalSite,dite_eq_left hr,dite_eq_left ht] using he)
  have hI := ternaryMixedRole_physical_groups_independent ((fun i => Fin (N i))) U ((globalPhysicalDegree K D)) ((globalPhysicalFamily N hN K D A)) ν hν
    (globalPhysicalDegree_pos K D hD) (fun (r : ℕ) (k : Fin 2) => Sum.inl (r,k))
    (fun r i => {globalPhysicalSite N hN r i}) hd
      (fun r k => Filter.Eventually.of_forall fun i => gradeOneCoordinate_siteSupported _ k)
  let f (_ : ℕ) : (Fin 2 × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2 × Fin 3) := toLp 2
  have hI' : iIndepFun (globalRawRead K) (ν : Measure (ℕ → ℝ)) :=
    hI.comp f (fun _ => (PiLp.continuous_toLp 2 _).measurable)
  rw [hI'.map_fun_eq_infinitePi_map (measurable_globalRawRead K)]
  congr 1
  exact funext (globalPhysical_rawLaw N hN U K D A ν hν)

end Green17.PhaseHaar
end
