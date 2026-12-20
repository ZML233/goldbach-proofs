import Mathlib.Analysis.InnerProductSpace.l2Space
import Conjectures.BenGreen.BinaryStepCount.Pack012
import Conjectures.BenGreen.BinaryStepCount.Pack014
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack054
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack057
import Conjectures.BenGreen.BinaryStepCount.Pack058
import Conjectures.BenGreen.BinaryStepCount.Pack060

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/SharedRoleFromRead.lean
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.SymmetricChaos

variable {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (ν : Measure Ω) (μ : Measure Ξ)
variable (j₀ : J) (read : J → Ω → Ξ)
variable (hread : ∀ j, MeasurePreserving (read j) ν μ)
include j₀

 
theorem exists_role_L2_of_common_formulas
    (f : ℕ → Ξ → ℝ) (hf : ∀ n, Measurable (f n))
    (v : J → ℕ → (Ω →₂[ν] ℝ)) (z : J → Ω →₂[ν] ℝ)
    (hv : ∀ j n, (v j n : Ω → ℝ) =ᵐ[ν] f n ∘ read j)
    (hz : ∀ j, Tendsto (v j) atTop (𝓝 (z j))) :
    ∃ p : Ξ →₂[μ] ℝ, ∀ j,
      z j = Lp.compMeasurePreserving (read j) (hread j) p := by
  have hL (n : ℕ) : MemLp (f n) 2 μ := by
    rw [← (hread j₀).map_eq]
    exact (memLp_map_measure_iff (hf n).aestronglyMeasurable (hread j₀).aemeasurable).2
      ((memLp_congr_ae (hv j₀ n)).mp (Lp.memLp _))
  let p n := (hL n).toLp (f n)
  have hp (j : J) (n : ℕ) :
      Lp.compMeasurePreserving (read j) (hread j) (p n) = v j n := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (p n) (hread j)).trans
      (((hread j).quasiMeasurePreserving.ae_eq_comp (hL n).coeFn_toLp).trans (hv j n).symm)
  obtain ⟨P,_,hP⟩ := exists_shared_role_L2_completion j₀ read hread p z (fun j => by
    simp_rw [hp]
    exact hz j)
  exact ⟨P,hP⟩

end Green17.SymmetricChaos
end

-- Green17/GaussianDifferenceSeries.lean
section
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

 
theorem gramDifferenceSeries_hasSum_transfer (x : Bool ⊕ J → E) (y : Bool ⊕ J → F)
    (h : ∀ a b, ⟪x a,x b⟫_ℝ = ⟪y a,y b⟫_ℝ) (b : J → ℝ)
    (hx : HasSum (fun j => b j • x (.inr j)) (x (.inl true) - x (.inl false))) :
    HasSum (fun j => b j • y (.inr j)) (y (.inl true) - y (.inl false)) := by
  let p : Unit ⊕ J → E := Sum.elim (fun _ => x (.inl true) - x (.inl false)) (fun j => x (.inr j))
  let q : Unit ⊕ J → F := Sum.elim (fun _ => y (.inl true) - y (.inl false)) (fun j => y (.inr j))
  have hq (a b : Unit ⊕ J) : ⟪p a,p b⟫_ℝ = ⟪q a,q b⟫_ℝ := by
    cases a <;> cases b <;> simp only [p,q,Sum.elim_inl,Sum.elim_inr,inner_sub_left,inner_sub_right,h]
  exact gramSeries_hasSum_transfer p q hq b hx

end Green17.SymmetricChaos
end

-- Green17/CoordinateReadComposition.lean
section
open MeasureTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos

theorem wickRestrictLp_exists_measurable_factor (Q : Set ℕ) (μ : Measure (ℕ → ℝ))
    (v : (ℕ → ℝ) →₂[μ] ℝ) (hv : v ∈ Set.range (wickRestrictLp Q μ)) :
    ∃ f : (Q → ℝ) → ℝ, Measurable f ∧
      (v : (ℕ → ℝ) → ℝ) =ᵐ[μ] f ∘ wickRestrict Q := by
  obtain ⟨z,rfl⟩ := hv
  let mp : MeasurePreserving (wickRestrict Q) μ (μ.map (wickRestrict Q)) :=
    ⟨(continuous_wickRestrict Q).measurable,rfl⟩
  have hz := (Lp.memLp z).aestronglyMeasurable.aemeasurable
  exact ⟨hz.mk z,hz.measurable_mk,
    (Lp.coeFn_compMeasurePreserving z mp).trans (mp.quasiMeasurePreserving.ae_eq_comp hz.ae_eq_mk)⟩

theorem mem_wickRestrictLp_range_of_measurable_factor (Q : Set ℕ) (μ : Measure (ℕ → ℝ))
    (v : (ℕ → ℝ) →₂[μ] ℝ) (f : (Q → ℝ) → ℝ) (hf : Measurable f)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[μ] f ∘ wickRestrict Q) :
    v ∈ Set.range (wickRestrictLp Q μ) := by
  let mp : MeasurePreserving (wickRestrict Q) μ (μ.map (wickRestrict Q)) :=
    ⟨(continuous_wickRestrict Q).measurable,rfl⟩
  have hL : MemLp f 2 (μ.map (wickRestrict Q)) :=
    (memLp_map_measure_iff hf.aestronglyMeasurable mp.aemeasurable).mpr
      ((memLp_congr_ae hv).mp (Lp.memLp v))
  refine ⟨hL.toLp f,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hL.toLp f) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp hL.coeFn_toLp).trans hv.symm)

 
theorem coordinateRead_restrictLp_range
    (P Q : Set ℕ) (μ ν : Measure (ℕ → ℝ)) (r : ℕ → ℕ)
    (hr : MeasurePreserving (coordinateRelabel r) ν μ)
    (v : (ℕ → ℝ) →₂[μ] ℝ) (hv : v ∈ Set.range (wickRestrictLp P μ))
    (hR : ∀ k : P, ∃ f : (Q → ℝ) → ℝ, Measurable f ∧
      (fun x : ℕ → ℝ => x (r k.val)) =ᵐ[ν] f ∘ wickRestrict Q) :
    (Lp.compMeasurePreservingₗᵢ ℝ (coordinateRelabel r) hr) v ∈ Set.range (wickRestrictLp Q ν) := by
  obtain ⟨g,hg,hvg⟩ := wickRestrictLp_exists_measurable_factor P μ v hv
  choose f hf hfA using hR
  let F (z : Q → ℝ) (k : P) := f k z
  have hF : Measurable F := measurable_pi_iff.2 hf
  have hA : wickRestrict P ∘ coordinateRelabel r =ᵐ[ν] F ∘ wickRestrict Q := by
    have H := ae_all_iff.2 hfA
    filter_upwards [H] with x hx
    exact funext hx
  apply mem_wickRestrictLp_range_of_measurable_factor Q ν _ (g ∘ F) (hg.comp hF)
  exact (Lp.coeFn_compMeasurePreserving v hr).trans
    ((hr.quasiMeasurePreserving.ae_eq_comp hvg).trans (hA.fun_comp g))

end Green17.SymmetricChaos
end

-- Green17/PhysicalRawOrthonormal.lean
section
open Filter WithLp
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)

noncomputable def globalPhysicalRawVector (p : ℕ × Fin 2) :
    GradeLimit (fun i => Fin (N i) × Fin 2) U 1 :=
  gradeClass _ U 1 (physicalRawPrimitive (fun i => Fin (N i))
    (globalPhysicalSite N hN p.1) p.2)

theorem globalPhysicalRawVector_orthonormal (hGrow : Tendsto N (U : Filter ℕ) atTop) :
    Orthonormal ℝ (globalPhysicalRawVector N hN U) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  let fp := physicalRawPrimitive (fun i => Fin (N i)) (globalPhysicalSite N hN p.1) p.2
  let fq := physicalRawPrimitive (fun i => Fin (N i)) (globalPhysicalSite N hN q.1) q.2
  have hl := tendsto_inner_familyClass _ U fp fq
  have he : (fun i => inner ℝ (fp.val i) (fq.val i)) =ᶠ[(U : Filter ℕ)]
      fun _ => if p = q then (1:ℝ) else 0 := by
    filter_upwards [(tendsto_atTop.1 hGrow) (max p.1 q.1 + 1)] with i hi
    have hp : p.1 < N i := (Nat.lt_succ_of_le (le_max_left _ _)).trans_le hi
    have hq : q.1 < N i := (Nat.lt_succ_of_le (le_max_right _ _)).trans_le hi
    let a := (globalPhysicalSite N hN p.1 i,p.2)
    let b := (globalPhysicalSite N hN q.1 i,q.2)
    have hc : (fun _ : Fin 1 => a) = (fun _ => b) ↔ p = q := by
      constructor
      · intro H
        have H' := congrFun H 0
        apply Prod.ext
        · have H'' := congrArg (fun z : Fin (N i) × Fin 2 => z.1.val) H'
          simpa only [a,b,globalPhysicalSite,dite_eq_left hp,dite_eq_left hq] using H''
        · exact congrArg (fun z : Fin (N i) × Fin 2 => z.2) H'
      · intro h; subst q; rfl
    change ⟪EuclideanSpace.single (fun _ : Fin 1 => a) (1:ℝ),
      EuclideanSpace.single (fun _ : Fin 1 => b) (1:ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul,PiLp.single_apply,hc]
  exact tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds

end Green17.PhaseHaar
end

-- Green17/RawClosedSpanExpansion.lean
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (v : I → E)

 
theorem rawClosedSpan_hasSum (hv : Orthonormal ℝ v) (z : E) :
    HasSum (fun j => ⟪v j,z⟫_ℝ • v j) ((((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).starProjection z) := by
  let x (j : I) : ((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v)))) := ⟨v j,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,rfl⟩)⟩
  have hx : Orthonormal ℝ x :=
    (Submodule.subtypeₗᵢ ((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).orthonormal_comp_iff.1 hv
  have h0 : (Submodule.span ℝ (Set.range x))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    have hu' (j : I) : ⟪v j,(u:E)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hu (x j) (Submodule.subset_span ⟨j,rfl⟩)
    have ho : (u:E) ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j,rfl⟩ := hy; exact hu' j
      | zero => simp
      | add a b _ _ ha hb => simp [inner_add_left,ha,hb]
      | smul a b _ hb => simp [real_inner_smul_left,hb]
    have hh : (u:E) ∈ (Submodule.topologicalClosure (Submodule.span ℝ (Set.range v)))ᗮ := (Submodule.orthogonal_closure ((Submodule.span ℝ (Set.range v)))).symm ▸ ho
    have hself := (Submodule.mem_orthogonal _ _).mp hh (u:E) u.property
    rw [Submodule.mem_bot]
    exact Subtype.ext (inner_self_eq_zero.mp hself)
  let b := HilbertBasis.mkOfOrthogonalEqBot hx h0
  have hb (j : I) : (b j : ((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))) = x j := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hx h0) j
  have hsum := (b.hasSum_orthogonalProjectionOnto z).mapL (((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).subtypeL
  simpa only [hb,Submodule.subtypeL_apply,Submodule.coe_smul,Submodule.starProjection_apply,x] using hsum

 
theorem rawClosedSpan_hasSum_subtype (hv : Orthonormal ℝ v) (z : E)
    (Q : I → Prop) [DecidablePred Q] (hQ : ∀ j, ¬Q j → ⟪v j,z⟫_ℝ = 0) :
    HasSum (fun j => if Q j then ⟪v j,z⟫_ℝ • v j else 0) ((((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).starProjection z) := by
  classical
  have he : (fun j => if Q j then ⟪v j,z⟫_ℝ • v j else 0) = fun j => ⟪v j,z⟫_ℝ • v j := by
    funext j
    by_cases h : Q j <;> simp [h,hQ]
  rw [he]
  exact rawClosedSpan_hasSum v hv z

end Green17.PhaseHaar
end

-- Green17/RawResidualCatalogue.lean
section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable {J : Type*} (s : J → ∀ i, S i)

noncomputable def physicalResidualFamily {d : ℕ}
    (a : GradeFamilies (fun i => S i × Fin 2) d) : GradeFamilies (fun i => S i × Fin 2) d := by
  by_cases h : d = 1
  · subst d
    exact Classical.choose (familyClass_surjective _ U hU
      (physicalRawResidual S U s (gradeClass _ U 1 a)))
  · exact a

theorem physicalResidualFamily_one
    (a : GradeFamilies (fun i => S i × Fin 2) 1) :
    gradeClass _ U 1 (physicalResidualFamily S U hU s a) =
      physicalRawResidual S U s (gradeClass _ U 1 a) := by
  unfold physicalResidualFamily
  simp only [dite_true]
  exact Classical.choose_spec (familyClass_surjective _ U hU
    (physicalRawResidual S U s (gradeClass _ U 1 a)))

theorem physicalResidualFamily_ne_one {d : ℕ} (hd : d ≠ 1)
    (a : GradeFamilies (fun i => S i × Fin 2) d) :
    physicalResidualFamily S U hU s a = a := by
  simp [physicalResidualFamily,hd]

theorem physicalResidualFamily_primitive {d : ℕ}
    (a : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ rolePrimitiveSpace S U d) :
    gradeClass _ U d (physicalResidualFamily S U hU s a) ∈ rolePrimitiveSpace S U d := by
  by_cases hd : d = 1
  · subst d
    exact degree_one_is_primitive _ U _
  · simpa only [physicalResidualFamily_ne_one S U hU s hd] using ha

 
theorem physicalResidualFamily_cross_raw {d : ℕ}
    (a : GradeFamilies (fun i => S i × Fin 2) d) (p : J) (b : Fin 2) (j l : Fin 3) :
    primitivePairCovariance _ U (ternaryRoleImage S j (physicalRawPrimitive S (s p) b))
      (ternaryRoleImage S l (physicalResidualFamily S U hU s a)) = 0 := by
  by_cases hd : d = 1
  · subst d
    rw [primitivePairCovariance_same_grade,ternaryLimitRole_crossInner S U hU,
      physicalResidualFamily_one,physicalRawResidual_cross S U s hU,mul_zero,mul_zero]
  · unfold primitivePairCovariance
    rw [dite_eq_right hd]

end Green17.PhaseHaar
end

-- Green17/PhysicalRawTailExpansion.lean
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
variable {m : ℕ} (a : GradeFamilies (fun i => Fin (N i) × Fin 2) 1)
include hU hGrow

theorem globalPhysicalRawVector_complement_orthogonal
    (ha : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (a.val i))
    (p : ℕ × Fin 2) (hp : p.1 < m) :
    ⟪globalPhysicalRawVector N hN U p,gradeClass _ U 1 a⟫_ℝ = 0 := by
  let S := fun i => Fin (N i)
  let b := physicalRawPrimitive S (globalPhysicalSite N hN p.1) p.2
  have H := physicalRawPrimitive_complement_covariance S U (globalPhysicalSite N hN p.1)
    (physicalTailSites N m) p.2 a 0 0 (by
      filter_upwards [ha, (tendsto_atTop.1 hGrow) m] with i hai hi
      have hpi := hp.trans_le hi
      refine ⟨?_,hai⟩
      change ¬m ≤ (globalPhysicalSite N hN p.1 i).val
      rw [globalPhysicalSite,dite_eq_left hpi]
      exact Nat.not_le_of_lt hp)
  rw [primitivePairCovariance_same_grade] at H
  change (Nat.factorial 1 : ℝ) * ⟪gradeClass _ U 1 (ternaryRoleImage S 0 b),
    gradeClass _ U 1 (ternaryRoleImage S 0 a)⟫_ℝ = 0 at H
  rw [ternaryLimitRole_crossInner S U hU] at H
  simpa only [Nat.factorial_one,Nat.cast_one,one_mul,roleDamping,roleRotationPower,ite_true,
    pow_zero, ContinuousLinearMap.one_apply, b, globalPhysicalRawVector] using H

 
set_option maxHeartbeats 900000 in
theorem globalPhysicalRawVector_complement_hasSum
    (ha : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (a.val i)) :
    HasSum (fun p : ℕ × Fin 2 => if m ≤ p.1 then
      ⟪globalPhysicalRawVector N hN U p,gradeClass _ U 1 a⟫_ℝ •
        globalPhysicalRawVector N hN U p else 0)
      (gradeClass _ U 1 a - physicalRawResidual (fun i => Fin (N i)) U
        (fun p : ℕ => globalPhysicalSite N hN p) (gradeClass _ U 1 a)) := by
  let v := globalPhysicalRawVector N hN U
  let z := gradeClass _ U 1 a
  let S := fun i => Fin (N i)
  let s := fun p : ℕ => globalPhysicalSite N hN p
  have H := rawClosedSpan_hasSum_subtype v (globalPhysicalRawVector_orthonormal N hN U hGrow) z
    (fun p => m ≤ p.1) (fun p hp =>
      globalPhysicalRawVector_complement_orthogonal N hN U hU hGrow a ha p (Nat.lt_of_not_ge hp))
  have hh := physicalRawResidual_decompose S U s z
  have he : (rawScoreSpan S U s).topologicalClosure.starProjection z =
      z - physicalRawResidual S U s z := by
    apply eq_sub_of_add_eq
    rwa [add_comm]
  have hg : (Submodule.span ℝ (Set.range v)) = rawScoreSpan S U s := rfl
  rw [hg, he] at H
  exact H

end Green17.PhaseHaar
end

-- Green17/PhysicalGaussianResidualModel.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (s : J → ∀ i, S i) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

abbrev PhysicalResidualLabel (J K : Type) := (J × Fin 2) ⊕ (K ⊕ K)

def physicalResidualDegree : PhysicalResidualLabel J K → ℕ
  | .inl _ => 1
  | .inr (.inl k) => D k
  | .inr (.inr k) => D k

noncomputable def physicalResidualCatalogue :
    ∀ k, GradeFamilies (fun i => S i × Fin 2) (physicalResidualDegree (J := J) D k)
  | .inl ⟨j,b⟩ => physicalRawPrimitive S (s j) b
  | .inr (.inl k) => A k
  | .inr (.inr k) => physicalResidualFamily S U hU s (A k)

def physicalResidualRawRead (x : ℕ → ℝ) (j : (J × Fin 2) × Fin 3) : ℝ :=
  x (ternaryMixedRoleLabel (Sum.inl j.1 : PhysicalResidualLabel J K) j.2)

def physicalResidualTailRead (x : ℕ → ℝ) (k : K × Fin 3) : ℝ :=
  x (ternaryMixedRoleLabel (Sum.inr (Sum.inr k.1) : PhysicalResidualLabel J K) k.2)

set_option maxHeartbeats 250000 in

 
theorem exists_physicalGaussianResidual_model
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U _ (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      TernaryMixedRoleMarginals S U (physicalResidualDegree (J := J) D)
        (physicalResidualCatalogue S U hU s D A) ν ∧
      IndepFun (physicalResidualRawRead (J := J) (K := K))
        (physicalResidualTailRead (J := J) (K := K)) (ν : Measure (ℕ → ℝ)) := by
  let D' := physicalResidualDegree (J := J) D
  let A' := physicalResidualCatalogue S U hU s D A
  have hD' (k : PhysicalResidualLabel J K) : 0 < D' k := by
    rcases k with ⟨_,_⟩ | (k | k)
    · exact Nat.one_pos
    · exact hD k
    · exact hD k
  have hA' (k : PhysicalResidualLabel J K) : gradeClass _ U _ (A' k) ∈ rolePrimitiveSpace S U (D' k) := by
    rcases k with ⟨j,b⟩ | (k | k)
    · exact physicalRawPrimitive_primitive _ U (s j) b
    · exact hA k
    · exact physicalResidualFamily_primitive S U hU s _ (hA k)
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U D' A' hD' hA'
  change ∃ ν : ProbabilityMeasure (ℕ → ℝ), TernaryMixedRoleMarginals S U D' A' ν ∧ _
  refine ⟨ν,hν,?_⟩
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E : ℕ → ℕ := ternaryMixedRoleDegree D'
  let B : ∀ k, GradeFamilies β (E k) := ternaryMixedRoleCatalogue S D' A'
  let C : ℕ → ℕ → ℝ := primitiveListCovariance β U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (E ∘ g) (fun k => B (g k))
  let pf (j : (J × Fin 2) × Fin 3) :=
    ternaryMixedRoleLabel (Sum.inl j.1 : PhysicalResidualLabel J K) j.2
  let tf (k : K × Fin 3) :=
    ternaryMixedRoleLabel (Sum.inr (Sum.inr k.1) : PhysicalResidualLabel J K) k.2
  refine gaussianCoordinateLaws_indep_prefix_tail ν C
    (primitiveCoordinateLaws β U E B ν hν) hps pf tf ?_
  rintro ⟨⟨p,b⟩,j⟩ ⟨k,l⟩
  change C (ternaryMixedRoleLabel (Sum.inl (p,b) : PhysicalResidualLabel J K) j)
    (ternaryMixedRoleLabel (Sum.inr (Sum.inr k) : PhysicalResidualLabel J K) l) = 0
  exact (ternaryMixedRole_covariance_label S U D' A'
    (Sum.inl (p,b)) (Sum.inr (Sum.inr k)) j l).trans
    (physicalResidualFamily_cross_raw S U hU s (A k) p b j l)

end Green17.PhaseHaar
end

-- Green17/PhysicalResidualCoupling.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

abbrev ComplementResidualIndex := (ℕ × ℕ) ⊕ Unit

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))

def complementResidualDegree (d : ℕ → ℕ → ℕ) : ComplementResidualIndex → ℕ
  | .inl (m,k) => d m k
  | .inr _ => 1

noncomputable def complementResidualFamily :
    ∀ k, GradeFamilies (FullRoleSpace N) (complementResidualDegree d k)
  | .inl (m,k) => A m k
  | .inr _ => 0

def complementResidualEmbed :
    GlobalPhysicalLabel (fun _ => ℕ) → PhysicalResidualLabel ℕ ComplementResidualIndex
  | .inl p => .inl p
  | .inr ⟨m,k⟩ => .inr (.inl (.inl (m,k)))

def complementResidualRoleEmbed (p : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3) :
    PhysicalResidualLabel ℕ ComplementResidualIndex × Fin 3 := (complementResidualEmbed p.1,p.2)

def complementResidualZero : PhysicalResidualLabel ℕ ComplementResidualIndex × Fin 3 :=
  (.inr (.inl (.inr ())),0)

noncomputable def complementResidualRename : ℕ → ℕ :=
  encodedCatalogueSubset complementResidualRoleEmbed complementResidualZero

theorem complementResidualRename_role (p : GlobalPhysicalLabel (fun _ => ℕ)) (j : Fin 3) :
    complementResidualRename (ternaryMixedRoleLabel p j) = ternaryMixedRoleLabel (complementResidualEmbed p) j :=
  encodedCatalogueSubset_encode _ _ (p,j)

set_option maxHeartbeats 500000 in
theorem complementResidual_oldMarginals
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : TernaryMixedRoleMarginals (fun i => Fin (N i)) U
      (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
      (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
        (complementResidualDegree d) (complementResidualFamily N d A)) ν) :
    GlobalPhysicalMarginals N hN U (fun _ => ℕ) d A
      (ν.map (coordinateRelabel complementResidualRename)) := by
  let S := fun i => Fin (N i)
  let D := globalPhysicalDegree (fun _ => ℕ) d
  let B := globalPhysicalFamily N hN (fun _ => ℕ) d A
  let D' := physicalResidualDegree (J := ℕ) (complementResidualDegree d)
  let B' := physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
    (complementResidualDegree d) (complementResidualFamily N d A)
  let DE : (GlobalPhysicalLabel (fun _ => ℕ) × Fin 3) → ℕ := D ∘ Prod.fst
  let EE : (PhysicalResidualLabel ℕ ComplementResidualIndex × Fin 3) → ℕ := D' ∘ Prod.fst
  let b := ternaryMixedRoleFamily S D B
  let b' := ternaryMixedRoleFamily S D' B'
  have hd (p) : EE (complementResidualRoleEmbed p) = DE p := by
    rcases p with ⟨(p | ⟨m,k⟩),j⟩ <;> rfl
  have hb (p) : transportGradeFamilies (FullAtomSpace N) (hd p)
      (b' (complementResidualRoleEmbed p)) = b p := by
    rcases p with ⟨(p | ⟨m,k⟩),j⟩ <;> rfl
  have hz : EE complementResidualZero = 1 := rfl
  have hBz : transportGradeFamilies (FullAtomSpace N) hz (b' complementResidualZero) = 0 := by
    change ternaryRoleImage S 0 (0 : GradeFamilies (FullRoleSpace N) 1) = 0
    apply Subtype.ext
    funext i
    change roleTensorGrade (ternaryRoleSite (S i) 0) 0 = 0
    exact map_zero (roleTensorGradeOperator (ternaryRoleSite (S i) 0) 1)
  exact ambientMarginals_encodedSubset (FullAtomSpace N) U DE EE b b'
    complementResidualRoleEmbed complementResidualZero hd hb hz hBz ν hν

set_option maxHeartbeats 600000 in

 
theorem exists_complementResidual_extension
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : GlobalPhysicalMarginals N hN U (fun _ => ℕ) d A ν)
    (hD : ∀ m k, 0 < d m k)
    (hA : ∀ m k, gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (d m k)) :
    ∃ ξ : ProbabilityMeasure (ℕ → ℝ),
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree d) (complementResidualFamily N d A)) ξ ∧
      IndepFun (physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex))
        (physicalResidualTailRead (J := ℕ) (K := ComplementResidualIndex)) (ξ : Measure (ℕ → ℝ)) ∧
      ξ.map (coordinateRelabel complementResidualRename) = ν := by
  let S := fun i => Fin (N i)
  let D := complementResidualDegree d
  let B := complementResidualFamily N d A
  have hd (k : ComplementResidualIndex) : 0 < D k := by
    rcases k with ⟨m,k⟩ | ⟨⟩
    · exact hD m k
    · exact Nat.one_pos
  have hb (k : ComplementResidualIndex) : gradeClass _ U _ (B k) ∈ rolePrimitiveSpace S U (D k) := by
    rcases k with ⟨m,k⟩ | ⟨⟩
    · exact hA m k
    · exact degree_one_is_primitive _ U _
  obtain ⟨ξ,hξ,hI⟩ := exists_physicalGaussianResidual_model S U hU (globalPhysicalSite N hN) D B hd hb
  refine ⟨ξ,hξ,hI,?_⟩
  let D₀ := globalPhysicalDegree (fun _ => ℕ) d
  let B₀ := globalPhysicalFamily N hN (fun _ => ℕ) d A
  let E : ℕ → ℕ := ternaryMixedRoleDegree D₀
  let F : ∀ k, GradeFamilies (FullAtomSpace N) (E k) := ternaryMixedRoleCatalogue S D₀ B₀
  exact gaussianCoordinateLaws_unique _ _ _
    (primitiveCoordinateLaws _ U E F _ (complementResidual_oldMarginals N hN U hU d A ξ hξ))
    (primitiveCoordinateLaws _ U E F _ hν)

end Green17.PhaseHaar
end

-- Green17/GlobalComplementRawApproximants.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (X : ∀ m, ℕ → ∀ i, (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ)
set_option maxHeartbeats 1000000 in

 
theorem globalComplement_rawPhase_with_approximants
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
      (∃ v : ℕ → ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
        (∀ r p, q r = .inl p → ∀ a,
          (v r a : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
            (globalComplementExpression N U F p.1 (Nat.pair p.2.1 a) p.2.2).eval
              (FullAtomSpace N) U
              (ternaryMixedRoleDegree (globalPhysicalDegree (fun _ => ℕ)
                (fun m => catalogueDegrees U (FullRoleSpace N) (b m))))
              (ternaryMixedRoleCatalogue (fun i => Fin (N i))
                (globalPhysicalDegree (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m)))
                (globalPhysicalFamily N hN (fun _ => ℕ)
                  (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
                  (fun m => catalogueFamilies U (FullRoleSpace N) (b m))))) ∧
        ∀ r, Tendsto (v r) atTop (𝓝 (Z r))) ∧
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
  refine ⟨F,ν,Z,hν,hZ,?_,⟨v,?_,hvLim⟩,hZ'⟩
  rotate_left
  · intro r p hp a
    have H := hv r a
    simpa only [M,hp] using H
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

-- Green17/GaussianSameRoleGram.lean
section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {L : Type} [Encodable L]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : L → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)

noncomputable def sameRoleLpCoordinate (j : Fin 3) (k : L) :
    (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ :=
  let E : ℕ → ℕ := ternaryMixedRoleDegree D
  let B : ∀ k, GradeFamilies (fun i => S i × ternaryPhaseSupport) (E k) :=
    ternaryMixedRoleCatalogue S D A
  gaussianCoordinateL2 ν _ (primitiveCoordinateLaws _ U E B ν hν) (ternaryMixedRoleLabel k j)

theorem sameRoleLpCoordinate_ae (j : Fin 3) (k : L) :
    (sameRoleLpCoordinate S U D A ν hν j k : (ℕ → ℝ) → ℝ)
      =ᵐ[(ν : Measure (ℕ → ℝ))] fun x => x (ternaryMixedRoleLabel k j) :=
  by
    let E : ℕ → ℕ := ternaryMixedRoleDegree D
    let B : ∀ k, GradeFamilies (fun i => S i × ternaryPhaseSupport) (E k) :=
      ternaryMixedRoleCatalogue S D A
    exact gaussianCoordinateL2_ae ν _ (primitiveCoordinateLaws _ U E B ν hν) (ternaryMixedRoleLabel k j)

include hU in
theorem sameRoleLpCoordinate_inner (j : Fin 3) (a b : L) :
    ⟪sameRoleLpCoordinate S U D A ν hν j a,sameRoleLpCoordinate S U D A ν hν j b⟫_ℝ =
      primitivePairCovariance _ U (A a) (A b) := by
  let E : ℕ → ℕ := ternaryMixedRoleDegree D
  let B : ∀ k, GradeFamilies (fun i => S i × ternaryPhaseSupport) (E k) :=
    ternaryMixedRoleCatalogue S D A
  let C : ℕ → ℕ → ℝ := primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef _ U (E ∘ g) (fun k => B (g k))
  exact (gaussianCoordinateL2_inner ν C (primitiveCoordinateLaws _ U E B ν hν) hps
    (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b j)).trans
    (ternaryMixedRole_sameRoleCovariance S U hU D A a b j)

include hU in
theorem sameRoleLpCoordinate_degreeOne_inner (j : Fin 3) (a b : L)
    (ha : D a = 1) (hb : D b = 1) :
    ⟪sameRoleLpCoordinate S U D A ν hν j a,sameRoleLpCoordinate S U D A ν hν j b⟫_ℝ =
      ⟪gradeClass _ U 1 (transportGradeFamilies _ ha (A a)),
        gradeClass _ U 1 (transportGradeFamilies _ hb (A b))⟫_ℝ := by
  rw [sameRoleLpCoordinate_inner S U hU]
  rw [← primitivePairCovariance_transport _ U (A a) (A b) ha hb,primitivePairCovariance_same_grade]
  simp

include hU in
theorem sameRoleLpCoordinate_eq_of_family_eq (j : Fin 3) (a b : L)
    (h : D a = D b) (hab : transportGradeFamilies _ h (A a) = A b) :
    sameRoleLpCoordinate S U D A ν hν j a = sameRoleLpCoordinate S U D A ν hν j b := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left,inner_sub_right,sameRoleLpCoordinate_inner S U hU]
  have h1 := primitivePairCovariance_transport _ U (A a) (A a) h h
  have h2 := primitivePairCovariance_transport _ U (A a) (A b) h rfl
  have h3 := primitivePairCovariance_transport _ U (A b) (A a) rfl h
  rw [hab] at h1
  rw [hab] at h2 h3
  change primitivePairCovariance _ U (A b) (A b) = primitivePairCovariance _ U (A a) (A b) at h2
  change primitivePairCovariance _ U (A b) (A b) = primitivePairCovariance _ U (A b) (A a) at h3
  rw [← h1,← h2,← h3]
  ring

end Green17.PhaseHaar
end

-- Green17/GlobalCommonRoleCoefficients.lean
section
open Filter MeasureTheory Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

abbrev WholeRoleKey := GlobalPhysicalLabel (fun _ => ℕ)
noncomputable def wholeRoleKeyAt (n : ℕ) : WholeRoleKey :=
  (Function.partialInv (Encodable.encode : WholeRoleKey → ℕ) n).getD (.inl (0,0))

theorem wholeRoleKeyAt_encode (k : WholeRoleKey) : wholeRoleKeyAt (Encodable.encode k) = k := by
  rw [wholeRoleKeyAt,Function.partialInv_left Encodable.encode_injective]
  rfl

noncomputable def wholeRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (wholeRoleKeyAt n) j)

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))

include hU in
theorem wholeRoleRead_preserving
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ν) (j : Fin 3) :
    MeasurePreserving (wholeRoleRead j) (ν : Measure (ℕ → ℝ))
      ((ν : Measure (ℕ → ℝ)).map (wholeRoleRead 0)) := by
  refine ⟨measurable_coordinateRelabel _,?_⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (ternaryMixedRole_sameMarginal ((fun i => Fin (N i))) U hU ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ν hν wholeRoleKeyAt j 0)

include hU in
set_option maxHeartbeats 1000000 in

 
theorem exists_commonRole_coefficient
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ν)
    (m r : ℕ)
    (v : Fin 3 → ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (z : Fin 3 → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hv : ∀ j a, (v j a : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      (globalComplementExpression N U F m (Nat.pair r a) j).eval (FullAtomSpace N) U ((ternaryMixedRoleDegree ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))))) ((ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))))))
    (hz : ∀ j, Tendsto (v j) atTop (𝓝 (z j))) :
    ∃ p : (ℕ → ℝ) →₂[((ν : Measure (ℕ → ℝ)).map (wholeRoleRead 0))] ℝ,
      ∀ j, z j = Lp.compMeasurePreserving (wholeRoleRead j)
        (wholeRoleRead_preserving N hN U hU F ν hν j) p := by
  let form (a : ℕ) := F m (Nat.pair r a)
  let key (a : ℕ) (k : (form a).J) : WholeRoleKey :=
    .inr ⟨m,(catalogueExpression U (FullRoleSpace N)
      (fun u => physicalPadForm N U m (F m u)) (Nat.pair r a)).idx k⟩
  let gram (a : ℕ) (f g : (form a).J) :=
    primitivePairCovariance _ U (((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) (key a f)) (((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) (key a g))
  let φ (a : ℕ) (y : ℕ → ℝ) := wickLinearEval (gram a)
    (fun k => y (Encodable.encode (key a k))) (form a).terms
  have hφ (a : ℕ) : Measurable (φ a) :=
    (continuous_wickLinearEval_comp _ _ (fun _ => continuous_apply _) _).measurable
  apply exists_role_L2_of_common_formulas _ _ 0 wholeRoleRead
    (wholeRoleRead_preserving N hN U hU F ν hν) φ hφ v z ?_ hz
  intro j a
  apply (hv j a).trans
  apply Eventually.of_forall
  intro x
  let idx (k : (form a).J) := ternaryMixedRoleLabel (key a k) j
  have hc : primitiveListCovariance (FullAtomSpace N) U (((ternaryMixedRoleDegree ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))))) ∘ idx) (fun k => ((ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))))) (idx k)) = gram a := by
    funext f g
    exact ternaryMixedRole_sameRoleCovariance ((fun i => Fin (N i))) U hU ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) (key a f) (key a g) j
  change wickLinearEval (primitiveListCovariance (FullAtomSpace N) U (((ternaryMixedRoleDegree ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))))) ∘ idx) (fun k => ((ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((globalPhysicalDegree (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))) ((globalPhysicalFamily N hN (fun _ : ℕ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))) (fun m => catalogueFamilies U (FullRoleSpace N) (fun a => physicalPadForm N U m (F m a))))))) (idx k)))
    (fun k => x (idx k)) (form a).terms = _
  rw [hc]
  unfold φ wholeRoleRead coordinateRelabel
  simp only [Function.comp_apply,wholeRoleKeyAt_encode,idx]

end Green17.PhaseHaar
end

-- Green17/PhysicalResidualCoordinateSupport.lean
section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

abbrev GlobalResidualLabel := PhysicalResidualLabel ℕ ComplementResidualIndex

def rawResidualOriginalLabel (m k : ℕ) : GlobalResidualLabel := .inr (.inl (.inl (m,k)))
def rawResidualProjectedLabel (m k : ℕ) : GlobalResidualLabel := .inr (.inr (.inl (m,k)))

def residualTailCoordinates (m : ℕ) (j : Fin 3) : Set ℕ :=
  Set.range (fun k : ComplementResidualIndex =>
    ternaryMixedRoleLabel (Sum.inr (Sum.inr k) : GlobalResidualLabel) j) ∪
  Set.range (fun p : {p : ℕ × Fin 2 // m ≤ p.1} =>
    ternaryMixedRoleLabel (Sum.inl p.val : GlobalResidualLabel) j)

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))

theorem physicalResidualFamily_transport_one (m k : ℕ) (hd : d m k = 1) :
    transportGradeFamilies (FullRoleSpace N) hd
      (physicalResidualFamily ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (A m k)) =
    physicalResidualFamily ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN)
      (transportGradeFamilies (FullRoleSpace N) hd (A m k)) := by
  generalize A m k = a
  revert hd a
  generalize d m k = e
  intro h a
  subst e
  rfl

set_option maxHeartbeats 1000000 in

 
theorem physicalResidual_originalCoordinate_supported
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ν)
    (m k : ℕ) (j : Fin 3)
    (hA : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i)) :
    sameRoleLpCoordinate ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ν hν j (rawResidualOriginalLabel m k) ∈
      Set.range (wickRestrictLp (residualTailCoordinates m j) (ν : Measure (ℕ → ℝ))) := by
  classical
  let E : ℕ → ℕ := ternaryMixedRoleDegree ((physicalResidualDegree (J := ℕ) (complementResidualDegree d)))
  let C : ∀ k, GradeFamilies (FullAtomSpace N) (E k) := ternaryMixedRoleCatalogue ((fun i => Fin (N i))) ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A)))
  let K : ℕ → ℕ → ℝ := primitiveListCovariance _ U E C
  let hK := primitiveCoordinateLaws _ U E C ν hν
  let old := rawResidualOriginalLabel m k
  let new := rawResidualProjectedLabel m k
  let X := sameRoleLpCoordinate ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ν hν j
  have hnew : ternaryMixedRoleLabel new j ∈ residualTailCoordinates m j := Or.inl ⟨.inl (m,k),rfl⟩
  by_cases hd : d m k = 1
  · let map : Bool ⊕ (ℕ × Fin 2) → GlobalResidualLabel
      | .inl true => old
      | .inl false => new
      | .inr p => .inl p
    have hdeg (p : Bool ⊕ (ℕ × Fin 2)) : ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) (map p) = 1 := by
      rcases p with (b | p)
      · cases b <;> exact hd
      · exact rfl
    let v (p : Bool ⊕ (ℕ × Fin 2)) :=
      gradeClass _ U 1 (transportGradeFamilies _ (hdeg p) (((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) (map p)))
    let x (p : Bool ⊕ (ℕ × Fin 2)) := X (map p)
    have hg (p q : Bool ⊕ (ℕ × Fin 2)) : ⟪v p,v q⟫_ℝ = ⟪x p,x q⟫_ℝ :=
      (sameRoleLpCoordinate_degreeOne_inner ((fun i => Fin (N i))) U hU ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ν hν j _ _ (hdeg p) (hdeg q)).symm
    let a := transportGradeFamilies (FullRoleSpace N) hd (A m k)
    have ha : ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (a.val i) := by
      have H {e : ℕ} (u : GradeFamilies (FullRoleSpace N) e) (h : e = 1) :
          (∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) (u.val i)) →
          ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i)
            ((transportGradeFamilies _ h u).val i) := by subst e; exact id
      exact H (A m k) hd hA
    let aCoeff (p : ℕ × Fin 2) := if m ≤ p.1 then
      ⟪globalPhysicalRawVector N hN U p,gradeClass _ U 1 a⟫_ℝ else 0
    have hv : v (.inl false) = physicalRawResidual ((fun i => Fin (N i))) U (globalPhysicalSite N hN) (gradeClass _ U 1 a) := by
      change gradeClass _ U 1 (transportGradeFamilies _ hd
        (physicalResidualFamily ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (A m k))) = _
      rw [physicalResidualFamily_transport_one N hN U hU d A m k hd,physicalResidualFamily_one]
    have hgs := globalPhysicalRawVector_complement_hasSum N hN U hU hGrow a ha
    have hvs : HasSum (fun p => aCoeff p • v (.inr p)) (v (.inl true)-v (.inl false)) := by
      rw [hv]
      convert hgs using 1
      · funext p
        by_cases h : m ≤ p.1 <;> simp only [aCoeff,h,ite_true,ite_false,zero_smul] <;> rfl
      · rfl
    have H := gramDifferenceSeries_hasSum_transfer v x hg aCoeff hvs
    exact gaussianCoordinate_residual_series_support ν K hK (residualTailCoordinates m j)
      (ternaryMixedRoleLabel new j) (ternaryMixedRoleLabel old j)
      (fun p => ternaryMixedRoleLabel (Sum.inl p : GlobalResidualLabel) j) aCoeff hnew
      (fun p hp => Or.inr ⟨⟨p,by by_contra hh; exact hp (if_neg hh)⟩,rfl⟩) H
  · have he : X old = X new := sameRoleLpCoordinate_eq_of_family_eq ((fun i => Fin (N i))) U hU ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ν hν j
      old new rfl (by
        change A m k = physicalResidualFamily ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (A m k)
        rw [physicalResidualFamily_ne_one ((fun i => Fin (N i))) U hU _ hd])
    change X old ∈ _
    rw [he]
    exact gaussianCoordinateL2_mem_range ν K hK _ _ hnew

end Green17.PhaseHaar
end

-- Green17/PhysicalResidualCoefficientSupport.lean
section
open MeasureTheory Filter
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))

set_option maxHeartbeats 1000000 in

 
theorem physicalResidual_coefficients_supported
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hR : MeasurePreserving (coordinateRelabel complementResidualRename)
      (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
    (m : ℕ) (j : Fin 3)
    (hA : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i))
    (Z : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hZ : Z ∈ Set.range (wickRestrictLp (complementRoleCoordinates m j) (ν : Measure (ℕ → ℝ)))) :
    (Lp.compMeasurePreservingₗᵢ ℝ (coordinateRelabel complementResidualRename) hR) Z ∈
      Set.range (wickRestrictLp (residualTailCoordinates m j) (ξ : Measure (ℕ → ℝ))) := by
  apply coordinateRead_restrictLp_range _ _ _ _ _ hR Z hZ
  rintro ⟨p, hp⟩
  obtain ⟨k,rfl⟩ := hp
  let n := rawResidualOriginalLabel m k
  let a := sameRoleLpCoordinate ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ hξ j n
  have ha := physicalResidual_originalCoordinate_supported N hN U hU d A hGrow ξ hξ m k j (hA k)
  obtain ⟨f,hf,hAF⟩ := wickRestrictLp_exists_measurable_factor _ _ a ha
  refine ⟨f,hf,?_⟩
  have ha' := sameRoleLpCoordinate_ae ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ hξ j n
  change (fun x : ℕ → ℝ => x (complementResidualRename
    (ternaryMixedRoleLabel (Sum.inr ⟨m,k⟩ : GlobalPhysicalLabel (fun _ => ℕ)) j))) =ᵐ[_] _
  rw [complementResidualRename_role]
  exact ha'.symm.trans hAF

end Green17.PhaseHaar
end

-- Green17/ResidualRoleProduct.lean
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

noncomputable def residualRawBlock (r : ℕ) (x : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  toLp 2 (fun p => physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex) x ((r,p.1),p.2))

theorem measurable_residualRawBlock (r : ℕ) : Measurable (residualRawBlock r) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

def rawBlockRolePair (j : Fin 3) (z : EuclideanSpace ℝ (Fin 2 × Fin 3)) : ℝ × ℝ :=
  (z (0,j),z (1,j))

theorem rawBlockRolePair_preserving (j : Fin 3) :
    MeasurePreserving (rawBlockRolePair j) gaussianRawObservationLaw gaussianPairMeasure := by
  have hM : Measurable (rawBlockRolePair j) := by unfold rawBlockRolePair; fun_prop
  refine ⟨hM,?_⟩
  unfold gaussianRawObservationLaw
  rw [Measure.map_map hM (matrixEuclideanMap rawGaussianObservationMatrix).continuous.measurable]
  exact ternaryGaussian_role_pair_marginal j

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))

set_option maxHeartbeats 800000 in
theorem residualRawBlock_allLaw
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ)
    (hGrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < d m k) :
    (ξ : Measure (ℕ → ℝ)).map (fun x r => residualRawBlock r x) =
      Measure.infinitePi (fun _ : ℕ => gaussianRawObservationLaw) := by
  let ν := ξ.map (coordinateRelabel complementResidualRename)
  have hν := complementResidual_oldMarginals N hN U hU d A ξ hξ
  have h := globalPhysical_allRawLaw N hN U (fun _ => ℕ) d A ν hν hGrow hD
  let r (x : ℕ → ℝ) (k : ℕ) := globalRawRead (fun _ => ℕ) k x
  have hr : Measurable r := Measurable.of_eval (fun k => measurable_globalRawRead _ k)
  change ((ξ : Measure (ℕ → ℝ)).map (coordinateRelabel complementResidualRename)).map r = _ at h
  rw [Measure.map_map hr (measurable_coordinateRelabel _)] at h
  convert h using 2
  funext x k
  unfold r globalRawRead residualRawBlock physicalResidualRawRead coordinateRelabel
  simp only [Function.comp_apply]
  congr 1
  funext p
  rw [complementResidualRename_role]
  rfl

noncomputable def residualRolePairRead (j : Fin 3) (x : ℕ → ℝ) (r : ℕ) : ℝ × ℝ :=
  rawBlockRolePair j (residualRawBlock r x)

theorem residualRolePairRead_allLaw
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ)
    (hGrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < d m k) (j : Fin 3) :
    (ξ : Measure (ℕ → ℝ)).map (residualRolePairRead j) =
      Measure.infinitePi (fun _ : ℕ => gaussianPairMeasure) := by
  let f (z : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 3)) (r : ℕ) := rawBlockRolePair j (z r)
  have hf : Measurable f := Measurable.of_eval fun r =>
    (rawBlockRolePair_preserving j).measurable.comp (measurable_pi_apply r)
  have hr : Measurable (fun x r => residualRawBlock r x) :=
    Measurable.of_eval fun r => measurable_residualRawBlock r
  change (ξ : Measure (ℕ → ℝ)).map (f ∘ fun x r => residualRawBlock r x) = _
  rw [← Measure.map_map hf hr,residualRawBlock_allLaw N hN U hU d A ξ hξ hGrow hD]
  letI : IsProbabilityMeasure gaussianRawObservationLaw := by
    unfold gaussianRawObservationLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (matrixEuclideanMap rawGaussianObservationMatrix).continuous.aemeasurable).mpr inferInstance
  rw [Measure.infinitePi_map_pi _ (fun _ => (rawBlockRolePair_preserving j).measurable)]
  simp only [(rawBlockRolePair_preserving j).map_eq]

def residualKeyAt (n : ℕ) : ComplementResidualIndex :=
  (Encodable.decode (α := ComplementResidualIndex) n).getD (.inr ())

def residualRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (Sum.inr (Sum.inr (residualKeyAt n)) : GlobalResidualLabel) j)

theorem residualRoleRead_commonLaw
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ) (j : Fin 3) :
    (ξ : Measure (ℕ → ℝ)).map (residualRoleRead j) =
      (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0) :=
  congrArg ProbabilityMeasure.toMeasure
    (ternaryMixedRole_sameMarginal ((fun i => Fin (N i))) U hU ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ hξ (fun n => .inr (.inr (residualKeyAt n))) j 0)

noncomputable def residualRoleProductRead (j : Fin 3) (x : ℕ → ℝ) :
    (ℕ → ℝ) × (ℕ → ℝ × ℝ) :=
  (residualRoleRead j x,residualRolePairRead j x)

theorem residualRoleProductRead_preserving
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals ((fun i => Fin (N i))) U ((physicalResidualDegree (J := ℕ) (complementResidualDegree d))) ((physicalResidualCatalogue ((fun i => Fin (N i))) U hU (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A))) ξ)
    (hI : IndepFun (physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex))
      (physicalResidualTailRead (J := ℕ) (K := ComplementResidualIndex)) (ξ : Measure (ℕ → ℝ)))
    (hGrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < d m k) (j : Fin 3) :
    MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ))
      (((ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianPairMeasure)) := by
  let p (x : ((ℕ × Fin 2) × Fin 3) → ℝ) (r : ℕ) := (x ((r,0),j),x ((r,1),j))
  let q (x : (ComplementResidualIndex × Fin 3) → ℝ) (n : ℕ) := x (residualKeyAt n,j)
  have hp : Measurable p := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hq : Measurable q := Measurable.of_eval fun _ => measurable_pi_apply _
  have hRaw : Measurable (physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex)) :=
    Measurable.of_eval (fun q => measurable_pi_apply _)
  have hP : Measurable (residualRolePairRead j) :=
    hp.comp hRaw
  have hQ : Measurable (residualRoleRead j) := measurable_coordinateRelabel _
  have H : IndepFun (residualRoleRead j) (residualRolePairRead j) (ξ : Measure (ℕ → ℝ)) :=
    (hI.comp hp hq).symm
  refine ⟨hQ.prodMk hP,?_⟩
  unfold residualRoleProductRead
  rw [H.map_prod_eq_prod_map_map hQ.aemeasurable hP.aemeasurable,
    residualRoleRead_commonLaw N hN U hU d A ξ hξ,
    residualRolePairRead_allLaw N hN U hU d A ξ hξ hGrow hD]

end Green17.PhaseHaar
end

-- Green17/CommonRoleFactorTransfer.lean
section
open Filter MeasureTheory
namespace Green17.SymmetricChaos

 
theorem role_factor_ae_of_sameLaw {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (p q : Ω → X) (hp : Measurable p) (hq : Measurable q)
    (hL : μ.map p = μ.map q) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : f ∘ p =ᵐ[μ] g ∘ p) : f ∘ q =ᵐ[μ] g ∘ q := by
  have hS := measurableSet_eq_fun hf hg
  have H := (ae_map_iff hp.aemeasurable hS).2 h
  rw [hL] at H
  exact ae_of_ae_map hq.aemeasurable H

end Green17.SymmetricChaos

namespace Green17.PhaseHaar
open Green17.SymmetricChaos

def enlargedRoleKeyAt (n : ℕ) : GlobalResidualLabel :=
  (Encodable.decode (α := GlobalResidualLabel) n).getD (.inl (0,0))

def enlargedRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (enlargedRoleKeyAt n) j)

theorem enlargedRoleKeyAt_encode (k : GlobalResidualLabel) :
    enlargedRoleKeyAt (Encodable.encode k) = k := by
  rw [enlargedRoleKeyAt,Encodable.encodek]
  rfl

theorem enlargedRoleRead_key (j : Fin 3) (x : ℕ → ℝ) (k : GlobalResidualLabel) :
    enlargedRoleRead j x (Encodable.encode k) = x (ternaryMixedRoleLabel k j) := by
  unfold enlargedRoleRead coordinateRelabel
  change x (ternaryMixedRoleLabel (enlargedRoleKeyAt (Encodable.encode k)) j) = _
  rw [enlargedRoleKeyAt_encode]

theorem wholeRoleRead_of_enlarged (j : Fin 3) :
    wholeRoleRead j ∘ coordinateRelabel complementResidualRename =
      coordinateRelabel (fun n => Encodable.encode (complementResidualEmbed (wholeRoleKeyAt n))) ∘
        enlargedRoleRead j := by
  funext x n
  change x (complementResidualRename (ternaryMixedRoleLabel (wholeRoleKeyAt n) j)) =
    enlargedRoleRead j x (Encodable.encode (complementResidualEmbed (wholeRoleKeyAt n)))
  rw [enlargedRoleRead_key,complementResidualRename_role]

theorem residualTailRead_of_enlarged (m : ℕ) (j : Fin 3) :
    ∃ f : (ℕ → ℝ) → (residualTailCoordinates m j → ℝ), Measurable f ∧
      wickRestrict (residualTailCoordinates m j) = f ∘ enlargedRoleRead j := by
  classical
  have h (p : residualTailCoordinates m j) :
      ∃ k : GlobalResidualLabel, p.val = ternaryMixedRoleLabel k j := by
    obtain hp | hp := p.property
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inr (.inr l), hl.symm⟩
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inl l.val, hl.symm⟩
  choose k hk using h
  let f (x : ℕ → ℝ) (p : residualTailCoordinates m j) := x (Encodable.encode (k p))
  refine ⟨f,Measurable.of_eval (fun p => measurable_pi_apply _),?_⟩
  funext x p
  change x p.val = enlargedRoleRead j x (Encodable.encode (k p))
  rw [enlargedRoleRead_key,hk]

end Green17.PhaseHaar
end

-- Green17/ResidualRoleTailFactors.lean
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

noncomputable def residualLaterPairRead (m : ℕ) (j : Fin 3) (x : ℕ → ℝ) :
    (ℕ → ℝ) × RawLater (ℝ × ℝ) m :=
  (residualRoleRead j x,rawTail m (residualRolePairRead j x))

theorem measurable_residualLaterPairRead (m : ℕ) (j : Fin 3) :
    Measurable (residualLaterPairRead m j) :=
  (measurable_coordinateRelabel _).prodMk ((measurable_rawTail m).comp
    (Measurable.of_eval fun r => (rawBlockRolePair_preserving j).measurable.comp (measurable_residualRawBlock r)))

def residualLaterKey (m : ℕ) := ComplementResidualIndex ⊕ ({r : ℕ // m ≤ r} × Fin 2)

def residualLaterLabel (m : ℕ) : residualLaterKey m → GlobalResidualLabel
  | .inl k => .inr (.inr k)
  | .inr p => .inl (p.1.val,p.2)

def residualLaterEval (m : ℕ)
    (z : (ℕ → ℝ) × RawLater (ℝ × ℝ) m) (k : residualLaterKey m) : ℝ :=
  match k with
  | .inl k => z.1 (Encodable.encode k)
  | .inr (r,k) => if k = 0 then (z.2 r).1 else (z.2 r).2

theorem measurable_residualLaterEval (m : ℕ) (k : residualLaterKey m) :
    Measurable (fun z => residualLaterEval m z k) := by
  rcases k with k | ⟨r,k⟩
  · exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h : k = 0
    · simp only [residualLaterEval,h,ite_true]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
    · simp only [residualLaterEval,h,ite_false]
      exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)

theorem residualLaterEval_onRole (m : ℕ) (j : Fin 3) (x : ℕ → ℝ) (k : residualLaterKey m) :
    residualLaterEval m (residualLaterPairRead m j x) k =
      x (ternaryMixedRoleLabel (residualLaterLabel m k) j) := by
  rcases k with k | ⟨r,k⟩
  · unfold residualLaterEval residualLaterPairRead residualRoleRead coordinateRelabel residualKeyAt
    change x (ternaryMixedRoleLabel (Sum.inr (Sum.inr ((Encodable.decode
      (Encodable.encode k)).getD (Sum.inr ()))) : GlobalResidualLabel) j) = _
    rw [Encodable.encodek]
    rfl
  · fin_cases k <;> rfl

theorem residualTailRead_factor (m : ℕ) (j : Fin 3) :
    ∃ f : ((ℕ → ℝ) × RawLater (ℝ × ℝ) m) → (residualTailCoordinates m j → ℝ),
      Measurable f ∧ wickRestrict (residualTailCoordinates m j) = f ∘ residualLaterPairRead m j := by
  classical
  have h (p : residualTailCoordinates m j) :
      ∃ k : residualLaterKey m, p.val = ternaryMixedRoleLabel (residualLaterLabel m k) j := by
    obtain hp | hp := p.property
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inl l, hl.symm⟩
    · obtain ⟨l,hl⟩ := hp
      exact ⟨.inr (⟨l.val.1,l.property⟩,l.val.2), hl.symm⟩
  choose k hk using h
  let f (z : (ℕ → ℝ) × RawLater (ℝ × ℝ) m) (p : residualTailCoordinates m j) :=
    residualLaterEval m z (k p)
  refine ⟨f,Measurable.of_eval (fun p => measurable_residualLaterEval m (k p)),?_⟩
  funext x p
  change x p.val = residualLaterEval m (residualLaterPairRead m j x) (k p)
  rw [residualLaterEval_onRole,hk]

def residualLaterFromWhole (m : ℕ) (x : ℕ → ℝ) :
    (ℕ → ℝ) × RawLater (ℝ × ℝ) m :=
  ((fun n => x (Encodable.encode (residualLaterLabel m (.inl (residualKeyAt n))))),
    fun t => (x (Encodable.encode (residualLaterLabel m (.inr (t,0)))),
      x (Encodable.encode (residualLaterLabel m (.inr (t,1))))))

theorem measurable_residualLaterFromWhole (m : ℕ) : Measurable (residualLaterFromWhole m) :=
  (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem residualLaterPairRead_of_enlarged (m : ℕ) (j : Fin 3) :
    residualLaterPairRead m j = residualLaterFromWhole m ∘ enlargedRoleRead j := by
  funext x
  apply Prod.ext
  · funext n
    change x (ternaryMixedRoleLabel (Sum.inr (Sum.inr (residualKeyAt n)) : GlobalResidualLabel) j) =
      enlargedRoleRead j x (Encodable.encode (residualLaterLabel m (.inl (residualKeyAt n))))
    rw [enlargedRoleRead_key]
    rfl
  · funext t
    apply Prod.ext
    · change x (ternaryMixedRoleLabel (Sum.inl (t.val,0) : GlobalResidualLabel) j) =
        enlargedRoleRead j x (Encodable.encode (residualLaterLabel m (.inr (t,0))))
      rw [enlargedRoleRead_key]
      rfl
    · change x (ternaryMixedRoleLabel (Sum.inl (t.val,1) : GlobalResidualLabel) j) =
        enlargedRoleRead j x (Encodable.encode (residualLaterLabel m (.inr (t,1))))
      rw [enlargedRoleRead_key]
      rfl

end Green17.PhaseHaar
end
