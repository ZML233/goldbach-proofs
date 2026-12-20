import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Normed.Operator.Bilinear
import Conjectures.BenGreen.BinaryStepCount.Pack017

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/HilbertUltralimitForm.lean
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra

variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

def boundedFamilies : Submodule ℝ ((i : I) → E i) := {
  carrier := {x | ∃ R : ℝ, ∀ i, ‖x i‖ ≤ R},
  zero_mem' := ⟨0,by simp⟩, add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,fun i => (norm_add_le _ _).trans (add_le_add (hr i) (hs i))⟩,
  smul_mem' := by
    rintro c x ⟨r,hr⟩
    refine ⟨‖c‖*r,fun i => ?_⟩
    change ‖c • x i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)
}
theorem exists_bounded_real_ultralimit (U : Ultrafilter I) (f : I → ℝ)
    (h : ∃ R : ℝ, ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ R) :
    ∃ x, Tendsto f (U : Filter I) (𝓝 x) := by
  obtain ⟨R,hR⟩ := h
  have hm : ∀ᶠ i in (U : Filter I), f i ∈ Icc (-R) R :=
    hR.mono (fun i hi => abs_le.mp (by simpa [Real.norm_eq_abs] using hi))
  obtain ⟨x,_,hx⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).ultrafilter_le_nhds'
    (U.map f) (Ultrafilter.mem_map.mpr hm)
  exact ⟨x,hx⟩

theorem inner_family_bounded (x y : boundedFamilies E) :
    ∃ R : ℝ, ∀ i, ‖(inner ℝ (x.val i) (y.val i))‖ ≤ R := by
  obtain ⟨r,hr⟩ := x.property
  obtain ⟨s,hs⟩ := y.property
  refine ⟨max r 0 * max s 0,fun i => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul (le_max_of_le_left (hr i)) (le_max_of_le_left (hs i))
    (norm_nonneg _) (le_max_right _ _)

noncomputable def ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) : ℝ :=
  Classical.choose (exists_bounded_real_ultralimit U (fun i => (inner ℝ (x.val i) (y.val i)))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩))

theorem tendsto_ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => (inner ℝ (x.val i) (y.val i))) (U : Filter I) (𝓝 (ultraInner E U x y)) := by
  unfold ultraInner
  exact (exists_bounded_real_ultralimit U (fun i => inner ℝ (x.val i) (y.val i))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩)).choose_spec

theorem ultraInner_comm (U : Ultrafilter I) (x y : boundedFamilies E) :
    ultraInner E U x y = ultraInner E U y x := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U x y)
  simpa only [real_inner_comm] using tendsto_ultraInner E U y x

theorem ultraInner_self_nonneg (U : Ultrafilter I) (x : boundedFamilies E) :
    0 ≤ ultraInner E U x x :=
  ge_of_tendsto' (tendsto_ultraInner E U x x) (fun _ => real_inner_self_nonneg)

theorem ultraInner_add_left (U : Ultrafilter I) (x y z : boundedFamilies E) :
    ultraInner E U (x+y) z = ultraInner E U x z + ultraInner E U y z := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (x+y) z)
  have h := (tendsto_ultraInner E U x z).add (tendsto_ultraInner E U y z)
  convert h using 1
  funext i
  change inner ℝ (x.val i + y.val i) (z.val i) = _
  exact inner_add_left _ _ _

theorem ultraInner_smul_left (U : Ultrafilter I) (c : ℝ) (x y : boundedFamilies E) :
    ultraInner E U (c • x) y = c * ultraInner E U x y := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (c • x) y)
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_ultraInner E U x y)
  convert h using 1
  funext i
  change inner ℝ (c • x.val i) (y.val i) = _
  exact real_inner_smul_left _ _ _

theorem ultraInner_zero_left (U : Ultrafilter I) (x : boundedFamilies E) :
    ultraInner E U 0 x = 0 := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U 0 x)
  simp

noncomputable abbrev innerCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (boundedFamilies E) := {
  inner := ultraInner E U,
  conj_inner_symm x y := ultraInner_comm E U y x,
  re_inner_nonneg x := ultraInner_self_nonneg E U x, add_left := ultraInner_add_left E U,
  smul_left x y c := ultraInner_smul_left E U c x y
}

end Green17.HilbertUltra
end

-- Green17/HilbertUltraproduct.lean
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra

variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

 
def PreUltra (_U : Ultrafilter I) : Type _ := ↥(boundedFamilies E)

instance (U : Ultrafilter I) : AddCommGroup (PreUltra E U) :=
  inferInstanceAs (AddCommGroup (boundedFamilies E))

instance (U : Ultrafilter I) : Module ℝ (PreUltra E U) :=
  inferInstanceAs (Module ℝ (boundedFamilies E))

noncomputable abbrev preCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (PreUltra E U) :=
  innerCore E U

noncomputable instance (U : Ultrafilter I) : SeminormedAddCommGroup (PreUltra E U) :=
  letI : PreInnerProductSpace.Core ℝ (PreUltra E U) := preCore E U
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance (U : Ultrafilter I) : InnerProductSpace ℝ (PreUltra E U) :=
  InnerProductSpace.ofCore (preCore E U)

noncomputable def fromFamily (U : Ultrafilter I) : boundedFamilies E →ₗ[ℝ] PreUltra E U :=
  LinearMap.id

@[simp] theorem inner_fromFamily (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪fromFamily E U x,fromFamily E U y⟫_ℝ = ultraInner E U x y := rfl

 
abbrev HilbertLimit (U : Ultrafilter I) :=
  UniformSpace.Completion (SeparationQuotient (PreUltra E U))

noncomputable def familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    HilbertLimit E U :=
  let z : SeparationQuotient (PreUltra E U) := SeparationQuotient.mk (fromFamily E U x)
  z

theorem inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪familyClass E U x,familyClass E U y⟫_ℝ = ultraInner E U x y := by
  rw [familyClass,familyClass,UniformSpace.Completion.inner_coe,
    SeparationQuotient.inner_mk_mk,inner_fromFamily]

theorem tendsto_inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪familyClass E U x,familyClass E U y⟫_ℝ) := by
  rw [inner_familyClass]
  exact tendsto_ultraInner E U x y

theorem tendsto_norm_familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    Tendsto (fun i => ‖x.val i‖) (U : Filter I) (𝓝 ‖familyClass E U x‖) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inner_familyClass E U x x))
  have he : Real.sqrt (inner ℝ (familyClass E U x) (familyClass E U x)) =
      ‖familyClass E U x‖ := (norm_eq_sqrt_real_inner (familyClass E U x)).symm
  simpa only [Function.comp_def,he,real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using h

theorem familyClass_eq_zero_iff (U : Ultrafilter I) (x : boundedFamilies E) :
    familyClass E U x = 0 ↔ Tendsto (fun i => ‖x.val i‖) (U : Filter I) (𝓝 0) := by
  constructor
  · intro h
    simpa [h] using tendsto_norm_familyClass E U x
  · intro h
    exact norm_eq_zero.mp (tendsto_nhds_unique (tendsto_norm_familyClass E U x) h)

end Green17.HilbertUltra
end

-- Green17/HilbertUltraOperators.lean
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra

variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (U : Ultrafilter I) (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)

noncomputable def mapFamily : boundedFamilies E →ₗ[ℝ] boundedFamilies F where
  toFun x := ⟨fun i => T i (x.val i),by
    obtain ⟨R,hR⟩ := x.property
    refine ⟨C * max R 0,fun i => ?_⟩
    apply ((T i).le_opNorm _).trans
    exact mul_le_mul (hC i) ((hR i).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC i))⟩
  map_add' x y := by ext i; exact map_add (T i) _ _
  map_smul' c x := by ext i; exact map_smul (T i) _ _

theorem norm_familyClass_map_le (x : boundedFamilies E) :
    ‖familyClass F U (mapFamily E F T C hC x)‖ ≤ C * ‖familyClass E U x‖ := by
  apply le_of_tendsto_of_tendsto (tendsto_norm_familyClass F U _)
    ((tendsto_const_nhds (x := C)).mul (tendsto_norm_familyClass E U x))
  refine Eventually.of_forall fun i => ?_
  change ‖T i (x.val i)‖ ≤ C * ‖x.val i‖
  exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))

@[simp] theorem norm_familyClass_eq_pre (x : boundedFamilies E) :
    ‖familyClass E U x‖ = ‖fromFamily E U x‖ := by
  change ‖((SeparationQuotient.mk (fromFamily E U x) :
      SeparationQuotient (PreUltra E U)) : HilbertLimit E U)‖ = _
  simp

noncomputable def preOperator : PreUltra E U →L[ℝ] PreUltra F U :=
  ((fromFamily F U).comp ((mapFamily E F T C hC).comp
    (show PreUltra E U →ₗ[ℝ] boundedFamilies E from LinearMap.id))).mkContinuous C <|
    fun x => by
      let y : boundedFamilies E := x
      change ‖fromFamily F U (mapFamily E F T C hC y)‖ ≤ C * ‖fromFamily E U y‖
      rw [← norm_familyClass_eq_pre F U,← norm_familyClass_eq_pre E U]
      exact norm_familyClass_map_le E F U T C hC y

noncomputable def separatedOperator :
    SeparationQuotient (PreUltra E U) →L[ℝ] SeparationQuotient (PreUltra F U) :=
  SeparationQuotient.liftCLM
    ((SeparationQuotient.mkCLM ℝ (PreUltra F U)).comp (preOperator E F U T C hC))
    (fun _ _ h => (h.map (by fun_prop)).eq)

noncomputable def limitOperator : HilbertLimit E U →L[ℝ] HilbertLimit F U :=
  (separatedOperator E F U T C hC).completion

theorem limitOperator_familyClass (x : boundedFamilies E) :
    limitOperator E F U T C hC (familyClass E U x) =
      familyClass F U (mapFamily E F T C hC x) := by
  unfold limitOperator familyClass
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem tendsto_inner_limitOperator (x : boundedFamilies E) (y : boundedFamilies F) :
    Tendsto (fun i => ⟪T i (x.val i), y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪limitOperator E F U T C hC (familyClass E U x), familyClass F U y⟫_ℝ) := by
  rw [limitOperator_familyClass]
  exact tendsto_inner_familyClass F U _ y

end Green17.HilbertUltra
end

-- Green17/HilbertOperatorVanishing.lean
section
open Filter
open scoped InnerProductSpace Topology
namespace Green17.HilbertUltra

variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

theorem tendsto_opNorm_zero_of_pairings (U : Ultrafilter I)
    (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)
    (h : ∀ (x : boundedFamilies E) (y : boundedFamilies F),
      Tendsto (fun i => ⟪T i (x.val i),y.val i⟫_ℝ) (U : Filter I) (𝓝 0)) :
    Tendsto (fun i => ‖T i‖) (U : Filter I) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  have hlarge := Ultrafilter.eventually_not.mpr hbad
  have hh : ∀ᶠ i in (U : Filter I), ε ≤ ‖T i‖ := hlarge.mono fun i hi =>
    not_lt.mp (by simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg (T i))] using hi)
  have hx : ∀ i : I, ε ≤ ‖T i‖ → ∃ x : E i, ‖x‖ = 1 ∧ ε/2 < ‖T i x‖ := by
    intro i hi
    by_contra! hno
    have hle := ContinuousLinearMap.opNorm_le_of_unit_norm (f := T i) (by positivity : 0 ≤ ε/2) hno
    linarith
  let z (i : I) : E i := if hi : ε ≤ ‖T i‖ then (hx i hi).choose else 0
  have hzn (i : I) : ‖z i‖ ≤ 1 := by
    dsimp only [z]
    split
    · exact le_of_eq (hx i ‹ε ≤ ‖T i‖›).choose_spec.1
    · simp
  let x : boundedFamilies E := ⟨z,⟨1,hzn⟩⟩
  let y := mapFamily E F T C hC x
  have hy := h x y
  have hhy : Tendsto (fun i => ‖T i (x.val i)‖) (U : Filter I) (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hy
    simpa only [Function.comp_def,show ∀ i, y.val i = T i (x.val i) from fun _ => rfl,
      real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using ht
  have hsmall : ∀ᶠ i in (U : Filter I), ‖T i (x.val i)‖ < ε/2 :=
    hhy.eventually_lt_const (by positivity)
  have hb : ∀ᶠ i in (U : Filter I), False := by
    filter_upwards [hh,hsmall] with i hi his
    have hg : ε/2 < ‖T i (x.val i)‖ := by
      change ε/2 < ‖T i (z i)‖
      rw [show z i = (hx i hi).choose by simp [z,hi]]
      exact (hx i hi).choose_spec.2
    exact (not_lt_of_ge his.le) hg
  obtain ⟨_,hf⟩ := hb.exists
  exact hf

end Green17.HilbertUltra
end

-- Green17/HilbertUltraAdjoints.lean
section
open Set Filter
open scoped InnerProductSpace Topology
namespace Green17.HilbertUltra

variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

theorem denseRange_familyClass (U : Ultrafilter I) : DenseRange (familyClass E U) := by
  apply Dense.mono _ UniformSpace.Completion.denseRange_coe
  rintro _ ⟨q,rfl⟩
  obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk q
  refine ⟨(show boundedFamilies E from x),?_⟩
  rfl

theorem limitOperator_adjoint_pair (U : Ultrafilter I)
    (T : ∀ i, E i →L[ℝ] F i) (S : ∀ i, F i →L[ℝ] E i)
    (C C' : ℝ) (hC : ∀ i, ‖T i‖ ≤ C) (hC' : ∀ i, ‖S i‖ ≤ C')
    (h : ∀ i x y, ⟪T i x,y⟫_ℝ = ⟪x,S i y⟫_ℝ)
    (x : HilbertLimit E U) (y : HilbertLimit F U) :
    ⟪limitOperator E F U T C hC x,y⟫_ℝ =
      ⟪x,limitOperator F E U S C' hC' y⟫_ℝ := by
  let A := limitOperator E F U T C hC
  let B := limitOperator F E U S C' hC'
  change ⟪A x,y⟫_ℝ = ⟪x,B y⟫_ℝ
  refine isClosed_property (e := Prod.map (familyClass E U) (familyClass F U))
    ((denseRange_familyClass E U).prodMap (denseRange_familyClass F U))
    (p := fun q => ⟪A q.1,q.2⟫_ℝ = ⟪q.1,B q.2⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (x,y)
  rintro ⟨a,b⟩
  change ⟪A (familyClass E U a),familyClass F U b⟫_ℝ =
    ⟪familyClass E U a,B (familyClass F U b)⟫_ℝ
  have h₁ := tendsto_inner_limitOperator E F U T C hC a b
  have h₂ := tendsto_inner_limitOperator F E U S C' hC' b a
  have hseq : (fun i => ⟪T i (a.val i),b.val i⟫_ℝ) =
      (fun i => ⟪S i (b.val i),a.val i⟫_ℝ) := by
    funext i
    rw [h,real_inner_comm]
  rw [hseq] at h₁
  exact (tendsto_nhds_unique h₁ h₂).trans ((real_inner_comm (familyClass E U a) (B (familyClass F U b))))

end Green17.HilbertUltra
end

-- Green17/HilbertUltraMetric.lean
section
open Filter
open scoped Topology
namespace Green17.HilbertUltra

variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

noncomputable def familyClassLinear (U : Ultrafilter I) :
    boundedFamilies E →ₗ[ℝ] HilbertLimit E U :=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    ((SeparationQuotient.mkCLM ℝ (PreUltra E U)).toLinearMap.comp (fromFamily E U))

@[simp] theorem familyClassLinear_apply (U : Ultrafilter I) (x : boundedFamilies E) :
    familyClassLinear E U x = familyClass E U x := rfl

theorem tendsto_dist_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter I)
      (𝓝 (dist (familyClass E U x) (familyClass E U y))) := by
  have h := tendsto_norm_familyClass E U (x-y)
  change Tendsto (fun i => ‖x.val i - y.val i‖) (U : Filter I)
    (𝓝 ‖familyClass E U (x-y)‖) at h
  rw [show familyClass E U (x-y) = familyClass E U x - familyClass E U y from
    (map_sub (familyClassLinear E U) x y)] at h
  simpa only [dist_eq_norm] using h

end Green17.HilbertUltra
end

-- Green17/HilbertUltraRepresentatives.lean
section
open Filter Set
open scoped Topology
namespace Green17.HilbertUltra

variable (E : ℕ → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

theorem familyClass_surjective (U : Ultrafilter ℕ) (hfree : (U : Filter ℕ) ≤ atTop) :
    Function.Surjective (familyClass E U) := by
  classical
  intro v
  let r (k : ℕ) : ℝ := 1/(k+1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrmono {j k : ℕ} (h : j ≤ k) : r k ≤ r j := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun k : ℕ =>
      Metric.mem_closure_iff.mp (denseRange_familyClass E U v) (r k) (hr k))
  
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun k => (hb k).1)
  have hnear (k : ℕ) : dist (familyClass E U (x k)) v < r k := by
    rw [hx]
    rw [dist_comm (b k) v]
    exact (hb k).2
  obtain ⟨R0,hR0⟩ := (x 0).property
  let R := max R0 (‖v‖+2)
  let good (i k : ℕ) : Prop := k = 0 ∨
    (‖(x k).val i‖ ≤ R ∧ ∀ j < k, dist ((x k).val i) ((x j).val i) ≤ 3 * r j)
  let cand (i : ℕ) := (Finset.range (i+1)).filter (good i)
  have hnon (i : ℕ) : (cand i).Nonempty := ⟨0,by simp [cand,good]⟩
  let K (i : ℕ) := (cand i).max' (hnon i)
  have hKg (i : ℕ) : good i (K i) :=
    (Finset.mem_filter.mp (Finset.max'_mem (cand i) (hnon i))).2
  have hgood (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), good i k := by
    have hnormlim : ‖familyClass E U (x k)‖ < R := by
      have h1 := norm_le_norm_sub_add (familyClass E U (x k)) v
      rw [← dist_eq_norm] at h1
      have hk := (hnear k).trans_le (hrmono (Nat.zero_le k))
      have hr0 : r 0 = 1 := by simp [r]
      rw [hr0] at hk
      exact (show ‖familyClass E U (x k)‖ < ‖v‖+2 by linarith).trans_le (le_max_right _ _)
    have hdistlim (j : ℕ) (hjk : j < k) :
        dist (familyClass E U (x k)) (familyClass E U (x j)) < 3*r j := by
      have h1 := dist_triangle_right (familyClass E U (x k)) (familyClass E U (x j)) v
      have hj := hnear j
      have hk := (hnear k).trans_le (hrmono hjk.le)
      linarith [hr j]
    have hd : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ Finset.range k,
        dist ((x k).val i) ((x j).val i) < 3*r j :=
      (eventually_all_finset _).mpr fun j hj =>
        (tendsto_dist_familyClass E U (x k) (x j)).eventually_lt_const
          (hdistlim j (Finset.mem_range.mp hj))
    filter_upwards [(tendsto_norm_familyClass E U (x k)).eventually_lt_const hnormlim,hd] with i hn hd
    exact Or.inr ⟨hn.le,fun j hj => (hd j (Finset.mem_range.mpr hj)).le⟩
  have hK (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), k ≤ K i := by
    filter_upwards [hgood k,hfree (eventually_ge_atTop k)] with i hi hk
    apply (cand i).le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hi⟩
  let y : boundedFamilies E := ⟨fun i => (x (K i)).val i,⟨R,fun i => by
    change ‖(x (K i)).val i‖ ≤ R
    rcases hKg i with h0|h1
    · rw [h0]
      exact (hR0 i).trans (le_max_left _ _)
    · exact h1.1⟩⟩
  refine ⟨y,?_⟩
  have hd (j : ℕ) : dist (familyClass E U y) (familyClass E U (x j)) ≤ 3*r j := by
    apply le_of_tendsto (tendsto_dist_familyClass E U y (x j))
    filter_upwards [hK (j+1)] with i hi
    rcases hKg i with h0|h1
    · omega
    · exact h1.2 j (by omega)
  have ht (j : ℕ) : dist (familyClass E U y) v ≤ 4*r j := by
    calc
      _ ≤ dist (familyClass E U y) (familyClass E U (x j)) +
          dist (familyClass E U (x j)) v := dist_triangle _ _ _
      _ ≤ 4*r j := by linarith [hd j,(hnear j).le]
  have hr0 : Tendsto (fun j => 4 * r j) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hr0 ht) dist_nonneg)

end Green17.HilbertUltra
end

-- Green17/PrimitiveHilbertSplit.lean
section
open Set
open scoped InnerProductSpace
namespace Green17.HilbertUltra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def decomposables (S : Set H) : Submodule ℝ H :=
  (Submodule.span ℝ S).topologicalClosure

theorem split_primitive_decomposable (S : Set H) (x : H) :
    ∃ d ∈ decomposables S, ∃ p ∈ (decomposables S)ᗮ, x = d+p := by
  let D := decomposables S
  have hD : IsClosed (D : Set H) := by
    change IsClosed ((Submodule.span ℝ S).topologicalClosure : Set H)
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  let : CompleteSpace D := hD.completeSpace_coe
  exact D.exists_add_mem_mem_orthogonal x

omit [CompleteSpace H] in
theorem primitive_inner_generator_zero (S : Set H) {x p : H}
    (hp : p ∈ (decomposables S)ᗮ) (hx : x ∈ S) : ⟪x,p⟫_ℝ = 0 := by
  exact ((decomposables S).mem_orthogonal p).mp hp x
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))

end Green17.HilbertUltra
end

-- Green17/ChaosMultiplicationBound.lean
section
open MeasureTheory Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.Flattening

theorem opNorm_le_hsNorm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) : ‖A‖ ≤ hsNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg A) (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ hsNorm A * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (hsNorm_nonneg _) (norm_nonneg _))
  rw [mul_pow, hsNorm_sq]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) u)

end Green17.Flattening

namespace Green17.SymmetricChaos
open HermiteProduct Green17.Flattening
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wordNorm_le_norm_chaosL2 {d : ℕ} {A : (Fin d → ι) → ℝ} (hA : Symmetric A) :
    wordNorm A ≤ ‖chaosL2 A‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [norm_chaosL2_sq, integral_chaos_mul_symmetric hA hA, wordNorm_sq]
  simp_rw [← pow_two]
  have h : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  exact le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h

noncomputable def multiplicationConstant (d e : ℕ) : ℝ :=
  ∑ r : Fin (min d e+1), ‖slotFactor (d-r.val) (e-r.val) r.val‖ *
    Real.sqrt ((((d-r.val)+(e-r.val)).factorial : ℕ) : ℝ)

theorem norm_productTermL2_le {d e : ℕ} (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ)
    (r : Fin (min d e+1)) :
    ‖productTermL2 A B r‖ ≤
      (‖slotFactor (d-r.val) (e-r.val) r.val‖ *
        Real.sqrt (((d-r.val)+(e-r.val)).factorial : ℝ)) * (wordNorm A * wordNorm B) := by
  let a := transportArray (leftSize r) A
  let b := transportArray (rightSize r) B
  change ‖wickBlockL2 a b‖ ≤ _
  rw [wickBlockL2, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_chaos_contract_le a b).trans ?_) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := mul_le_mul_of_nonneg_right (opNorm_le_hsNorm (flatten a)) (hsNorm_nonneg (flatten b))
  simpa only [hsNorm_flatten, a, b, wordNorm_transport] using h

theorem norm_chaos_mul_le {d e : ℕ}
    {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ} (hA : Symmetric A) (hB : Symmetric B) :
    ‖∑ r, productTermL2 A B r‖ ≤ multiplicationConstant d e * (‖chaosL2 A‖ * ‖chaosL2 B‖) := by
  apply (norm_sum_le _ _).trans
  unfold multiplicationConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  apply (norm_productTermL2_le A B r).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (wordNorm_le_norm_chaosL2 hA) (wordNorm_le_norm_chaosL2 hB)
      (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

theorem inner_chaosL2_ne {d e : ℕ} (h : d ≠ e) (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    ⟪chaosL2 A, chaosL2 B⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_chaos_mul_different_degrees h A B)
  filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos B).coeFn_toLp] with x hA hB
  rw [chaosL2, chaosL2, hA, hB]
  exact mul_comm _ _

noncomputable def gradedChaos {D : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ := ∑ i, chaosL2 (A i)

theorem norm_graded_term_le {D : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) (i : Fin D) :
    ‖chaosL2 (A i)‖ ≤ ‖gradedChaos A‖ := by
  have hnorm : ‖gradedChaos A‖ ^ 2 = ∑ j, ‖chaosL2 (A j)‖ ^ 2 := by
    unfold gradedChaos
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_sum, Finset.sum_eq_single j, real_inner_self_eq_norm_sq]
    · intro k _ hk
      exact inner_chaosL2_ne (fun h => hk (Fin.ext h.symm)) _ _
    · simp
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [hnorm]
  exact Finset.single_le_sum (f := fun j => ‖chaosL2 (A j)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

noncomputable def gradedProduct {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  ∑ i, ∑ j, ∑ r, productTermL2 (A i) (B j) r

theorem gradedProduct_ae {D E : ℕ} {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    (gradedProduct A B : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun x => (∑ i, chaos (A i) x) * ∑ j, chaos (B j) x := by
  unfold gradedProduct
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum (fun i _ =>
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum (fun j _ => productL2_ae (ha i) (hb j))))).trans ?_)
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm)

theorem norm_gradedProduct_le {D E : ℕ} {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    ‖gradedProduct A B‖ ≤ (∑ i : Fin D, ∑ j : Fin E, multiplicationConstant i.val j.val) *
      (‖gradedChaos A‖ * ‖gradedChaos B‖) := by
  unfold gradedProduct
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => (norm_chaos_mul_le (ha i) (hb j)).trans ?_)
  apply mul_le_mul_of_nonneg_left
  · exact mul_le_mul (norm_graded_term_le A i) (norm_graded_term_le B j)
      (norm_nonneg _) (norm_nonneg _)
  · unfold multiplicationConstant
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

end Green17.SymmetricChaos
end

-- Green17/ChaosL2Linear.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem chaosL2_coefficients_ae (A : (Fin d → ι) → ℝ) :
    (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp

theorem chaosL2_zero_array : chaosL2 (0 : (Fin d → ι) → ℝ) = 0 := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (0 : (Fin d → ι) → ℝ), Lp.coeFn_zero ℝ 2 (std ι)] with x hx h0
  rw [hx, h0]
  simp [chaos]

theorem chaosL2_add_arrays (A B : (Fin d → ι) → ℝ) :
    chaosL2 (A+B) = chaosL2 A + chaosL2 B := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (A+B), chaosL2_coefficients_ae A,
    chaosL2_coefficients_ae B, Lp.coeFn_add (chaosL2 A) (chaosL2 B)] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃, Pi.add_apply, h₁, h₂]
  simp only [chaos, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem chaosL2_smul_array (a : ℝ) (A : (Fin d → ι) → ℝ) :
    chaosL2 (a • A) = a • chaosL2 A := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (a • A), chaosL2_coefficients_ae A,
    Lp.coeFn_smul a (chaosL2 A)] with x h₀ h₁ h₂
  rw [h₀, h₂, Pi.smul_apply, h₁]
  simp only [chaos, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem chaosL2_sum_arrays {T : Type*} (s : Finset T) (A : T → (Fin d → ι) → ℝ) :
    chaosL2 (∑ t ∈ s, A t) = ∑ t ∈ s, chaosL2 (A t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (chaosL2_zero_array (ι := ι) (d := d))
  | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, chaosL2_add_arrays, ih]

theorem chaosL2_transport_array {e : ℕ} (h : d=e) (A : (Fin d → ι) → ℝ) :
    chaosL2 (transportArray h A) = chaosL2 A := by
  subst e
  rfl

end Green17.SymmetricChaos
end

-- Green17/GradedChaosClosure.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gradedCollectArray {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (k : Fin D) :
    (Fin k.val → ι) → ℝ :=
  ∑ j, if h : g j = k.val then transportArray h (symmetrize (A j)) else 0

theorem symmetric_gradedCollectArray {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (k : Fin D) :
    Symmetric (gradedCollectArray g A k) := by
  intro u σ
  unfold gradedCollectArray
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : g j = k.val
  · rw [dite_eq_left h]
    exact (symmetric_transport h (symmetric_symmetrize (A j))) u σ
  · simp [h]

theorem gradedCollectArray_eval {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (hg : ∀ j, g j < D) :
    gradedChaos (gradedCollectArray (D := D) g A) = ∑ j, chaosL2 (A j) := by
  classical
  unfold gradedChaos gradedCollectArray
  simp_rw [chaosL2_sum_arrays]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (⟨g j,hg j⟩ : Fin D)]
  · rw [dite_eq_left rfl, chaosL2_transport_array, chaosL2_symmetrize]
  · intro k _ hk
    have h : g j ≠ k.val := fun hh => hk (Fin.ext hh.symm)
    rw [dite_eq_right h, chaosL2_zero_array]
  · simp

abbrev WickProductLabel (D E : ℕ) :=
  Σ i : Fin D, Σ j : Fin E, Fin (min i.val j.val + 1)

def wickProductGrade {D E : ℕ} (x : WickProductLabel D E) : ℕ :=
  (x.1.val - x.2.2.val) + (x.2.1.val - x.2.2.val)

theorem wickProductGrade_lt {D E : ℕ} (x : WickProductLabel D E) :
    wickProductGrade x < D+E := by
  unfold wickProductGrade
  have h₁ := x.1.isLt
  have h₂ := x.2.1.isLt
  omega

noncomputable def wickProductArray {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) (x : WickProductLabel D E) :
    (Fin (wickProductGrade x) → ι) → ℝ :=
  slotFactor (x.1.val - x.2.2.val) (x.2.1.val - x.2.2.val) x.2.2.val •
    contract (transportArray (leftSize x.2.2) (A x.1))
      (transportArray (rightSize x.2.2) (B x.2.1))

 
noncomputable def gradedMultiplyArrays {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) :
    (k : Fin (D+E)) → (Fin k.val → ι) → ℝ :=
  gradedCollectArray wickProductGrade (wickProductArray A B)

theorem gradedMultiplyArrays_symmetric {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) (k : Fin (D+E)) :
    Symmetric (gradedMultiplyArrays A B k) :=
  symmetric_gradedCollectArray _ _ _

theorem gradedMultiplyArrays_eval {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) :
    gradedChaos (gradedMultiplyArrays A B) = gradedProduct A B := by
  classical
  unfold gradedMultiplyArrays gradedProduct
  rw [gradedCollectArray_eval _ _ wickProductGrade_lt, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  let C := contract (transportArray (leftSize r) (A i))
    (transportArray (rightSize r) (B j))
  let a := slotFactor (i.val-r.val) (j.val-r.val) r.val
  change chaosL2 (a • C) = a • chaosL2 C
  exact chaosL2_smul_array a C

end Green17.SymmetricChaos
end

-- Green17/PrimitiveFlattenLimit.lean
section
open Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos

theorem tendsto_flatten_zero_of_tensorPairings {I : Type*} (U : Ultrafilter I)
    {ι : I → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {p q : ℕ}
    (A : ∀ i, (Fin (p+q) → ι i) → ℝ) (hA : ∀ i, Symmetric (A i))
    (C : ℝ) (hC : ∀ i, wordNorm (A i) ≤ C)
    (h : ∀ (X : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin p → ι i)))
      (Y : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin q → ι i))),
      Tendsto (fun i => wordPairing (A i)
        (symmetrize (appendTensor (X.val i).ofLp (Y.val i).ofLp)))
        (U : Filter I) (𝓝 0)) :
    Tendsto (fun i => ‖flatten (A i)‖) (U : Filter I) (𝓝 0) := by
  let E := fun i => EuclideanSpace ℝ (Fin q → ι i)
  let F := fun i => EuclideanSpace ℝ (Fin p → ι i)
  let T (i : I) : E i →L[ℝ] F i := (Matrix.toEuclideanLin (𝕜 := ℝ) (flatten (A i))).toContinuousLinearMap
  change Tendsto (fun i => ‖T i‖) (U : Filter I) (𝓝 0)
  apply HilbertUltra.tendsto_opNorm_zero_of_pairings E F U T C
  · intro i
    change ‖flatten (A i)‖ ≤ C
    exact (Flattening.opNorm_le_hsNorm _).trans (hsNorm_flatten (A i) ▸ hC i)
  · intro X Y
    convert h Y X using 1
    funext i
    rw [wordPairing_symmetrize_right (hA i),wordPairing_appendTensor_eq_inner,real_inner_comm]
    rfl

end Green17.SymmetricChaos
end

-- Green17/GradedChaosStability.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem chaos_sub_arrays {d : ℕ} (A B : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (A-B) x = chaos A x - chaos B x := by
  simp [chaos, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem chaosL2_sub_arrays {d : ℕ} (A B : (Fin d → ι) → ℝ) :
    chaosL2 (A-B) = chaosL2 A - chaosL2 B := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (A-B), chaosL2_coefficients_ae A,
    chaosL2_coefficients_ae B, Lp.coeFn_sub (chaosL2 A) (chaosL2 B)] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃, Pi.sub_apply, h₁, h₂, chaos_sub_arrays]

theorem gradedChaos_sub_arrays {D : ℕ} (A B : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => A i - B i) = gradedChaos A - gradedChaos B := by
  simp [gradedChaos, chaosL2_sub_arrays, Finset.sum_sub_distrib]

theorem gradedProduct_sub_left {D E : ℕ}
    {A A' : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (hA : ∀ i, Symmetric (A i)) (hA' : ∀ i, Symmetric (A' i)) (hB : ∀ j, Symmetric (B j)) :
    gradedProduct A B - gradedProduct A' B = gradedProduct (fun i => A i - A' i) B := by
  have hsub (i : Fin D) : Symmetric (A i - A' i) := by
    intro u σ
    change A i (u ∘ σ) - A' i (u ∘ σ) = A i u - A' i u
    rw [hA i u σ, hA' i u σ]
  apply Lp.ext
  filter_upwards [gradedProduct_ae hA hB, gradedProduct_ae hA' hB,
    gradedProduct_ae hsub hB, Lp.coeFn_sub (gradedProduct A B) (gradedProduct A' B)]
    with x ha ha' hs ht
  rw [ht, Pi.sub_apply, ha, ha', hs]
  simp [chaos_sub_arrays, Finset.sum_sub_distrib, sub_mul]

 
theorem tendsto_gradedProduct_sub_left {S : Type*} {l : Filter S} {α : S → Type*}
    [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)] {D E : ℕ}
    (A A' : (s : S) → (i : Fin D) → (Fin i.val → α s) → ℝ)
    (B : (s : S) → (j : Fin E) → (Fin j.val → α s) → ℝ)
    (hA : ∀ s i, Symmetric (A s i)) (hA' : ∀ s i, Symmetric (A' s i))
    (hB : ∀ s i, Symmetric (B s i))
    (ha : Tendsto (fun s => ‖gradedChaos (A s)-gradedChaos (A' s)‖) l (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᶠ s in l, ‖gradedChaos (B s)‖ ≤ C) :
    Tendsto (fun s => ‖gradedProduct (A s) (B s)-gradedProduct (A' s) (B s)‖) l (𝓝 0) := by
  let K : ℝ := ∑ i : Fin D, ∑ j : Fin E, multiplicationConstant i.val j.val
  have hK : 0 ≤ K := by
    unfold K multiplicationConstant
    positivity
  have ht := (ha.mul_const C).const_mul K
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul,mul_zero] using ht)
  filter_upwards [hb] with s hs
  rw [gradedProduct_sub_left (hA s) (hA' s) (hB s)]
  have hsub (i : Fin D) : Symmetric (A s i - A' s i) := by
    intro u σ
    change A s i (u ∘ σ) - A' s i (u ∘ σ) = A s i u - A' s i u
    rw [hA s i u σ, hA' s i u σ]
  refine (norm_gradedProduct_le hsub (hB s)).trans ?_
  rw [gradedChaos_sub_arrays]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) hK

end Green17.SymmetricChaos
end

-- Green17/SymmetricGradeUltra.lean
section
open WithLp Filter
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] {p q : ℕ}

def symmetricGrade (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d → ι)) := {
  carrier := {a | Symmetric a.ofLp},
  zero_mem' := by intro _ _; rfl, add_mem' := by
    intro a b ha hb u σ
    change a.ofLp (u ∘ σ) + b.ofLp (u ∘ σ) = a.ofLp u + b.ofLp u
    rw [ha u σ,hb u σ],
  smul_mem' := by
    intro c a ha u σ
    change c * a.ofLp (u ∘ σ) = c * a.ofLp u
    rw [ha u σ]
}
noncomputable def concatGrade [DecidableEq ι]
    (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    symmetricGrade (ι := ι) (p+q) :=
  ⟨toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp)),symmetric_symmetrize _⟩

theorem wordNorm_appendTensor (a : (Fin p → ι) → ℝ) (b : (Fin q → ι) → ℝ) :
    wordNorm (appendTensor a b) = wordNorm a * wordNorm b := by
  unfold wordNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul_sum]
  congr 1
  calc
    _ = ∑ uv : (Fin p → ι) × (Fin q → ι), (a uv.1)^2 * (b uv.2)^2 := by
      let e := appendWordEquiv (ι := ι) (d := p) (e := q)
      symm
      apply Fintype.sum_equiv e
      intro u
      simp [appendTensor,e,mul_pow]
    _ = _ := Fintype.sum_prod_type _

theorem norm_concatGrade_le [DecidableEq ι] (a : symmetricGrade (ι := ι) p)
    (b : symmetricGrade (ι := ι) q) :
    ‖concatGrade a b‖ ≤ ‖a‖*‖b‖ := by
  change ‖toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp))‖ ≤ ‖a.val‖*‖b.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_symmetrize_le _).trans ?_
  rw [wordNorm_appendTensor,wordNorm_eq_toLp_norm,wordNorm_eq_toLp_norm]

section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

abbrev GradeLimit (U : Ultrafilter I) (d : ℕ) :=
  HilbertUltra.HilbertLimit (fun i => symmetricGrade (ι := ιs i) d) U

noncomputable def concatFamilies
    (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
    (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)) :=
  ⟨fun i => concatGrade (a.val i) (b.val i),by
    obtain ⟨M,hM⟩ := a.property
    obtain ⟨N,hN⟩ := b.property
    refine ⟨max M 0*max N 0,fun i => (norm_concatGrade_le _ _).trans ?_⟩
    exact mul_le_mul ((hM i).trans (le_max_left _ _)) ((hN i).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)⟩

 
def lowerGradeGenerators (U : Ultrafilter I) (d : ℕ) : Set (GradeLimit ιs U d) :=
  {v | ∃ (p q : ℕ) (hd : p+q = d), 0 < p ∧ 0 < q ∧
    ∃ (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
      (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)),
      v = hd ▸ HilbertUltra.familyClass _ U (concatFamilies ιs a b)}

theorem grade_split (U : Ultrafilter I) (d : ℕ) (v : GradeLimit ιs U d) :
    ∃ x ∈ HilbertUltra.decomposables (lowerGradeGenerators ιs U d),
      ∃ y ∈ (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ,
      v = x+y := HilbertUltra.split_primitive_decomposable _ _

end Varying

end Green17.SymmetricChaos
end

-- Green17/UniformGradedChaos.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gradedChaos_coefficients_ae {D : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (gradedChaos A : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x => ∑ i, chaos (A i) x := by
  unfold gradedChaos
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  exact (eventuallyEq_sum (fun _ _ => chaosL2_coefficients_ae _)).trans
    (Filter.Eventually.of_forall fun _ => Finset.sum_apply _ _ _)

noncomputable def gradePad {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) : (j : Fin E) → (Fin j.val → ι) → ℝ :=
  gradedCollectArray (fun i : Fin D => i.val) A

theorem gradePad_eval {D E : ℕ} (h : D≤E) (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (gradePad (E := E) A) = gradedChaos A :=
  gradedCollectArray_eval (D := E) (fun i : Fin D => i.val) A (fun i => i.isLt.trans_le h)

theorem gradePad_symm {D E : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) (j : Fin E) :
    Symmetric (gradePad A j) := symmetric_gradedCollectArray (fun i : Fin D => i.val) A j

theorem gradedChaos_addup {D : ℕ} (A B : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => A i+B i) = gradedChaos A+gradedChaos B := by
  simp only [gradedChaos, chaosL2_add_arrays, Finset.sum_add_distrib]

theorem gradedChaos_scale {D : ℕ} (a : ℝ) (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    gradedChaos (fun i => a • A i) = a • gradedChaos A := by
  simp only [gradedChaos, chaosL2_smul_array, Finset.smul_sum]

section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

 
def UniformlyGraded
    (F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ) : Prop :=
  ∃ D : ℕ, ∃ A : (i : I) → (k : Fin D) → (Fin k.val → ιs i) → ℝ,
    (∀ i k, Symmetric (A i k)) ∧ ∀ i, gradedChaos (A i) = F i

theorem UniformlyGraded.single {d : ℕ} (A : ∀ i : I, (Fin d → ιs i) → ℝ) :
    UniformlyGraded ιs (fun i => chaosL2 (A i)) := by
  refine ⟨d+1, fun i => gradedCollectArray (fun _ : Unit => d) (fun _ => A i),
    (fun i k => symmetric_gradedCollectArray _ _ _), fun i => ?_⟩
  rw [gradedCollectArray_eval _ _ (fun _ => Nat.lt_succ_self _)]
  simp

theorem UniformlyGraded.zero : UniformlyGraded ιs (fun i => (0 : (ιs i → ℝ) →₂[std (ιs i)] ℝ)) := by
  refine ⟨0,fun _ j => Fin.elim0 j, (fun _ j => Fin.elim0 j), fun i => ?_⟩
  simp [gradedChaos]

theorem UniformlyGraded.add {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    UniformlyGraded ιs (fun i => F i+G i) := by
  obtain ⟨D,A,_,hA⟩ := hF
  obtain ⟨E,B,_,hB⟩ := hG
  let A' := fun i => gradePad (E := max D E) (A i)
  let B' := fun i => gradePad (E := max D E) (B i)
  refine ⟨max D E, fun i k => A' i k + B' i k, (fun i k => ?_), fun i => ?_⟩
  · intro x σ
    exact congrArg₂ (· + ·) (gradePad_symm (A i) k x σ) (gradePad_symm (B i) k x σ)
  · rw [gradedChaos_addup]
    change gradedChaos (gradePad (E := max D E) (A i)) +
      gradedChaos (gradePad (E := max D E) (B i)) = F i+G i
    rw [gradePad_eval (le_max_left _ _) (A i), gradePad_eval (le_max_right _ _) (B i), hA,hB]

theorem UniformlyGraded.smul {F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (a : I → ℝ) (hF : UniformlyGraded ιs F) :
    UniformlyGraded ιs (fun i => a i • F i) := by
  obtain ⟨D,A,hS,hA⟩ := hF
  refine ⟨D, fun i k => a i • A i k, (fun i k => ?_), fun i => ?_⟩
  · intro x σ
    change a i * A i k (x ∘ σ) = a i * A i k x
    rw [hS i k x σ]
  · rw [gradedChaos_scale,hA]

theorem UniformlyGraded.sub {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    UniformlyGraded ιs (fun i => F i-G i) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (UniformlyGraded.add ιs hF (UniformlyGraded.smul ιs (fun _ => -1) hG))

theorem UniformlyGraded.finsetSum {S : Type*} (s : Finset S)
    (F : S → (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (hF : ∀ k ∈ s, UniformlyGraded ιs (F k)) :
    UniformlyGraded ιs (fun i => ∑ k ∈ s, F k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using UniformlyGraded.zero ιs
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply UniformlyGraded.add ιs (hF a (Finset.mem_insert_self _ _))
    exact ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))

end Varying

end Green17.SymmetricChaos
end

-- Green17/ConcatGradeBilinear.lean
section
open WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}

set_option maxHeartbeats 800000 in
theorem concatGrade_add_left (a a' : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    concatGrade (a+a') b = concatGrade a b + concatGrade a' b := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor (fun v => a.val.ofLp v+a'.val.ofLp v) b.val.ofLp) u =
    symmetrize (appendTensor a.val.ofLp b.val.ofLp) u +
    symmetrize (appendTensor a'.val.ofLp b.val.ofLp) u
  simp only [symmetrize,appendTensor,add_mul,Finset.sum_add_distrib,mul_add]

set_option maxHeartbeats 800000 in
theorem concatGrade_add_right (a : symmetricGrade (ι := ι) p) (b b' : symmetricGrade (ι := ι) q) :
    concatGrade a (b+b') = concatGrade a b + concatGrade a b' := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor a.val.ofLp (fun v => b.val.ofLp v+b'.val.ofLp v)) u =
    symmetrize (appendTensor a.val.ofLp b.val.ofLp) u +
    symmetrize (appendTensor a.val.ofLp b'.val.ofLp) u
  simp only [symmetrize,appendTensor,mul_add,Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
theorem concatGrade_smul_left (c : ℝ) (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    concatGrade (c • a) b = c • concatGrade a b := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor (fun v => c*a.val.ofLp v) b.val.ofLp) u =
    c * symmetrize (appendTensor a.val.ofLp b.val.ofLp) u
  simp only [symmetrize,appendTensor,mul_assoc,← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
theorem concatGrade_smul_right (c : ℝ) (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    concatGrade a (c • b) = c • concatGrade a b := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change symmetrize (appendTensor a.val.ofLp (fun v => c*b.val.ofLp v)) u =
    c * symmetrize (appendTensor a.val.ofLp b.val.ofLp) u
  simp only [symmetrize,appendTensor,mul_left_comm _ c,← Finset.mul_sum]

set_option maxHeartbeats 800000 in
noncomputable def concatGradeLinear :
    symmetricGrade (ι := ι) p →ₗ[ℝ] symmetricGrade (ι := ι) q →ₗ[ℝ] symmetricGrade (ι := ι) (p+q) where
  toFun a :=
    { toFun := concatGrade a
      map_add' := concatGrade_add_right a
      map_smul' := fun c b => concatGrade_smul_right c a b }
  map_add' a a' := LinearMap.ext fun b => concatGrade_add_left a a' b
  map_smul' c a := LinearMap.ext fun b => concatGrade_smul_left c a b

 
set_option maxHeartbeats 800000 in
noncomputable def concatGradeCLM :
    symmetricGrade (ι := ι) p →L[ℝ] symmetricGrade (ι := ι) q →L[ℝ] symmetricGrade (ι := ι) (p+q) :=
  concatGradeLinear.mkContinuous₂ 1 (fun a b => by
    change ‖concatGrade a b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul]
    exact norm_concatGrade_le a b)

end Green17.SymmetricChaos
end

-- Green17/ConcatGradeLimit.lean
section
open Filter
open scoped Topology
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}

theorem concatGrade_dist_le (a a' : symmetricGrade (ι := ι) p)
    (b b' : symmetricGrade (ι := ι) q) :
    dist (concatGrade a b) (concatGrade a' b') ≤ dist a a' * ‖b‖ + ‖a'‖ * dist b b' := by
  have hl : concatGrade a b - concatGrade a' b = concatGrade (a-a') b := by
    change (concatGradeLinear (p := p) (q := q) a) b - (concatGradeLinear a') b =
      (concatGradeLinear (a-a')) b
    rw [map_sub]
    rfl
  have hr : concatGrade a' b - concatGrade a' b' = concatGrade a' (b-b') := by
    change concatGrade a' b - concatGrade a' b' = (concatGradeLinear a') (b-b')
    exact (map_sub (concatGradeLinear a') b b').symm
  calc
    _ ≤ dist (concatGrade a b) (concatGrade a' b) +
      dist (concatGrade a' b) (concatGrade a' b') := dist_triangle _ _ _
    _ ≤ _ := by
      simp only [dist_eq_norm,hl,hr]
      exact add_le_add (norm_concatGrade_le _ _) (norm_concatGrade_le _ _)

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable abbrev GradeFamilies (d : ℕ) := HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)

noncomputable abbrev gradeClass (U : Ultrafilter I) (d : ℕ) (a : GradeFamilies ιs d) :
    GradeLimit ιs U d := HilbertUltra.familyClass _ U a

theorem concatClass_dist_le (U : Ultrafilter I)
    (a a' : GradeFamilies ιs p) (b b' : GradeFamilies ιs q) :
    dist (gradeClass ιs U (p+q) (concatFamilies ιs a b))
        (gradeClass ιs U (p+q) (concatFamilies ιs a' b')) ≤
      dist (gradeClass ιs U p a) (gradeClass ιs U p a') * ‖gradeClass ιs U q b‖ +
        ‖gradeClass ιs U p a'‖ * dist (gradeClass ιs U q b) (gradeClass ιs U q b') := by
  exact le_of_tendsto_of_tendsto
    (HilbertUltra.tendsto_dist_familyClass _ U (concatFamilies ιs a b) (concatFamilies ιs a' b'))
    (((HilbertUltra.tendsto_dist_familyClass _ U a a').mul (HilbertUltra.tendsto_norm_familyClass _ U b)).add
     ((HilbertUltra.tendsto_norm_familyClass _ U a').mul (HilbertUltra.tendsto_dist_familyClass _ U b b')))
    (.of_forall fun i => concatGrade_dist_le (a.val i) (a'.val i) (b.val i) (b'.val i))

theorem concatClass_eq_of_eq (U : Ultrafilter I)
    (a a' : GradeFamilies ιs p) (b b' : GradeFamilies ιs q)
    (ha : gradeClass ιs U p a = gradeClass ιs U p a')
    (hb : gradeClass ιs U q b = gradeClass ιs U q b') :
    gradeClass ιs U (p+q) (concatFamilies ιs a b) =
      gradeClass ιs U (p+q) (concatFamilies ιs a' b') := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  simpa only [ha,hb,dist_self,zero_mul,mul_zero,add_zero] using concatClass_dist_le ιs U a a' b b'

 
noncomputable def concatLimit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (a : GradeLimit ιn U p) (b : GradeLimit ιn U q) : GradeLimit ιn U (p+q) :=
  let A := Classical.choose (HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) p) U hU a)
  let B := Classical.choose (HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) q) U hU b)
  gradeClass ιn U (p+q) (concatFamilies ιn A B)

theorem concatLimit_class (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (a : GradeFamilies ιn p) (b : GradeFamilies ιn q) :
    concatLimit U hU ιn (gradeClass ιn U p a) (gradeClass ιn U q b) =
      gradeClass ιn U (p+q) (concatFamilies ιn a b) := by
  unfold concatLimit
  apply concatClass_eq_of_eq
  · exact Classical.choose_spec (HilbertUltra.familyClass_surjective _ U hU _)
  · exact Classical.choose_spec (HilbertUltra.familyClass_surjective _ U hU _)

theorem concatLimit_dist_le (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (a a' : GradeLimit ιn U p) (b b' : GradeLimit ιn U q) :
    dist (concatLimit U hU ιn a b) (concatLimit U hU ιn a' b') ≤
      dist a a' * ‖b‖ + ‖a'‖ * dist b b' := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) p) U hU a
  obtain ⟨A',rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) p) U hU a'
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) q) U hU b
  obtain ⟨B',rfl⟩ := HilbertUltra.familyClass_surjective (fun i => symmetricGrade (ι := ιn i) q) U hU b'
  simpa only [concatLimit_class U hU] using concatClass_dist_le ιn U A A' B B'

theorem continuous_concatLimit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)] :
    Continuous (fun ab : GradeLimit ιn U p × GradeLimit ιn U q => concatLimit U hU ιn ab.1 ab.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hf0 : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => y.1) (𝓝 x) (𝓝 x.1) :=
    continuous_fst.continuousAt
  have hg0 : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => y.2) (𝓝 x) (𝓝 x.2) :=
    continuous_snd.continuousAt
  have hf : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => dist y.1 x.1) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self] using hf0.dist (tendsto_const_nhds (x := x.1))
  have hg : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q => dist y.2 x.2) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self] using hg0.dist (tendsto_const_nhds (x := x.2))
  have hz : Tendsto (fun y : GradeLimit ιn U p × GradeLimit ιn U q =>
      dist y.1 x.1 * ‖y.2‖ + ‖x.1‖ * dist y.2 x.2) (𝓝 x) (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_add] using (hf.mul hg0.norm).add (hg.const_mul ‖x.1‖)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun y => ?_) hz
  exact concatLimit_dist_le U hU ιn y.1 x.1 y.2 x.2

end Green17.SymmetricChaos
end
