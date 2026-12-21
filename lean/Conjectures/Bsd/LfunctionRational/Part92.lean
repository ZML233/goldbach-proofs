import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part91
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Trace.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Iwasawa -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜] [Components 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜]
    [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

instance : SecondCountableTopology (hall 𝕜) :=
  inferInstanceAs (SecondCountableTopology ↥(hall 𝕜 : Set (GL2 𝕜)))

instance : SecondCountableTopology (rots 𝕜) :=
  inferInstanceAs (SecondCountableTopology ↥(rots 𝕜 : Set (GL2 𝕜)))

private def hallVol : Measure (hall 𝕜) := volume.map hallHomeo

private def showStage (p : hall 𝕜 × rots 𝕜) : GL2 𝕜 := stage p

private def stageVol : Measure (hall 𝕜 × rots 𝕜) :=
  Measure.haar.comap showStage


omit [Components 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))] in
private lemma hall_push : MeasurePreserving hallHomeo volume (hallVol (𝕜 := 𝕜)) :=
  ⟨hallHomeo.measurable, rfl⟩

private local instance hall_haar : Measure.IsHaarMeasure (hallVol (𝕜 := 𝕜)) where
  lt_top_of_isCompact K h := by
    rw [hallVol, Measure.map_apply hallHomeo.measurable h.measurableSet]
    exact (hallHomeo.isClosedEmbedding.isCompact_preimage h).measure_lt_top
  open_pos U h hn := by
    rw [hallVol, Measure.map_apply hallHomeo.measurable h.measurableSet]
    exact ((h.preimage hallHomeo.continuous).measure_pos _ (hn.preimage hallHomeo.surjective)).ne'
  map_mul_left_eq_self := by
    intro g
    obtain ⟨⟨⟨z,t⟩,u⟩,rfl⟩ := hallHomeo.surjective g
    refine (hall_push.of_semiconj
      ((measurePreserving_add_left (volume.prod volume) (z,t)).skew_product
        (g := fun (x : ℝ × ℝ) v ↦ (ray 𝕜 (-x.2) : 𝕜) * u + v)
        ?_ (.of_forall fun x ↦ (measurePreserving_add_left volume _).map_eq))
      ?_ (by fun_prop)).map_eq
    · exact (((Units.continuous_val.comp (ray_continuous.comp continuous_fst.snd.neg)).mul continuous_const).add continuous_snd).measurable
    · rintro ⟨⟨s,r⟩,v⟩
      exact Subtype.ext (tri_mul ..).symm

omit [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))] in
private lemma showStage_open : IsOpenEmbedding (showStage (𝕜 := 𝕜)) :=
  Components.clopen_pos.2.isOpenEmbedding_subtypeVal.comp stage.isOpenEmbedding



def kVol : Measure (rots 𝕜) := Measure.haarMeasure ⊤

instance : Measure.IsHaarMeasure (kVol (𝕜 := 𝕜)) := by unfold kVol; infer_instance

instance : IsProbabilityMeasure (kVol (𝕜 := 𝕜)) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

variable [Measure.IsMulRightInvariant (Measure.haar (G := GL2 𝕜))]

private local instance stage_haar : Measure.IsHaarMeasure (stageVol (𝕜 := 𝕜)) where
  lt_top_of_isCompact K h := by
    rw [stageVol, showStage_open.measurableEmbedding.comap_apply]
    exact (h.image showStage_open.continuous).measure_lt_top
  open_pos U h hn := by
    rw [stageVol, showStage_open.measurableEmbedding.comap_apply]
    exact ((showStage_open.isOpenMap U h).measure_pos _ (hn.image _)).ne'
  map_mul_left_eq_self p := by
    let T := (fun x : GL2 𝕜 ↦ (p.1 : GL2 𝕜) * x * (p.2 : GL2 𝕜)⁻¹)
    have mT : MeasurePreserving T Measure.haar Measure.haar :=
      (measurePreserving_mul_right _ _).comp (measurePreserving_mul_left _ _)
    have inj : Function.Injective T := by intro x y; simp [T]
    have mul (q) : showStage (p*q) = T (showStage q) := by
      change ((p.1 : GL2 𝕜) * _) * ((p.2 : GL2 𝕜) * _)⁻¹ =
        _ * ((_ : GL2 𝕜) * _) * _
      simp only [mul_inv_rev, mul_assoc]
    ext s hs
    have key : showStage '' ((p * ·) ⁻¹' s) = T ⁻¹' (showStage '' s) := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨_,hq,mul q⟩
      · rintro ⟨q,hq,e⟩
        obtain ⟨r,rfl⟩ : ∃ r, p*r=q := ⟨p⁻¹*q, mul_inv_cancel_left ..⟩
        exact ⟨r,hq,inj ((mul r).symm.trans e)⟩
    rw [Measure.map_apply (by fun_prop) hs, stageVol,
      showStage_open.measurableEmbedding.comap_apply, key,
      mT.measure_preimage (showStage_open.measurableEmbedding.measurableSet_image' hs).nullMeasurableSet,
      showStage_open.measurableEmbedding.comap_apply]


def HasIwaFactor (c : ℝ) : Prop :=
  0 < c ∧ ∀ f : GL2 𝕜 → ℂ, Continuous f → HasCompactSupport f →
    (∀ g ∉ pos 𝕜, f g = 0) →
    (∫ g, f g ∂Measure.haar) =
      (c : ℂ) * ∫ k : rots 𝕜, ∫ z, ∫ t, ∫ u,
        f (tri z t u * (k : GL2 𝕜)⁻¹) ∂volume ∂volume ∂volume ∂kVol

theorem exists_iwaFactor : ∃ c, HasIwaFactor (𝕜 := 𝕜) c := by
  let μ : Measure (hall 𝕜 × rots 𝕜) := hallVol.prod kVol
  refine ⟨Measure.haarScalarFactor stageVol μ,
    Measure.haarScalarFactor_pos_of_isHaarMeasure stageVol μ, fun f fc fk fz ↦ ?_⟩
  have cl : IsClosedEmbedding (showStage (𝕜 := 𝕜)) :=
    Components.clopen_pos.1.isClosedEmbedding_subtypeVal.comp stage.isClosedEmbedding
  have hi : Integrable (fun p ↦ f (showStage p)) μ :=
    (fc.comp cl.continuous).integrable_of_hasCompactSupport (fk.comp_isClosedEmbedding cl)
  have eq : (∫ g, f g ∂Measure.haar) = ∫ p, f (showStage p) ∂stageVol := by
    have me := showStage_open (𝕜 := 𝕜) |>.measurableEmbedding
    rw [← me.integral_map, stageVol, me.map_comap]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro g hg
    refine fz g (fun h ↦ hg ?_)
    obtain ⟨p,hp⟩ := stage.surjective ⟨g,h⟩
    exact ⟨p,congrArg Subtype.val hp⟩
  rw [eq, show (∫ p, f (showStage p) ∂stageVol) = _ from
    congrArg (fun ν ↦ ∫ p, f (showStage p) ∂ν) (Measure.isMulLeftInvariant_eq_smul stageVol μ)]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, integral_prod_symm _ hi]
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [hi.prod_left_ae] with k hk
  let F := fun p : (ℝ × ℝ) × 𝕜 ↦ f (tri p.1.1 p.1.2 p.2 * (k : GL2 𝕜)⁻¹)
  have hF : Integrable F ((volume.prod volume).prod volume) :=
    hall_push.integrable_comp_of_integrable hk
  rw [← hall_push.integral_comp hallHomeo.measurableEmbedding]
  change (∫ p, F p ∂((volume.prod volume).prod volume)) = _
  rw [integral_prod F hF, integral_prod _ hF.integral_prod_left]



def iwaFactor : ℝ := Classical.epsilon (HasIwaFactor (𝕜 := 𝕜))

theorem iwa : HasIwaFactor (𝕜 := 𝕜) (iwaFactor (𝕜 := 𝕜)) :=
  Classical.epsilon_spec exists_iwaFactor

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Restrict -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}


lemma Bound.restrict (h : A.Bound C s) (h' : A.Within t) : A.Bound C t := by
  refine ⟨h.nonneg,?_⟩
  intro f hf r hr b
  obtain rfl|rpos := hr.eq_or_lt
  · rw [within_iff_zero.mp h' hf (by simpa using b)] ; simp
  let g := fun x => (r / max r ‖f x‖) • f x
  have m x : 0 < max r ‖f x‖ := rpos.trans_le (le_max_left ..)
  have cg : Continuous g := (continuous_const.div (by fun_prop)
    (fun x => (m x).ne')).smul hf
  rw [h' hf cg (fun x hx => by simp [g,max_eq_left (b x hx),rpos.ne'])]
  refine h.le cg hr (fun x _ => ?_)
  dsimp only [g]
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr (m x).le), div_mul_eq_mul_div,
    div_le_iff₀ (m x)]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hr

section
variable [NormalSpace X]

lemma extend_test (hs : IsClosed s) {f : s → ℂ} (hf : Continuous f) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x : s, g x = f x := by
  obtain ⟨g,e⟩ := ContinuousMap.exists_restrict_eq hs ⟨f,hf⟩
  exact ⟨g,g.continuous,ContinuousMap.congr_fun e⟩

lemma Within.inter (h : A.Within s) (h' : A.Within t) (hs : IsClosed s) (ht : IsClosed t) :
    A.Within (s ∩ t) := by
  classical
  intro f g hf hg e
  let p x := if x ∈ s then f x else g x
  have ef : Set.EqOn p f s := fun _ hx => ite_eq_left hx
  have eg : Set.EqOn p g t := by
    intro x hx
    by_cases h : x ∈ s
    · exact (ef h).trans (e ⟨h,hx⟩)
    exact ite_eq_right h
  have cp : ContinuousOn p (s ∪ t) := (hf.continuousOn.congr ef).union_of_isClosed
    (hg.continuousOn.congr eg) hs ht
  obtain ⟨q,cq,eq⟩ := extend_test (hs.union ht) cp.domRestrict
  trans A q
  · exact h hf cq (fun x hx => ((eq ⟨x,Or.inl hx⟩).trans (ef hx)).symm)
  exact h' cq hg (fun x hx => (eq ⟨x,Or.inr hx⟩).trans (eg hx))

variable [T2Space X]

lemma Within.compact (h : A.Within s) (hs : IsClosed s) :
    ∃ t ⊆ s, IsCompact t ∧ A.Within t := by
  obtain ⟨t,ht,h'⟩ := A.exists_within
  exact ⟨_,Set.inter_subset_right,ht.inter_right hs,h'.inter h ht.isClosed hs⟩

end

def linear (A : Amp X) : C(X,ℂ) →ₗ[ℂ] ℂ where
  toFun f := A f
  map_add' f g := A.eval_add f.continuous g.continuous
  map_smul' c f := A.eval_left c f.continuous

lemma linear_apply (A : Amp X) (f : C(X,ℂ)) : A.linear f = A f := rfl

lemma Bound.representOn [CompactSpace Y] {p : Y → X}
    (h : A.Bound C (Set.range p)) (hp : Continuous p) :
    ∃ L : C(Y,ℂ) →L[ℂ] ℂ, ‖L‖ ≤ C ∧
      ∀ (f : X → ℂ) (hf : Continuous f),
        L ⟨fun y => f (p y),hf.comp hp⟩ = A f := by
  let F := (ContinuousMap.compCLM ℂ ℂ ⟨p,hp⟩).toLinearMap
  obtain ⟨r,e⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have er (u : F.range) (y : Y) : (r u) (p y) = u.val y :=
    ContinuousMap.congr_fun (congrArg Subtype.val (DFunLike.congr_fun e u)) y
  let M := A.linear.comp r
  have b (u : F.range) : ‖M u‖ ≤ C*‖u‖ := by
    refine h.le (r u).continuous (norm_nonneg _) ?_
    rintro _ ⟨y,rfl⟩
    rw [er]; exact u.val.norm_coe_le_norm y
  obtain ⟨L,eL,nL⟩ := exists_extension_norm_eq F.range (M.mkContinuous C b)
  refine ⟨L,nL.le.trans (M.mkContinuous_norm_le h.nonneg b),?_⟩
  intro f hf
  let u := F.rangeRestrict ⟨f,hf⟩
  refine (eL u).trans (h.within (r u).continuous hf ?_)
  rintro _ ⟨y,rfl⟩
  exact er u y

lemma Within.represent [CompactSpace s] (h : A.Within s) :
    ∃ L : C(s,ℂ) →L[ℂ] ℂ, ∀ (f : X → ℂ) (hf : Continuous f),
      L ⟨fun x => f x,hf.comp continuous_subtype_val⟩ = A f := by
  obtain ⟨C,_,_,b⟩ := A.bounded
  have b' : A.Bound C (Set.range (Subtype.val : s → X)) := by
    simpa using b.restrict h
  obtain ⟨L,_,e⟩ := b'.representOn continuous_subtype_val
  exact ⟨L,e⟩

lemma ofCLM [CompactSpace X] (L : C(X,ℂ) →L[ℂ] ℂ) :
    ∃ A : Amp X, A.Bound ‖L‖ Set.univ ∧
      ∀ (f : X → ℂ) (hf : Continuous f), A f = L ⟨f,hf⟩ := by
  classical
  let T (f : X → ℂ) := if h : Continuous f then L ⟨f,h⟩ else 0
  have b : Estimate T ‖L‖ Set.univ := by
    refine ⟨norm_nonneg _,?_⟩
    intro f hf r hr b
    unfold T; rw [dite_eq_left hf]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ hr).mpr fun x => b x trivial) (norm_nonneg _))
  have adm : Admissible T := by
    refine ⟨?_,?_,_,_,isCompact_univ,b⟩
    · intro f g hf hg
      unfold T; rw [dite_eq_left (by fun_prop),dite_eq_left hf,dite_eq_left hg, ← map_add]; rfl
    · intro c f hf
      unfold T; rw [dite_eq_left (by fun_prop),dite_eq_left hf]
      exact map_smul L c ⟨f,hf⟩
  exact ⟨⟨T,adm,fun _ h => dite_eq_right h⟩,b,fun _ hf => dite_eq_left hf⟩

lemma Bound.lift {p : Y → X} {t : Set Y}
    (h : A.Bound C (p '' t)) (hp : Continuous p) (ht : IsCompact t) :
    ∃ B : Amp Y, B.Bound C t ∧ B.push p = A := by
  let q : t → X := fun y => p y
  have := isCompact_iff_compactSpace.mp ht
  have b : A.Bound C (Set.range q) :=
    h.mono le_rfl (by rintro _ ⟨y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩)
  obtain ⟨L,bL,e⟩ := b.representOn (hp.comp continuous_subtype_val)
  obtain ⟨B,bB,eB⟩ := ofCLM L
  refine ⟨B.push Subtype.val,(bB.push _).mono bL (by simp),?_⟩
  apply Amp.ext; intro f hf
  rw [push_apply _ hp hf,push_apply _ continuous_subtype_val (by fun_prop),
    eB _ (by fun_prop)]
  exact e f hf

lemma Within.lift {p : Y → X} {t : Set Y}
    (h : A.Within (p '' t)) (hp : Continuous p) (ht : IsCompact t) :
    ∃ B : Amp Y, B.Within t ∧ B.push p = A := by
  obtain ⟨_,_,_,b⟩ := A.bounded
  obtain ⟨B,bB,e⟩ := (b.restrict h).lift hp ht
  exact ⟨B,bB.within,e⟩

lemma Within.lift_closed [NormalSpace X] [T2Space X] {p : Y → X}
    (h : A.Within (Set.range p)) (hp : IsClosedEmbedding p) :
    ∃ B : Amp Y, B.push p = A := by
  obtain ⟨s,hs,cs,h⟩ := h.compact hp.isClosed_range
  rw [← Set.image_preimage_eq_of_subset hs] at h
  obtain ⟨B,_,e⟩ := h.lift hp.continuous (hp.isCompact_preimage cs)
  exact ⟨B,e⟩

lemma eq_of_test [NormalSpace X] [T2Space X] {x y : X}
    (h : ∀ f : X → ℂ, Continuous f → f x = f y) : x = y := by
  by_contra ne
  obtain ⟨f,e,e',_⟩ := exists_continuous_zero_one_of_isClosed
    (s := {x}) (t := {y}) isClosed_singleton isClosed_singleton (by simp [ne])
  have a : f x = 0 := e rfl
  have b : f y = 1 := e' rfl
  have := h (fun x => (f x : ℂ)) (by fun_prop)
  simp [a,b] at this

lemma push_injective [NormalSpace Y] [T2Space Y] {p : X → Y}
    (hp : Continuous p) (inj : Function.Injective p) : Function.Injective (push p) := by
  intro A B e
  have T : Tests (fun f : X → ℂ => ∃ g, Continuous g ∧ f = fun x => g (p x)) := by
    constructor
    · rintro _ ⟨_,_,rfl⟩; fun_prop
    · exact ⟨_,continuous_const,rfl⟩
    · rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩
    · rintro _ ⟨_,hf,rfl⟩; exact ⟨_,hf.star,rfl⟩
  apply T.ext_amp
  · intro x y h
    exact inj (eq_of_test fun _ hg => h _ ⟨_,hg,rfl⟩)
  rintro _ ⟨_,hg,rfl⟩
  rw [← push_apply _ hp hg,e,push_apply _ hp hg]

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Fubini -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]
variable {A : Amp X} {s : Set X} {F : X → Y → ℂ} {f : X → ℂ} {μ : Measure Y}


lemma Within.fubini [CompactSpace s] (h : A.Within s)
    (c : ∀ y, Continuous (fun x => F x y))
    (i : Integrable (fun y => (⟨fun x => F x y,
      (c y).comp continuous_subtype_val⟩ : C(s,ℂ))) μ)
    (cf : Continuous f) (e : ∀ x ∈ s, f x = ∫ y, F x y ∂μ) :
    Integrable (fun y => A (fun x => F x y)) μ ∧
      A f = ∫ y, A (fun x => F x y) ∂μ := by
  obtain ⟨L,eL⟩ := h.represent
  simp_rw [← eL f cf, ← eL _ (c _)]
  refine ⟨L.integrable_comp i,?_⟩
  rw [L.integral_comp_comm i]
  congr 1
  ext x
  exact (e x x.2).trans (ContinuousMap.integral_apply i x).symm

variable [TopologicalSpace Y]

structure Dominated (μ : Measure Y) (F : X → Y → ℂ) : Prop where
  cont : Continuous (fun z : X × Y => F z.1 z.2)
  dom : ∀ s, IsCompact s → ∃ b : Y → ℝ, Integrable b μ ∧
    ∀ᵐ y ∂μ, ∀ x ∈ s, ‖F x y‖ ≤ b y

lemma Dominated.slice (h : Dominated μ F) (y : Y) : Continuous (fun x => F x y) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

lemma dominated_of_compact [T2Space Y] [OpensMeasurableSpace Y] [IsLocallyFiniteMeasure μ]
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧
      ∀ x ∈ s, ∀ y ∉ t, F x y = 0) :
    Dominated μ F := by
  classical
  refine ⟨c,fun s hs => ?_⟩
  obtain ⟨t,ht,kt⟩ := k s hs
  obtain ⟨b,hb⟩ := (hs.prod ht).exists_bound_of_continuousOn c.continuousOn
  refine ⟨t.indicator (fun _ => b), (integrable_indicator_iff ht.measurableSet).mpr
    (integrableOn_const ht.measure_lt_top.ne),Eventually.of_forall (fun y x hx => ?_)⟩
  by_cases hy : y ∈ t
  · rw [Set.indicator_of_mem hy]
    exact hb (x,y) ⟨hx,hy⟩
  rw [Set.indicator_of_notMem hy,kt x hx y hy,norm_zero]

lemma dominated_of_bound [IsFiniteMeasure μ]
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (b : ∀ s, IsCompact s → ∃ C, ∀ x ∈ s, ∀ y, ‖F x y‖ ≤ C) :
    Dominated μ F := by
  refine ⟨c,fun s hs => ?_⟩
  obtain ⟨C,hC⟩ := b s hs
  exact ⟨_,integrable_const C,Eventually.of_forall (fun y x hx => hC x hx y)⟩

variable [OpensMeasurableSpace Y]

lemma Dominated.integrable (h : Dominated μ F) (x : X) : Integrable (F x) μ := by
  obtain ⟨b,i,e⟩ := h.dom {x} isCompact_singleton
  exact i.mono' (fiber_cont h.cont x).aestronglyMeasurable (e.mono (fun _ he => he x rfl))

variable [SecondCountableTopology Y]

lemma integrable_section [CompactSpace s]
    (c : Continuous fun z : X × Y => F z.1 z.2)
    {b : Y → ℝ} (i : Integrable b μ)
    (e : ∀ᵐ y ∂μ, ∀ x ∈ s, ‖F x y‖ ≤ b y) :
    Integrable (fun y => (⟨fun x => F x y,
      c.comp (continuous_subtype_val.prodMk continuous_const)⟩ : C(s,ℂ))) μ := by
  let g : C(Y, C(s,ℂ)) := ContinuousMap.curry
    ⟨_, c.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  refine i.norm.mono' g.continuous.aestronglyMeasurable ?_
  filter_upwards [e] with y hy
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    (hy x x.2).trans (le_abs_self _)

lemma Dominated.section_int (h : Dominated μ F) (s : Set X) [CompactSpace s] :
    Integrable (fun y => (⟨fun x => F x y,
      (h.slice y).comp continuous_subtype_val⟩ : C(s,ℂ))) μ := by
  obtain ⟨b,i,e⟩ := h.dom s (isCompact_iff_compactSpace.mpr inferInstance)
  exact integrable_section h.cont i e

variable [WeaklyLocallyCompactSpace X]

lemma Dominated.continuous (h : Dominated μ F) : Continuous (fun x => ∫ y, F x y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs,n⟩ := exists_compact_mem_nhds x
  have := isCompact_iff_compactSpace.mp hs
  apply ContinuousOn.continuousAt _ n
  rw [continuousOn_iff_continuous_domRestrict]
  exact ContinuousMap.continuous _ |>.congr (ContinuousMap.integral_apply (h.section_int s))

lemma Dominated.fubini (h : Dominated μ F) (A : Amp X) :
    Integrable (fun y => A (fun x => F x y)) μ ∧
      A (fun x => ∫ y, F x y ∂μ) = ∫ y, A (fun x => F x y) ∂μ := by
  obtain ⟨s,hs,a⟩ := A.exists_within
  have := isCompact_iff_compactSpace.mp hs
  exact a.fubini h.slice (h.section_int _) h.continuous (fun _ _ => rfl)

lemma integral_swap (A : Amp X) (h : Dominated μ F) :
    A (fun x => ∫ y, F x y ∂μ) = ∫ y, A (fun x => F x y) ∂μ :=
  (h.fubini A).2

lemma integral_swap_of_compact [T2Space Y] [IsLocallyFiniteMeasure μ]
    (A : Amp X)
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧ ∀ x ∈ s, ∀ y ∉ t, F x y = 0) :
    A (fun x => ∫ y, F x y ∂μ) = ∫ y, A (fun x => F x y) ∂μ :=
  A.integral_swap (dominated_of_compact c k)

variable {ι : Type*} {u : ι → X → ℂ}

omit [WeaklyLocallyCompactSpace X] in
lemma Within.hasSum (h : A.Within s) (hs : IsCompact s)
    (c : ∀ i, Continuous (u i))
    {b : ι → ℝ} (hb : Summable b) (bd : ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i)
    (cf : Continuous f) (e : ∀ x ∈ s, f x = ∑' i, u i x) :
    HasSum (fun i => A (u i)) (A f) := by
  have := isCompact_iff_compactSpace.mp hs
  obtain ⟨L,eL⟩ := h.represent
  simp_rw [← eL f cf, ← eL _ (c _)]
  apply L.hasSum
  let g (i : ι) : C(s,ℂ) := ⟨_, (c i).comp continuous_subtype_val⟩
  have hg : Summable g := hb.norm.of_norm_bounded fun i =>
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
      (bd i x x.2).trans (le_abs_self _)
  have eq : (⟨_,cf.comp continuous_subtype_val⟩ : C(s,ℂ)) = ∑' i, g i := by
    ext x
    exact (e x x.2).trans ((ContinuousMap.evalCLM ℂ x).hasSum hg.hasSum).tsum_eq
  exact eq.symm ▸ hg.hasSum

lemma continuous_tsum_of_compact_dom (c : ∀ i, Continuous (u i))
    (d : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i) :
    Continuous (fun x => ∑' i, u i x) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs,n⟩ := exists_compact_mem_nhds x
  obtain ⟨b,hb,bd⟩ := d s hs
  exact (continuousOn_tsum (fun i => (c i).continuousOn) hb bd).continuousAt n

lemma eval_hasSum (A : Amp X) (c : ∀ i, Continuous (u i))
    (d : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i) :
    HasSum (fun i => A (u i)) (A (fun x => ∑' i, u i x)) := by
  obtain ⟨s,hs,h⟩ := A.exists_within
  obtain ⟨b,hb,bd⟩ := d s hs
  exact h.hasSum hs c hb bd (continuous_tsum_of_compact_dom c d) (fun _ _ => rfl)

lemma eval_tsum (A : Amp X) (c : ∀ i, Continuous (u i))
    (d : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i) :
    A (fun x => ∑' i, u i x) = ∑' i, A (u i) :=
  (A.eval_hasSum c d).tsum_eq.symm

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Function -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology
open MeasureTheory

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {φ ψ f : X → ℂ} {A B : Amp X}


structure Density (A : Amp X) (μ : Measure X) (φ : X → ℂ) : Prop where
  cont : Continuous φ
  compact : HasCompactSupport φ
  eval : ∀ {f : X → ℂ}, Continuous f → A f = ∫ x, φ x * f x ∂μ

lemma Density.mass (h : A.Density μ φ) : A.mass = ∫ x, φ x ∂μ := by
  simpa [Amp.mass] using h.eval (continuous_const (y := 1))

lemma Density.eq (h : A.Density μ φ) (h' : B.Density μ φ) : A = B :=
  ext fun _ hf => (h.eval hf).trans (h'.eval hf).symm

lemma density_zero (μ : Measure X) : (0 : Amp X).Density μ (fun _ => 0) :=
  ⟨continuous_const,HasCompactSupport.zero,by simp⟩

lemma Density.weigh (h : A.Density μ φ) (hf : Continuous f) :
    (A.weigh f).Density μ (fun x => φ x * f x) := by
  refine ⟨h.cont.mul hf,h.compact.mul_right,?_⟩
  intro g hg
  rw [weigh_apply _ hf hg, h.eval (by fun_prop)]
  simp only [mul_assoc]

lemma Density.smul (h : A.Density μ φ) (c : ℂ) :
    (c • A).Density μ (fun x => c * φ x) := by
  simpa only [mul_comm _ c, weigh_const] using h.weigh (continuous_const (y := c))

lemma Density.neg (h : A.Density μ φ) : (-A).Density μ (fun x => -φ x) := by
  simpa using h.smul (-1)

lemma Density.within (h : A.Density μ φ) : A.Within (Function.support φ) := by
  intro f g hf hg e
  rw [h.eval hf,h.eval hg]
  congr 1
  funext x
  by_cases hz : φ x = 0
  · simp [hz]
  rw [e hz]

lemma Density.mirror (h : A.Density μ φ) :
    A.mirror.Density μ (fun x => star (φ x)) := by
  refine ⟨h.cont.star,h.compact.comp_left (star_zero _),?_⟩
  intro f hf
  rw [mirror_apply _ hf,h.eval (by fun_prop), ←starRingEnd_apply, ← integral_conj]
  simp only [starRingEnd_apply,star_mul',star_star]

variable [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]

lemma integrable_mul_of_compact_left
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (c : Continuous φ) (k : HasCompactSupport φ) (hf : Continuous f) :
    Integrable (fun x => φ x * f x) μ :=
  (c.mul hf).integrable_of_hasCompactSupport k.mul_right

lemma Density.integrable (h : A.Density μ φ) : Integrable φ μ :=
  h.cont.integrable_of_hasCompactSupport h.compact

lemma Density.integrable_mul (h : A.Density μ φ) (hf : Continuous f) :
    Integrable (fun x => φ x * f x) μ :=
  integrable_mul_of_compact_left μ h.cont h.compact hf

lemma Density.add (h : A.Density μ φ) (h' : B.Density μ ψ) :
    (A+B).Density μ (fun x => φ x + ψ x) := by
  refine ⟨h.cont.add h'.cont,h.compact.add h'.compact,?_⟩
  intro f hf
  rw [add_apply,h.eval hf,h'.eval hf, ← integral_add (h.integrable_mul hf) (h'.integrable_mul hf)]
  simp only [add_mul]

lemma Density.sub (h : A.Density μ φ) (h' : B.Density μ ψ) :
    (A-B).Density μ (fun x => φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma densityEstimate (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (c : Continuous φ) (k : HasCompactSupport φ) :
    Estimate (fun f => ∫ x, φ x * f x ∂μ) (∫ x, ‖φ x‖ ∂μ) (Function.support φ) := by
  refine ⟨integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro f hf r _ b
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_mul_of_compact_left μ c k hf).norm
    ((c.integrable_of_hasCompactSupport k).norm.mul_const r) ?_)
  intro x
  change ‖φ x * f x‖ ≤ _
  rw [norm_mul]
  by_cases hz : φ x = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (b x hz) (norm_nonneg _)

lemma Density.bound (h : A.Density μ φ) :
    A.Bound (∫ x, ‖φ x‖ ∂μ) (Function.support φ) := by
  have e := densityEstimate μ h.cont h.compact
  refine ⟨e.nonneg,?_⟩
  intro f hf r hr b
  rw [h.eval hf]
  exact e.le hf hr b

def ofDensity (μ : Measure X) [IsLocallyFiniteMeasure μ] (φ : X → ℂ) : Amp X := by
  classical
  refine if h : Continuous φ ∧ HasCompactSupport φ then
    build (fun f => ∫ x, φ x * f x ∂μ) ?_ else 0
  constructor
  · intro f g hf hg
    simp only [mul_add]
    exact integral_add (integrable_mul_of_compact_left μ h.1 h.2 hf)
      (integrable_mul_of_compact_left μ h.1 h.2 hg)
  · intro c f _
    simp only [mul_left_comm _ c]
    exact integral_const_mul ..
  exact ⟨_,_,h.2,(densityEstimate μ h.1 h.2).mono le_rfl (subset_tsupport _)⟩

lemma density_ofDensity (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (c : Continuous φ) (k : HasCompactSupport φ) : (ofDensity μ φ).Density μ φ := by
  refine ⟨c,k,?_⟩
  intro f hf
  rw [ofDensity,dite_eq_left ⟨c,k⟩,build_apply _ hf]

lemma Density.eq_ofDensity (h : A.Density μ φ) : A = ofDensity μ φ :=
  h.eq (density_ofDensity μ h.cont h.compact)

lemma smooth_ofDensity (μ : Measure X) [IsLocallyFiniteMeasure μ] (φ : X → ℂ) :
    ∃ ψ, (ofDensity μ φ).Density μ ψ := by
  by_cases h : Continuous φ ∧ HasCompactSupport φ
  · exact ⟨_,density_ofDensity μ h.1 h.2⟩
  rw [ofDensity,dite_eq_right h]
  exact ⟨_,density_zero _⟩

variable [μ.IsOpenPosMeasure]

lemma Density.eq_zero (h : (0 : Amp X).Density μ φ) (x : X) : φ x = 0 := by
  by_contra hx
  have cp : Continuous fun x => ‖φ x‖ ^ 2 := h.cont.norm.pow 2
  have kp : HasCompactSupport (fun x => ‖φ x‖ ^ 2) :=
    h.compact.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)
  have b := integral_pos_of_integrable_nonneg_nonzero (μ := μ) cp
    (cp.integrable_of_hasCompactSupport kp) (fun _ => sq_nonneg _) (x := x) (by simp [hx])
  have e := h.eval (f := fun x => (starRingEnd ℂ) (φ x)) h.cont.star
  simp only [zero_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at e
  exact b.ne' (by exact_mod_cast e.symm)

lemma Density.unique (h : A.Density μ φ) (h' : A.Density μ ψ) : φ = ψ := by
  have e := h.sub h'
  rw [sub_self] at e
  exact funext fun x => sub_eq_zero.mp (e.eq_zero x)

lemma Density.support_subset [NormalSpace X] [T2Space X]
    (h : A.Density μ φ) {s : Set X} (a : A.Within s) (hs : IsClosed s) :
    Function.support φ ⊆ s := by
  intro x hx
  by_contra ne
  obtain ⟨g,e,e',_⟩ := exists_continuous_zero_one_of_isClosed
    (t := {x}) hs isClosed_singleton (by simp [ne])
  have g0 (y) (hy : y ∈ s) : g y = 0 := e hy
  have g1 : g x = 1 := e' rfl
  have c : Continuous fun x => (g x : ℂ) := by fun_prop
  have d := h.weigh c
  rw [a.weigh_eq c (continuous_const (y := 0))
    (fun y hy => by simp [g0 y hy]), weigh_const,zero_smul] at d
  exact hx (by simpa [g1] using d.eq_zero x)

lemma Density.within_iff [NormalSpace X] [T2Space X]
    (h : A.Density μ φ) {s : Set X} (hs : IsClosed s) :
    A.Within s ↔ Function.support φ ⊆ s :=
  ⟨fun a => h.support_subset a hs,h.within.mono⟩

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Transform -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {φ ψ f : X → ℂ} {A B : Amp X}

lemma Density.change_measure (h : A.Density μ φ) {ν : Measure X} {c : ENNReal}
    (e : μ = c • ν) : A.Density ν (fun x => (c.toReal : ℂ) * φ x) := by
  refine ⟨continuous_const.mul h.cont,h.compact.mul_left,?_⟩
  intro f hf
  rw [h.eval hf,e,integral_smul_measure,Complex.real_smul, ← integral_const_mul]
  simp only [mul_assoc]

lemma Density.unrestrict {s : Set X} (h : A.Density (μ.restrict s) φ)
    (z : ∀ x ∉ s, φ x = 0) : A.Density μ φ := by
  refine ⟨h.cont,h.compact,?_⟩
  intro f hf
  rw [h.eval hf]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [z x hx,zero_mul])

variable [BorelSpace X] [BorelSpace Y]
variable {ψ : Y → ℂ}

lemma Density.push_map (h : A.Density μ φ)
    {p : X → Y} (hp : Continuous p)
    (c : Continuous ψ) (k : HasCompactSupport ψ)
    (e : ∀ x, ψ (p x) = φ x) :
    (A.push p).Density (μ.map p) ψ := by
  refine ⟨c,k,?_⟩
  intro f hf
  rw [push_apply _ hp hf,h.eval (by fun_prop),integral_map hp.measurable.aemeasurable
    (by exact (c.mul hf).aestronglyMeasurable)]
  simp only [e]

lemma Density.push_homeo (h : A.Density μ φ) (e : X ≃ₜ Y) :
    (A.push e).Density (μ.map e) (fun y => φ (e.symm y)) :=
  h.push_map e.continuous (h.cont.comp e.symm.continuous)
    (h.compact.comp_homeomorph e.symm) (fun x => by rw [e.symm_apply_apply])

variable [T2Space X] [T2Space Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

lemma Density.prod {B : Amp Y} (h : A.Density μ φ) (h' : B.Density ν ψ) :
    (A.prod B).Density (μ.prod ν) (fun z => φ z.1 * ψ z.2) := by
  have c : Continuous (fun z : X × Y => φ z.1 * ψ z.2) :=
    (h.cont.comp continuous_fst).mul (h'.cont.comp continuous_snd)
  have k : HasCompactSupport (fun z : X × Y => φ z.1 * ψ z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact (h.compact.prod h'.compact)
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have d := density_ofDensity (μ.prod ν) c k
  suffices A.prod B = ofDensity (μ.prod ν) (fun z => φ z.1 * ψ z.2) by rw [this]; exact d
  apply ext_prod; intro f g hf hg
  rw [prod_apply_mul _ _ hf hg,d.eval (by fun_prop),h.eval hf,h'.eval hg,
    ← integral_prod_mul]
  congr 1; funext z; exact mul_mul_mul_comm ..

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Smear -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {F : X → Y → ℂ}

lemma compact_eval [T2Space Y] (A : Amp X)
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧ ∀ x ∈ s, ∀ y ∉ t, F x y = 0) :
    HasCompactSupport (fun y => A (fun x => F x y)) := by
  obtain ⟨s,hs,h⟩ := A.exists_within
  obtain ⟨t,ht,z⟩ := k s hs
  apply HasCompactSupport.of_support_subset_isCompact ht
  intro y hy
  by_contra e
  exact hy (within_iff_zero.mp h (c.comp (continuous_id.prodMk continuous_const))
    (fun x hx => z x hx y e))

variable [WeaklyLocallyCompactSpace X]
  [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ]

lemma density_smear (A : Amp X) {B : Amp Y} (D : X → Amp Y)
    (e : ∀ f, Continuous f → B f = A (fun x => D x f))
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧ ∀ x ∈ s, ∀ y ∉ t, F x y = 0)
    (d : ∀ x, (D x).Density μ (F x)) :
    B.Density μ (fun y => A (fun x => F x y)) := by
  refine ⟨A.continuous (c.comp continuous_swap),compact_eval A c k,?_⟩
  intro f hf
  rw [e f hf]
  simp_rw [(d _).eval hf]
  rw [A.integral_swap_of_compact]
  · congr 1; funext y
    exact A.eval_right _ (c.comp (continuous_id.prodMk continuous_const))
  · exact c.mul (hf.comp continuous_snd)
  · intro s hs
    obtain ⟨t,ht,z⟩ := k s hs
    exact ⟨t,ht,fun x hx y hy => by rw [z x hx y hy, zero_mul]⟩

end

open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {B : Amp G} {φ : G → ℂ}

lemma Density.push_inv [μ.IsInvInvariant] (h : B.Density μ φ) :
    (B.push (·⁻¹)).Density μ (fun x => φ x⁻¹) := by
  rw [← Measure.map_inv_eq_self μ]
  exact h.push_homeo (Homeomorph.inv G)

lemma Density.star [μ.IsInvInvariant] (h : B.Density μ φ) :
    (star B).Density μ (fun x => star (φ x⁻¹)) :=
  h.mirror.push_inv

lemma Density.point_mul [μ.IsMulLeftInvariant] (h : B.Density μ φ) (x : G) :
    (point x * B).Density μ (fun y => φ (x⁻¹ * y)) := by
  rw [point_mul_push, ← map_mul_left_eq_self μ x]
  exact h.push_homeo (Homeomorph.mulLeft x)

lemma Density.mul_point [μ.IsMulRightInvariant] (h : B.Density μ φ) (x : G) :
    (B * point x).Density μ (fun y => φ (y * x⁻¹)) := by
  rw [mul_point_push, ← map_mul_right_eq_self μ x]
  exact h.push_homeo (Homeomorph.mulRight x)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [IsLocallyFiniteMeasure μ]

lemma Density.mul_left [μ.IsMulLeftInvariant] (h : B.Density μ φ) (A : Amp G) :
    (A * B).Density μ (fun y => A (fun x => φ (x⁻¹ * y))) := by
  refine density_smear A (fun x => point x * B) ?_ (h.cont.comp (by fun_prop)) ?_
    (h.point_mul)
  · intro f hf
    rw [mul_apply _ _ hf]
    simp_rw [point_mul_apply _ _ hf]
  intro s hs
  refine ⟨_,hs.mul h.compact,fun x hx y hy => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun hz => hy (by simpa using Set.mul_mem_mul hx hz)

lemma Density.mul_right [μ.IsMulRightInvariant] (h : B.Density μ φ) (A : Amp G) :
    (B * A).Density μ (fun y => A (fun x => φ (y * x⁻¹))) := by
  refine density_smear A (fun x => B * point x) ?_ (h.cont.comp (by fun_prop)) ?_
    (h.mul_point)
  · intro f hf
    rw [mul_apply _ _ hf, B.swap A (by fun_prop)]
    simp_rw [mul_point_apply _ _ hf]
  intro s hs
  refine ⟨_,h.compact.mul hs,fun x hx y hy => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun hz => hy (by simpa using Set.mul_mem_mul hz hx)

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Invariant -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

open scoped ENNReal NNReal

omit [T2Space G] in
lemma haar_eq_of_mass (μ ν : Measure G) [μ.IsHaarMeasure]
    [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    {s : Set G} (he : ν s = μ s) (p : μ s ≠ 0) (f : μ s ≠ ∞) :
    ν = μ := by
  let c : ℝ≥0∞ := ν.haarScalarFactor μ
  have e : ν = c • μ := ν.isMulLeftInvariant_eq_smul μ
  rw [e,Measure.smul_apply,smul_eq_mul] at he
  have c1 : c = 1 := (ENNReal.mul_left_inj p f).mp (he.trans (one_mul _).symm)
  rw [e,c1,one_smul]

lemma haar_map_involutive (μ : Measure G) [μ.IsHaarMeasure] {p : G → G}
    [IsFiniteMeasureOnCompacts (μ.map p)] [(μ.map p).IsMulLeftInvariant]
    (c : Continuous p) (i : Function.Involutive p) :
    μ.map p = μ := by
  obtain ⟨K,hK,nK⟩ := exists_compact_mem_nhds (1:G)
  let s := K ∪ p '' K
  have hs := hK.union (hK.image c)
  have ns : s ∈ 𝓝 (1:G) := mem_of_superset nK Set.subset_union_left
  have ps : p ⁻¹' s = s := by
    have m : Set.MapsTo p s s := by
      rintro x (hx|⟨y,hy,rfl⟩)
      · exact Or.inr ⟨x,hx,rfl⟩
      · rw [i]; exact Or.inl hy
    exact Set.Subset.antisymm (fun x hx => i x ▸ m hx) m
  refine haar_eq_of_mass μ _ (s := s) ?_ (μ.measure_pos_of_mem_nhds ns).ne'
    hs.measure_lt_top.ne
  rw [Measure.map_apply c.measurable hs.measurableSet,ps]


scoped instance (priority := 50) invHaar (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  have : IsFiniteMeasureOnCompacts (μ.map (·⁻¹)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts μ.inv)
  have : (μ.map (·⁻¹)).IsMulLeftInvariant := inferInstanceAs μ.inv.IsMulLeftInvariant
  exact ⟨haar_map_involutive μ continuous_inv inv_inv⟩

lemma haar_map_involution (μ : Measure G) [μ.IsHaarMeasure] {p : G → G}
    (c : Continuous p) (i : Function.Involutive p)
    (m : ∀ x y, p (x*y) = p x * p y) :
    μ.map p = μ := by
  let e : G ≃ₜ* G := {
    toFun := p
    invFun := p
    left_inv := i
    right_inv := i
    map_mul' := m
    continuous_toFun := c
    continuous_invFun := c }
  exact haar_map_involutive μ (p := e) c i

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Smooth -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]


abbrev Has (A : Amp G) (φ : G → ℂ) : Prop := A.Density Measure.haar φ



def Smooth (A : Amp G) : Prop := ∃ φ, A.Has φ

variable {A B : Amp G} {φ : G → ℂ}

lemma Has.smooth (h : A.Has φ) : A.Smooth := ⟨_,h⟩

lemma Density.exists_change {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (h : A.Density μ φ) (ν : Measure G) [ν.IsHaarMeasure] :
    ∃ ψ, A.Density ν ψ :=
  ⟨_, h.change_measure (c := (μ.haarScalarFactor ν : ENNReal))
    (μ.isMulLeftInvariant_eq_smul ν)⟩

lemma Density.smooth {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (h : A.Density μ φ) : A.Smooth :=
  h.exists_change Measure.haar

lemma Smooth.exists_density (h : A.Smooth) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ φ, A.Density μ φ := by
  obtain ⟨_,d⟩ := h; exact d.exists_change μ

lemma smooth_zero : (0 : Amp G).Smooth := ⟨_,density_zero _⟩

lemma Smooth.add (h : A.Smooth) (h' : B.Smooth) : (A+B).Smooth := by
  obtain ⟨_,d⟩ := h; obtain ⟨_,d'⟩ := h'
  exact ⟨_,d.add d'⟩

lemma Smooth.smul (h : A.Smooth) (c : ℂ) : (c • A).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.smul c⟩

lemma Smooth.neg (h : A.Smooth) : (-A).Smooth := by simpa using h.smul (-1)

lemma Smooth.sub (h : A.Smooth) (h' : B.Smooth) : (A-B).Smooth := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Smooth.mirror (h : A.Smooth) : A.mirror.Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.mirror⟩

lemma Smooth.weigh (h : A.Smooth) (φ : G → ℂ) : (A.weigh φ).Smooth := by
  by_cases c : Continuous φ
  · obtain ⟨_,d⟩ := h; exact ⟨_,d.weigh c⟩
  rw [weigh_of_not_continuous _ c]; exact smooth_zero

lemma Smooth.mul_left (h : A.Smooth) (B : Amp G) : (B*A).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.mul_left B⟩

lemma Smooth.prod {B : Amp H} (h : A.Smooth) (h' : B.Smooth) : (A.prod B).Smooth := by
  obtain ⟨_,d⟩ := h; obtain ⟨_,d'⟩ := h'
  exact (d.prod d').smooth

lemma Smooth.push_equiv (h : A.Smooth) (e : G ≃ₜ* H) : (A.push e).Smooth := by
  obtain ⟨_,d⟩ := h
  exact Density.smooth (μ := Measure.haar.map e) (d.push_homeo e.toHomeomorph)

section
variable [(Measure.haar : Measure G).IsMulRightInvariant]

lemma Smooth.star (h : A.Smooth) : (star A).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.star⟩

lemma Smooth.mul_right (h : A.Smooth) (B : Amp G) : (A*B).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.mul_right B⟩

end


def kernel (A : Amp G) : G → ℂ := by
  classical
  exact if h : A.Smooth then h.choose else fun _ => 0

lemma Smooth.has (h : A.Smooth) : A.Has A.kernel := by
  rw [kernel,dite_eq_left h]; exact h.choose_spec

lemma Has.kernel_eq (h : A.Has φ) : A.kernel = φ := h.smooth.has.unique h

lemma continuous_kernel (A : Amp G) : Continuous A.kernel := by
  by_cases h : A.Smooth
  · exact h.has.cont
  rw [kernel,dite_eq_right h]; exact continuous_const

lemma compact_kernel (A : Amp G) : HasCompactSupport A.kernel := by
  by_cases h : A.Smooth
  · exact h.has.compact
  rw [kernel,dite_eq_right h]; exact HasCompactSupport.zero



def test (φ : G → ℂ) : Amp G := ofDensity Measure.haar φ

lemma smooth_test (φ : G → ℂ) : (test φ).Smooth := smooth_ofDensity _ _

lemma has_test (c : Continuous φ) (k : HasCompactSupport φ) : (test φ).Has φ :=
  density_ofDensity _ c k

lemma Smooth.test_kernel (h : A.Smooth) : test A.kernel = A := h.has.eq_ofDensity.symm

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Roll -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]

variable [Components 𝕜]

open scoped Pointwise

omit [MeasureSpace 𝕜] [Components 𝕜] in
theorem Glossy.rough {A : Amp (GL2 𝕜)} {f : GL2 𝕜 → ℂ}
    (hf : Glossy f) (d : A.Has f) : A.Rough id := by
  obtain ⟨U,hU,nU⟩ := exists_compact_mem_nhds (1:GL2 𝕜)
  let K := tsupport f ∪ U * tsupport f
  have hK : IsCompact K := d.compact.union (hU.mul d.compact)
  obtain ⟨C,hC,b⟩ := hf.estimate hK
  refine ⟨Measure.haar.real K * C, by positivity, K,hK,?_⟩
  filter_upwards [nU,b] with u hu e
  have z (x) (hx : x ∉ K) : f (u⁻¹*x) - f x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (x := x) (fun h ↦ hx (Or.inl h)),
      sub_zero]
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr (by simpa using mul_mem_mul hu h)))
  refine (((d.point_mul u).sub d).bound).mono ?_ (fun x hx ↦ Classical.byContradiction fun hn ↦ hx (z x hn))
  have hi := ((d.point_mul u).sub d).integrable.norm.integrableOn (s := K)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K), mul_assoc]
  · rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hi (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet e
  · exact fun x hx ↦ norm_eq_zero.mpr (z x hx)

namespace Shade
variable (s : Shade 𝕜) (h : Knob)


def out : Amp (GL2 𝕜) :=
  (iwaFactor (𝕜 := 𝕜) : ℂ)⁻¹ • Amp.test (s.kernel h)

lemma density : (s.out h).Has (fun g ↦ (iwaFactor (𝕜 := 𝕜) : ℂ)⁻¹ * s.kernel h g) :=
  (Amp.has_test (s.kernel_cont h) (s.kernel_compact h)).smul _

lemma within : (s.out h).Within (pos 𝕜) :=
  (s.density h).within.mono <| fun g hg ↦ by
    by_contra hn
    exact hg (by simp [s.kernel_zero h hn])

lemma rough : (s.out h).Rough id :=
  ((s.kernel_glossy h).rough
    (Amp.has_test (s.kernel_cont h) (s.kernel_compact h))).smul _

lemma point_out (k : rots 𝕜) :
    Amp.point (k:GL2 𝕜) * s.out h = s.χ k • s.out h := by
  symm
  apply ((s.density h).smul (s.χ k)).eq
  convert (s.density h).point_mul k using 1
  funext x
  rw [s.kernel_left]; ring

end Shade

def conjG : GL2 ℂ →* GL2 ℂ := GL2.map (starRingEnd ℂ)

lemma continuous_conjG : Continuous conjG := GL2.continuous_map (by fun_prop)

lemma conjG_involutive : Function.Involutive conjG := by
  intro g; apply GL2.ext <;> simp [conjG]

lemma kernel_conjG (h : Knob) (g : GL2 ℂ) :
    sphere.kernel h (conjG g) = sphere.kernel h g := by
  simp [Shade.kernel, recipe, depth, radial, conjG, sphere]

end Arch

namespace Knob
open Arch

variable (h : Knob)


def complex : Amp (GL2 ℂ) := sphere.out h



def real : Amp (GL2 ℝ) := day.out h + night.out h

lemma smooth_complex : h.complex.Smooth := (sphere.density h).smooth

lemma smooth_real : h.real.Smooth :=
  (day.density h).smooth.add (night.density h).smooth

lemma within_real : h.real.Within (pos ℝ) := (day.within h).add (night.within h)

lemma rough_complex : h.complex.Rough id := sphere.rough h

lemma rough_real : h.real.Rough id := (day.rough h).add (night.rough h)

lemma point_complex {k : GL2 ℂ} (hk : k ∈ orth ℂ) :
    Amp.point k * h.complex = h.complex := by
  simpa [complex] using sphere.point_out h ⟨k, hk, mem_pos_complex k⟩

lemma push_conjG : h.complex.push conjG = h.complex := by
  have d := sphere.density h
  have e := d.push_map continuous_conjG d.cont d.compact (fun x ↦ by rw [kernel_conjG])
  rw [haar_map_involution _ continuous_conjG conjG_involutive (map_mul _)] at e
  exact e.eq d

end Knob
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Ground -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

abbrev Row := Option Nat.Primes

abbrev Ground (r : Row) : Type :=
  match r with
  | none => ℝ
  | some p => ℚ_[p]

abbrev Air (r : Row) : Type :=
  match r with
  | none => ℂ
  | some p => QL p

variable (r : Row)

instance : NontriviallyNormedField (Ground r) :=
  match r with
  | none => inferInstanceAs (NontriviallyNormedField ℝ)
  | some p => inferInstanceAs (NontriviallyNormedField ℚ_[p])

instance : NontriviallyNormedField (Air r) :=
  match r with
  | none => inferInstanceAs (NontriviallyNormedField ℂ)
  | some p => inferInstanceAs (NontriviallyNormedField (QL p))

instance : NormedAlgebra (Ground r) (Air r) :=
  match r with
  | none => inferInstanceAs (NormedAlgebra ℝ ℂ)
  | some p => inferInstanceAs (NormedAlgebra ℚ_[p] (QL p))

instance : ProperSpace (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
instance : CharZero (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
instance : CharZero (Air r) := by cases r <;> dsimp [Air] <;> infer_instance
instance : Algebra.IsAlgebraic (Ground r) (Air r) := by cases r <;> dsimp [Air, Ground] <;> infer_instance
instance : IsAlgClosed (Air r) := by cases r <;> dsimp [Air] <;> infer_instance

scoped instance (p : ℕ) [Fact p.Prime] : MeasurableSpace ℚ_[p] := borel _
scoped instance (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

scoped instance : MeasurableSpace (Ground r) := borel _
scoped instance : BorelSpace (Ground r) := ⟨rfl⟩

lemma Ground.dense : DenseRange (fun x : ℚ => (x : Ground r)) := by
  cases r with
  | none => exact Rat.denseRange_cast (𝕜:=ℝ)
  | some p => exact Padic.denseRange_ratCast p

abbrev GalAir := Gal(Air r/Ground r)

lemma Air.fixed (x : Air r) :
    (∃ y, algebraMap (Ground r) (Air r) y = x) ↔ ∀ g : GalAir r, g x = x := by
  have : IsAlgClosure (Ground r) (Air r) := ⟨inferInstance,inferInstance⟩
  exact InfiniteGalois.mem_range_algebraMap_iff_fixed x

def airLoc : GalAir r →* GQ :=
  match r with
  | some p => loc p
  | none => resC.comp (AlgEquiv.restrictScalarsHom ℚ)

def liftAir : QB →+* Air r :=
  match r with
  | some p => via p
  | none => arch

lemma lift_airLoc (g : GalAir r) (x : QB) : liftAir r (airLoc r g x) = g (liftAir r x) := by
  cases r
  · exact arch_resC (g.restrictScalars ℚ) x
  · exact via_loc _ g x

variable {r}

lemma galAir_arch (g : GalAir none) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h|h
  · exact Or.inl (AlgEquiv.coe_toAlgHom_injective h)
  · exact Or.inr (AlgEquiv.coe_toAlgHom_injective h)

lemma norm_galAir (g : GalAir r) (x : Air r) : ‖g x‖ = ‖x‖ := by
  cases r
  · rcases galAir_arch g with rfl|rfl <;> simp
  · exact norm_gloc g x

@[simp] lemma airLoc_some (p : Nat.Primes) : airLoc (some p) = loc p := rfl
@[simp] lemma liftAir_some (p : Nat.Primes) : liftAir (some p) = via p := rfl
@[simp] lemma liftAir_none : liftAir none = arch := rfl
@[simp] lemma airLoc_conj : airLoc none Complex.conjAe = conjInf := rfl
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Block -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

private def equivariant (K : Type) [Field K] (_ : NumberField K) (r : Row) :
          Subalgebra (Ground r) (Emb K → Air r) where
        carrier := {x | ∀ (g : GalAir r) (a : Emb K), x (airLoc r g • a) = g (x a)}
  /- -/ add_mem' := by intro x y hx hy g a; simp [hx g, hy g]
        mul_mem' := by intro x y hx hy g a; simp [hx g, hy g]
        algebraMap_mem' := by
          intro c g a
          exact (g.commutes c).symm


def B (K : Type) [Field K] [NumberField K] (r : Row) : Type :=
  equivariant K inferInstance r

namespace B
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

def ap (x : B K r) : Emb K → Air r := x.1

instance : CoeFun (B K r) (fun _ => Emb K → Air r) := ⟨ap⟩

lemma equiv (x : B K r) (g : GalAir r) (a : Emb K) :
    x (airLoc r g • a) = g (x a) := x.2 g a

lemma ext {x y : B K r} (h : ∀ a, x a = y a) : x = y :=
  Subtype.ext (funext h)

instance : NormedCommRing (B K r) :=
  inferInstanceAs (NormedCommRing (equivariant K inferInstance r))

instance : NormedAlgebra (Ground r) (B K r) :=
  inferInstanceAs (NormedAlgebra (Ground r) (equivariant K inferInstance r))
variable {p : Nat.Primes}


instance : NormedAlgebra ℝ (B K none) :=
  instNormedAlgebraGround (r:=none)

instance : NormedAlgebra ℚ_[p] (B K (some p)) :=
  instNormedAlgebraGround (r:=some p)

def mk (x : Emb K → Air r)
    (h : ∀ (g : GalAir r) (a : Emb K), x (airLoc r g • a) = g (x a)) : B K r :=
  ⟨x, h⟩

@[simp] lemma mk_apply (x : Emb K → Air r) (h) (a) : mk x h a = x a := by rfl

variable (x y : B K r) (a : Emb K)

@[simp] lemma zero_apply : (0:B K r) a = 0 := by rfl
@[simp] lemma add_apply : (x+y) a = x a + y a := by rfl
@[simp] lemma sub_apply : (x-y) a = x a - y a := by rfl
@[simp] lemma neg_apply : (-x) a = -x a := by rfl
@[simp] lemma one_apply : (1:B K r) a = 1 := by rfl
@[simp] lemma mul_apply : (x*y) a = x a * y a := by rfl

def eval (r : Row) (a : Emb K) : B K r →+* Air r where
  toFun x := x a
  map_zero' := zero_apply a
  map_one' := one_apply a
  map_add' x y := add_apply x y a
  map_mul' x y := mul_apply x y a

@[simp] lemma eval_apply : eval r a x = x a := by rfl

instance : Nontrivial (B K r) := (eval r (Classical.arbitrary _)).domain_nontrivial
instance : NormOneClass (B K r) := by
  constructor
  change ‖(1 : Emb K → Air r)‖ = 1
  exact norm_one
instance : CharZero (B K r) := (eval r (Classical.arbitrary _)).charZero

@[simp] lemma natCast_apply (n : ℕ) : (n : B K r) a = n := map_natCast (eval r a) n
@[simp] lemma intCast_apply (n : ℤ) : (n : B K r) a = n := map_intCast (eval r a) n
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : B K r) a = ofNat(n) :=
  natCast_apply a n

@[simp] lemma pow_apply (n : ℕ) : (x^n) a = x a ^ n := map_pow (eval r a) x n

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → B K r) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum (eval r a) _ _
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → B K r) :
    (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a := map_prod (eval r a) _ _

lemma norm_le_iff {x : B K r} {b : ℝ} : ‖x‖ ≤ b ↔ ∀ a, ‖x a‖ ≤ b :=
  pi_norm_le_iff_of_nonempty x.ap

lemma norm_apply_le : ‖x a‖ ≤ ‖x‖ := norm_le_iff.mp le_rfl a

@[simp] lemma algebraMap_apply (c : Ground r) :
    (algebraMap (Ground r) (B K r) c) a = algebraMap _ _ c := by rfl
@[simp] lemma smul_apply (c : Ground r) : (c • x) a = c • x a := by rfl

@[simp] lemma algebraMap_apply_none (c : ℝ) :
    (algebraMap ℝ (B K none) c) a = algebraMap _ _ c := by rfl
@[simp] lemma smul_apply_none (c : ℝ) (x : B K none) : (c • x) a = c • x a := by rfl
@[simp] lemma eval_apply_none (x : B K none) : eval none a x = x a := rfl

@[simp] lemma algebraMap_apply_some (c : ℚ_[p]) :
    (algebraMap ℚ_[p] (B K (some p)) c) a = algebraMap _ _ c := by rfl
@[simp] lemma smul_apply_some (c : ℚ_[p]) (x : B K (some p)) : (c • x) a = c • x a := by rfl
@[simp] lemma eval_apply_some (x : B K (some p)) : eval (some p) a x = x a := rfl

instance : IsUltrametricDist (B K (some p)) := by
  constructor
  intro x y z
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  apply norm_le_iff.mpr
  intro a
  rw [sub_apply]
  have h := IsUltrametricDist.dist_triangle_max (x a) (y a) (z a)
  simp only [dist_eq_norm] at h
  exact h.trans (max_le_max ((x-y).norm_apply_le a) ((y-z).norm_apply_le a))

instance : MeasurableSpace (B K r) := borel _
instance : BorelSpace (B K r) := ⟨rfl⟩

lemma continuous_ap : Continuous (fun x : B K r => x a) :=
  (continuous_apply a).comp continuous_subtype_val


def diag (r : Row) : K →+* B K r where
  toFun y := mk (fun a => liftAir r (a y)) (fun g _ => lift_airLoc _ g _)
  map_zero' := ext fun a => by simp [mk_apply, zero_apply]
  map_one' := ext fun a => by simp [mk_apply, one_apply]
  map_add' x y := ext fun a => by change liftAir r (a (x + y)) = liftAir r (a x) + liftAir r (a y); rw [map_add, map_add]
  map_mul' x y := ext fun a => by change liftAir r (a (x * y)) = liftAir r (a x) * liftAir r (a y); rw [map_mul, map_mul]

@[simp] lemma diag_apply (r : Row) (x : K) (a : Emb K) :
    diag r x a = liftAir r (a x) := by rfl

def map (r : Row) (f : K →+* L) : B K r →+* B L r where
  toFun x := mk (fun b => x (b.comp f)) (fun g b => x.equiv g (b.comp f))
  map_zero' := ext fun _ => rfl
  map_one' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

variable (f : K →+* L)

@[simp] lemma map_apply (x : B K r) (b : Emb L) :
    map r f x b = x (b.comp f) := by rfl
@[simp] lemma map_diag (r : Row) (x : K) : map r f (diag r x) = diag r (f x) := by apply ext; intro _; simp
@[simp] lemma map_norm (x : B K r) : ‖map r f x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [norm_le_iff]; intro b; simpa using x.norm_apply_le (b.comp f)
  · rw [norm_le_iff]; intro a
    obtain ⟨b,rfl⟩ := a.extend f
    exact (map r f x).norm_apply_le b

lemma map_isometry (r : Row) (f : K →+* L) : Isometry (map r f) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, map_norm, ← dist_eq_norm]

lemma continuous_map (r : Row) (f : K →+* L) : Continuous (map r f) :=
  (map_isometry r f).continuous

lemma unit_iff : IsUnit x ↔ ∀ a, x a ≠ 0 := by
  refine ⟨fun h a => (h.map (eval r a)).ne_zero, fun h => ?_⟩
  rw [isUnit_iff_exists_inv]; refine ⟨
    mk (fun a => (x a)⁻¹) (by intro g a; simp only [x.equiv, map_inv₀]), ?_⟩
  apply ext; intro a
  simp [h]
end B
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Basis -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace B
open Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

private lemma find_trace (x : B K r) :
    ∃ y, algebraMap (Ground r) (Air r) y = ∑ a : Emb K, x a := by
  apply (Air.fixed r _).mpr
  intro g
  rw [map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm (airLoc r g)) _ _
    (fun a => (x.equiv g a).symm)

def trace (r : Row) : B K r →ₗ[Ground r] Ground r where
  toFun x := (find_trace x).choose
  map_add' x y := by
    apply (algebraMap _ (Air r)).injective
    rw [map_add, (find_trace _).choose_spec, (find_trace _).choose_spec, (find_trace _).choose_spec]
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    apply (algebraMap _ (Air r)).injective
    rw [RingHom.id_apply, smul_eq_mul, map_mul, (find_trace _).choose_spec,
      (find_trace _).choose_spec, Finset.mul_sum]
    simp [Algebra.smul_def]

lemma trace_eq (x : B K r) :
    algebraMap _ (Air r) (trace r x) = ∑ a : Emb K, x a := (find_trace x).choose_spec


lemma trace_diag (r : Row) (x : K) :
    trace r (diag r x) = (Algebra.trace ℚ K x : Ground r) := by
  apply (algebraMap _ (Air r)).injective
  rw [trace_eq, map_ratCast]
  simp only [diag_apply, ← map_sum]
  rw [Fintype.sum_equiv Emb.alg _ (fun a => a x) (by intro; rfl),
    ← trace_eq_sum_embeddings, eq_ratCast, map_ratCast]

lemma trace_separates {x : B K r} (h : ∀ y : K, trace r (x * diag r y) = 0) : x = 0 := by
  let i (a : Emb K) : K →* Air r := ((liftAir r).comp a.hom).toMonoidHom
  have hi : Function.Injective i :=
    fun _ _ e => Emb.ext fun z => (liftAir r).injective (DFunLike.congr_fun e z)
  have hz := (linearIndependent_monoidHom K (Air r)).comp i hi
  apply ext; intro a
  rw [zero_apply]
  refine Fintype.linearIndependent_iff.mp hz x.ap ?_ a
  ext z
  have := congrArg (algebraMap _ (Air r)) (h z)
  simpa [trace_eq,i] using this

lemma diag_qsmul (r : Row) (q : ℚ) (x : K) :
    diag r (q • x) = (q : Ground r) • diag r x := by
  apply ext; intro _
  simp [Algebra.smul_def]

section
variable (r : Row) {ι : Type*} [Fintype ι] (b : Basis ι ℚ K)

lemma test_zero {x : B K r} (h : ∀ i, trace r (x * diag r (b i)) = 0) : x = 0 := by
  apply trace_separates
  intro y
  rw [← b.sum_repr y, map_sum]
  simp [diag_qsmul, Finset.mul_sum, h]

private def coords : B K r →ₗ[Ground r] (ι → Ground r) where
  toFun x i := trace r (x * diag r (b.traceDual i))
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp

private lemma coords_diag (i j : ι) :
    coords r b (diag r (b i)) j = if i = j then 1 else 0 := by
  simp [coords, ← map_mul, trace_diag, b.trace_mul_traceDual]
  split <;> simp

private lemma coords_bijective : Function.Bijective (coords r b) := by
  constructor
  · exact (injective_iff_map_eq_zero _).mpr fun x h => test_zero r b.traceDual fun i =>
      congrFun h i
  · intro c
    refine ⟨∑ i, c i • diag r (b i), ?_⟩
    ext
    simp [coords_diag]

def basis : Basis ι (Ground r) (B K r) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective _ (coords_bijective r b))


lemma basis_repr (x : B K r) (i : ι) :
    (basis r b).repr x i = trace r (x * diag r (b.traceDual i)) := by rfl

lemma basis_apply (i : ι) : basis r b i = diag r (b i) := by
  apply (basis r b).repr.injective
  ext j
  rw [Basis.repr_self, Finsupp.single_apply]
  exact (coords_diag r b i j).symm
end

instance : FiniteDimensional (Ground r) (B K r) :=
  Module.Finite.of_basis (basis r (finBasis ℚ K))

instance : FiniteDimensional ℝ (B K none) := instFiniteDimensionalGround (r:=none)
instance {p : Nat.Primes} : FiniteDimensional ℚ_[p] (B K (some p)) :=
  instFiniteDimensionalGround (r:=some p)

instance : ProperSpace (B K r) := FiniteDimensional.proper (Ground r) _

lemma finrank (K : Type) [Field K] [NumberField K] (r : Row) :
    Module.finrank (Ground r) (B K r) = Module.finrank ℚ K := by
  simpa using finrank_eq_card_basis (basis r (finBasis ℚ K))

lemma continuous_trace : Continuous (trace r (K:=K)) :=
  (trace r).continuous_of_finiteDimensional

lemma dense (K : Type) [Field K] [NumberField K] (r : Row) :
    DenseRange (diag r (K:=K)) := by
  let b := finBasis ℚ K
  have h (c : Fin (Module.finrank ℚ K) → Ground r) :
      ∑ i, c i • basis r b i ∈ closure (Set.range (diag r)) := by
    refine DenseRange.induction_on (DenseRange.piMap fun _ => Ground.dense r) c
      (isClosed_closure.preimage (by fun_prop)) ?_
    exact fun a => subset_closure ⟨∑ i, a i • b i, by simp [diag_qsmul, basis_apply, Pi.map]⟩
  intro x
  simpa using h ((basis r b).repr x)
end B
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Spot -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

private def orbitSetoid (K : Type) [Field K] (r : Row) : Setoid (Emb K) where
  r a b := ∃ g, airLoc r g • a = b
  iseqv := {
    refl a := ⟨1, by simp⟩
    symm := by rintro a _ ⟨g,rfl⟩; exact ⟨g⁻¹, by simp⟩
    trans := by rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨h*g, by simp [mul_smul]⟩ }

def Spot (K : Type) [Field K] [NumberField K] (r : Row) : Type :=
  Quotient (orbitSetoid K r)

namespace Spot
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

def of (r : Row) : Emb K → Spot K r := Quotient.mk _
def rep (v : Spot K r) : Emb K := Quotient.out v

@[simp] lemma of_rep (v : Spot K r) : of r v.rep = v := Quotient.out_eq v

lemma of_surjective : Function.Surjective (of r (K:=K)) := fun v => ⟨_, v.of_rep⟩

instance : Fintype (Spot K r) := Fintype.ofSurjective _ of_surjective
instance : Nonempty (Spot K r) := ⟨of r (Classical.arbitrary _)⟩

lemma of_eq {a b : Emb K} : of r a = of r b ↔ ∃ g, airLoc r g • a = b :=
  Quotient.eq

@[simp] lemma of_smul (g : GalAir r) (a : Emb K) : of r (airLoc r g • a) = of r a :=
  (of_eq.mpr ⟨g,rfl⟩).symm

variable (v : Spot K r)

def fiber : Finset (Emb K) := Finset.univ.filter fun a => of r a = v

@[simp] lemma mem_fiber (a : Emb K) : a ∈ v.fiber ↔ of r a = v := by simp [fiber]

def deg : ℕ := v.fiber.card
lemma deg_pos : 0 < v.deg := Finset.card_pos.mpr ⟨v.rep, by simp⟩

lemma sum_deg (K : Type) [Field K] [NumberField K] (r : Row) :
    ∑ v : Spot K r, v.deg = Module.finrank ℚ K := by
  simp only [deg, fiber, Finset.card_filter]
  rw [Finset.sum_comm]; simp [Emb.card]

lemma deg_le : v.deg ≤ Module.finrank ℚ K := by
  rw [← Emb.card]; exact Finset.card_le_univ _

def under (f : K →+* L) (w : Spot L r) : Spot K r := of r (w.rep.comp f)

@[simp] lemma under_of (r : Row) (f : K →+* L) (a : Emb L) :
    (of r a).under f = of r (a.comp f) := by
  obtain ⟨g,h⟩ := of_eq.mp (of_rep (of r a))
  exact of_eq.mpr ⟨g, (Emb.smul_comp _ _ _).symm.trans (congrArg (·.comp f) h)⟩

@[simp] lemma under_id : v.under (RingHom.id _) = v := v.of_rep

lemma under_surjective (f : K →+* L) : Function.Surjective (under (r:=r) f) := by
  rintro v
  obtain ⟨b,h⟩ := v.rep.extend f
  exact ⟨of r b, by rw [under_of,h,of_rep]⟩

lemma under_comp {M : Type} [Field M] [NumberField M] (f : K →+* L) (g : L →+* M)
    (w : Spot M r) : w.under (g.comp f) = (w.under g).under f :=
  (under_of r f (w.rep.comp g)).symm

private def layer : IntermediateField (Ground r) (Air r) :=
  Subalgebra.IsAlgebraic.toIntermediateField (S :=
    ({B.eval r v.rep with commutes' := fun _ => B.algebraMap_apply ..} :
      B K r →ₐ[Ground r] Air r).range) (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)

def F : Type := layer v

instance : NormedField v.F := inferInstanceAs (NormedField (layer v))
instance : NormedAlgebra (Ground r) v.F :=
  inferInstanceAs (NormedAlgebra (Ground r) (layer v))

def embed : v.F →+* Air r := (layer v).val.toRingHom

def read : B K r →+* v.F := (B.eval r v.rep).codRestrict (layer v) (fun x => ⟨x,rfl⟩)

lemma embed_read (x : B K r) : v.embed (v.read x) = x v.rep := by rfl
lemma norm_embed (x : v.F) : ‖v.embed x‖ = ‖x‖ := by rfl

lemma read_surjective : Function.Surjective v.read := by
  intro y
  obtain ⟨x,h⟩ := y.2
  exact ⟨x, Subtype.ext h⟩

lemma embed_isometry : Isometry v.embed :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_embed, ← dist_eq_norm]

lemma embed_algebraMap (c : Ground r) :
    v.embed (algebraMap _ _ c) = algebraMap _ _ c := by rfl

lemma read_algebraMap (c : Ground r) :
    v.read (algebraMap _ _ c) = algebraMap _ _ c :=
  v.embed.injective (by rw [embed_read, embed_algebraMap, B.algebraMap_apply])

instance : CharZero v.F := v.embed.charZero

instance : NontriviallyNormedField v.F where
  non_trivial := by
    obtain ⟨c,h⟩ := NormedField.exists_one_lt_norm (Ground r)
    exact ⟨algebraMap (Ground r) v.F c, by simpa⟩

instance : FiniteDimensional (Ground r) v.F :=
  .of_surjective ({v.read with commutes' := v.read_algebraMap} :
    B K r →ₐ[Ground r] v.F).toLinearMap v.read_surjective

instance : ProperSpace v.F := FiniteDimensional.proper (Ground r) _
instance : MeasurableSpace v.F := borel _
instance : BorelSpace v.F := ⟨rfl⟩

lemma continuous_embed : Continuous v.embed := v.embed_isometry.continuous
lemma continuous_read : Continuous v.read :=
  ({v.read with commutes' := v.read_algebraMap} : B K r →ₐ[Ground r] v.F).toLinearMap.continuous_of_finiteDimensional

variable {p : Nat.Primes}
instance (v : Spot K (some p)) : IsUltrametricDist v.F :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (v.embed x) (v.embed y) (v.embed z)⟩

instance (v : Spot K none) : NormedAlgebra ℝ v.F := instNormedAlgebraGroundF v
instance (v : Spot K (some p)) : NormedAlgebra ℚ_[p] v.F := instNormedAlgebraGroundF v
instance (v : Spot K none) : FiniteDimensional ℝ v.F := instFiniteDimensionalGroundF v
instance (v : Spot K (some p)) : FiniteDimensional ℚ_[p] v.F := instFiniteDimensionalGroundF v

def diag : K →+* v.F := v.read.comp (B.diag r)

@[simp] lemma read_diag (x : K) : v.read (B.diag r x) = v.diag x := by rfl
lemma embed_diag (x : K) : v.embed (v.diag x) = liftAir r (v.rep x) := by
  rw [← read_diag, embed_read, B.diag_apply]

lemma dense : DenseRange v.diag :=
  v.read_surjective.denseRange.comp (B.dense K r) v.continuous_read

variable {v} in
lemma norm_read {a : Emb K} (h : of r a = v) (x : B K r) :
    ‖v.read x‖ = ‖x a‖ := by
  obtain ⟨g, hg⟩ := of_eq.mp ((of_rep v).trans h.symm)
  rw [← norm_embed, embed_read, ← hg, x.equiv, norm_galAir]
end Spot
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Split -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace B

lemma norm_le_spots {x : B K r} {b : ℝ} :
    ‖x‖ ≤ b ↔ ∀ v : Spot K r, ‖v.read x‖ ≤ b :=
  ⟨fun h v => (Spot.norm_read v.of_rep x).le.trans ((norm_apply_le _ _).trans h),
    fun h => norm_le_iff.mpr fun a => (Spot.norm_read (a:=a) rfl x).ge.trans (h _)⟩

lemma ext_spot {x y : B K r} (h : ∀ v : Spot K r, v.read x = v.read y) : x = y := by
  apply sub_eq_zero.mp
  rw [← norm_le_zero_iff, norm_le_spots]
  simp [h]

lemma spot_surjective (z : ∀ v : Spot K r, v.F) :
    ∃ x : B K r, ∀ v, v.read x = z v := by
  choose X hX using fun v => Spot.read_surjective v (z v)
  refine ⟨mk (fun a => X (Spot.of r a) a) (fun g a => ?_), fun v => ?_⟩
  · rw [Spot.of_smul, equiv]
  · apply v.embed.injective
    rw [v.embed_read, ← hX v, v.embed_read, mk_apply, Spot.of_rep]

def split (r : Row) : B K r ≃ₐ[Ground r] (∀ v : Spot K r, v.F) :=
  AlgEquiv.ofBijective
    { toRingHom := RingHom.pi (fun v : Spot K r => v.read)
      commutes' := fun c => funext fun v => v.read_algebraMap c }
    ⟨fun _ _ h => ext_spot (congrFun h),
     fun z => (spot_surjective z).imp fun _ h => funext h⟩

lemma split_apply (x : B K r) (v : Spot K r) : split r x v = v.read x := by rfl

lemma isometry_split : Isometry (split r (K:=K)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact eq_of_forall_ge_iff (fun b => by rw [pi_norm_le_iff_of_nonempty, norm_le_spots]; simp [split_apply])

lemma tendsto_spot {ι : Type*} {l : Filter ι} {f : ι → B K r} {x : B K r} :
    Tendsto f l (𝓝 x) ↔ ∀ v : Spot K r, Tendsto (fun i => v.read (f i)) l (𝓝 (v.read x)) := by
  rw [isometry_split.isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

end B

namespace Spot

variable (v : Spot K r)
def post : v.F →* B K r :=
  (B.split r).symm.toRingEquiv.toMonoidHom.comp (MonoidHom.mulSingle _ v)

def send : v.F →ₙ+* B K r where
  toFun x := (B.split r).symm (Pi.single v x)
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add, map_add]
  map_mul' x y := by rw [Pi.single_mul, map_mul]

private lemma read_post' (x : v.F) (w : Spot K r) :
    w.read (v.post x) = Pi.mulSingle v x w := by
  rw [← B.split_apply]
  exact congrFun ((B.split r).apply_symm_apply _) _

private lemma read_send' (x : v.F) (w : Spot K r) :
    w.read (v.send x) = Pi.single v x w := by
  rw [← B.split_apply]
  exact congrFun ((B.split r).apply_symm_apply _) _

@[simp] lemma read_post (x : v.F) : v.read (v.post x) = x := by simp [read_post']
@[simp] lemma read_send (x : v.F) : v.read (v.send x) = x := by simp [read_send']

variable {v}
lemma read_post_of_ne {w : Spot K r} (h : w ≠ v) (x : v.F) : w.read (v.post x) = 1 := by
  simp [read_post', h]
lemma read_send_of_ne {w : Spot K r} (h : w ≠ v) (x : v.F) : w.read (v.send x) = 0 := by
  simp [read_send', h]

variable (v)

lemma post_eq (x : v.F) : v.post x = v.send x + 1 - v.send 1 := by
  refine B.ext_spot fun w => ?_
  by_cases h : w = v
  · subst w; simp
  · simp [read_post_of_ne h, read_send_of_ne h]

@[simp] lemma norm_send (x : v.F) : ‖v.send x‖ = ‖x‖ := by
  apply eq_of_forall_ge_iff
  intro a
  rw [B.norm_le_spots]
  refine ⟨fun h => by simpa using h v, fun h w => ?_⟩
  by_cases e : w = v
  · subst w; simpa
  · simpa [read_send_of_ne e] using (norm_nonneg _).trans h

lemma send_isometry : Isometry v.send :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, norm_send, ← dist_eq_norm]

lemma continuous_send : Continuous v.send := v.send_isometry.continuous
lemma continuous_post : Continuous v.post := by
  simp_rw [show (v.post : v.F → _) = _ from funext v.post_eq]
  exact (v.continuous_send.add continuous_const).sub continuous_const

variable {v} {w : Spot L r} (f : K →+* L) (h : w.under f = v)
include h

lemma norm_read_map (x : B K r) :
    ‖w.read (B.map r f x)‖ = ‖v.read x‖ := by
  rw [norm_read w.of_rep, B.map_apply]
  have hx : of r (w.rep.comp f) = v := by rw [← under_of, of_rep, h]
  exact (norm_read hx x).symm

private lemma read_map_eq {x y : B K r} (e : v.read x = v.read y) :
    w.read (B.map r f x) = w.read (B.map r f y) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← map_sub, ← map_sub, norm_read_map f h, map_sub, e]
  simp

def map : v.F →+* w.F where
  toFun x := w.read (B.map r f (v.send x))
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_one' := by
    rw [read_map_eq f h (y:=1) (by simp)]
    simp

@[simp] lemma map_read (x : B K r) :
    map f h (v.read x) = w.read (B.map r f x) :=
  read_map_eq f h (v.read_send _)

@[simp] lemma map_diag (x : K) : map f h (v.diag x) = w.diag (f x) := by
  rw [← read_diag, map_read, B.map_diag, read_diag]

@[simp] lemma map_norm (x : v.F) : ‖map f h x‖ = ‖x‖ := by
  exact (norm_read_map f h (v.send x)).trans (by simp)

lemma map_isometry : Isometry (map f h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, map_norm, ← dist_eq_norm]

lemma continuous_map : Continuous (map f h) := (map_isometry f h).continuous


lemma map_algebraMap (c : Ground r) : map f h (algebraMap _ _ c) = algebraMap _ _ c := by
  refine DenseRange.induction_on (Ground.dense r) c
    (isClosed_eq ((continuous_map f h).comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    (fun q => by simp)
end Spot
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Degree -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Spot

variable {v : Spot K r} {a : Emb K}

private lemma exists_hom (h : of r a = v) :
    ∃ i : v.F →ₐ[Ground r] Air r, ∀ x, i (v.read x) = x a := by
  obtain ⟨g,hg⟩ := of_eq.mp (v.of_rep.trans h.symm)
  exact ⟨g.toAlgHom.comp {v.embed with commutes' := v.embed_algebraMap}, fun x =>
    show g (v.embed _) = _ by rw [embed_read, ← x.equiv, hg]⟩

def lift (h : of r a = v) : v.F →ₐ[Ground r] Air r := (exists_hom h).choose

lemma lift_read (h : of r a = v) (x : B K r) :
    lift h (v.read x) = x a := (exists_hom h).choose_spec x
lemma lift_diag (h : of r a = v) (x : K) :
    lift h (v.diag x) = liftAir r (a x) := by rw [← read_diag, lift_read, B.diag_apply]

lemma lift_injective (v : Spot K r) :
    Function.Injective (fun a : v.fiber => lift ((v.mem_fiber _).mp a.property)) :=
  fun _ _ e => Subtype.ext (Emb.ext fun x => (liftAir r).injective (by
    simpa [lift_diag] using DFunLike.congr_fun e (v.diag x)))

variable (v)

lemma finrank : Module.finrank (Ground r) v.F = v.deg := by
  have l (w : Spot K r) : w.deg ≤ Module.finrank (Ground r) w.F := by
    simpa only [Fintype.card_coe, AlgHom.card, deg] using Fintype.card_le_of_injective _ (lift_injective w)
  have e : ∑ w : Spot K r, w.deg = ∑ w : Spot K r, Module.finrank (Ground r) w.F := by
    rw [sum_deg, ← B.finrank K r, (B.split r).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  exact ((Finset.sum_eq_sum_iff_of_le (fun w _ => l w)).mp e v (Finset.mem_univ _)).symm

def ground (h : v.deg = 1) : v.F ≃+* Ground r :=
  (RingEquiv.ofBijective (algebraMap (Ground r) v.F)
    ⟨(algebraMap (Ground r) v.F).injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=Algebra.linearMap (Ground r) v.F) (by rw [Module.finrank_self, v.finrank, h])).mp
        (algebraMap (Ground r) v.F).injective⟩).symm

lemma ground_symm (h : v.deg = 1) (x : Ground r) :
    (v.ground h).symm x = algebraMap _ _ x := by rfl

lemma norm_ground (h : v.deg = 1) (x : v.F) : ‖v.ground h x‖ = ‖x‖ := by
  obtain ⟨x,rfl⟩ := (v.ground h).symm.surjective x
  rw [RingEquiv.apply_symm_apply, ground_symm]; simp

lemma deg_one_iff (a : Emb K) :
    (of r a).deg = 1 ↔ ∀ g, airLoc r g • a = a := by
  rw [deg, Finset.card_eq_one]
  constructor
  · rintro ⟨b,h⟩ g
    have h1 : a = b := Finset.mem_singleton.mp (by rw [← h]; simp)
    exact (Finset.mem_singleton.mp (by rw [← h, mem_fiber, of_smul])).trans h1.symm
  · intro h
    refine ⟨a, ?_⟩
    ext c
    rw [mem_fiber, Finset.mem_singleton]
    constructor
    · intro he
      obtain ⟨g,rfl⟩ := of_eq.mp he.symm
      exact h g
    · rintro rfl; rfl

lemma deg_rat (v : Spot ℚ r) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le) v.deg_pos

instance : Unique (Spot ℚ r) :=
  { default := Classical.arbitrary _
    uniq := by
      intro v
      suffices ∀ w, v = w by exact this _
      intro w
      obtain ⟨a,rfl⟩ := of_surjective v
      obtain ⟨b,rfl⟩ := of_surjective w
      have : a.hom = b.hom := Subsingleton.elim _ _
      rw [show a = b from Emb.ext (DFunLike.congr_fun this)] }

lemma finrank_arch (v : Spot K none) : Module.finrank ℝ v.F = v.deg := v.finrank

section
variable (v : Spot K none)

private def into : v.F →ₐ[ℝ] ℂ := {v.embed with commutes' := v.embed_algebraMap}

lemma arch_cases : v.deg = 1 ∨ v.deg = 2 := by
  have h : v.deg ≤ 2 := by
    simpa [finrank_arch] using
      LinearMap.finrank_le_finrank_of_injective (f:=v.into.toLinearMap) v.into.injective
  have := v.deg_pos
  omega

def real (h : v.deg = 1) : v.F ≃+* ℝ := v.ground h

lemma real_def (h : v.deg = 1) : v.real h = v.ground h := by rfl
@[simp] lemma norm_real (h : v.deg = 1) (x : v.F) : ‖v.real h x‖ = ‖x‖ := v.norm_ground h x

def cplx (h : v.deg = 2) : v.F ≃+* ℂ :=
  RingEquiv.ofBijective v.embed ⟨v.embed.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=v.into.toLinearMap) (by simp [finrank_arch,h])).mp v.into.injective⟩

lemma cplx_apply (h : v.deg = 2) (x : v.F) : v.cplx h x = v.embed x := by rfl

@[simp] lemma norm_cplx (h : v.deg = 2) (x : v.F) : ‖v.cplx h x‖ = ‖x‖ := v.norm_embed x

lemma real_isometry (h : v.deg = 1) : Isometry (v.real h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_real, ← dist_eq_norm]

lemma cplx_isometry (h : v.deg = 2) : Isometry (v.cplx h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_cplx, ← dist_eq_norm]

lemma deg_one_arch (a : Emb K) :
    (of none a).deg = 1 ↔ conjInf • a = a := by
  rw [deg_one_iff]
  refine ⟨fun h => h Complex.conjAe, fun h g => ?_⟩
  rcases galAir_arch g with rfl|rfl
  · simp
  · exact h
end
end Spot

def AllComplex (K : Type) [Field K] [NumberField K] :=
  ∀ v : Spot K none, v.deg = 2

lemma allComplex_iff : AllComplex K ↔ ∀ a : Emb K, conjInf • a ≠ a := by
  constructor
  · intro h a e
    have := (Spot.deg_one_arch a).mpr e
    rw [h] at this
    contradiction
  · intro h v
    refine v.arch_cases.resolve_left ?_
    obtain ⟨a,rfl⟩ := Spot.of_surjective v
    exact mt (Spot.deg_one_arch a).mp (h _)
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Loc -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {F E : Type} [NormedField F] [NormedField E]

lemma iso_symm {e : F ≃+* E} (he : Isometry e) : Isometry e.symm := by
  intro x y
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]


def isoG {e : F ≃+* E} (he : Isometry e) : GL2 F ≃ₜ* GL2 E where
  toFun := GL2.map e
  invFun := GL2.map e.symm
  left_inv x := by apply GL2.ext <;> simp
  right_inv x := by apply GL2.ext <;> simp
  map_mul' := map_mul _
  continuous_toFun := GL2.continuous_map he.continuous
  continuous_invFun := GL2.continuous_map (iso_symm he).continuous

lemma fluct_isoG {e : F ≃+* E} (he : Isometry e) (g : GL2 F) :
    Amp.fluct (isoG he g) = Amp.fluct g := by
  have n (x : F) : ‖e x‖ = ‖x‖ := by simpa using he.dist_eq x 0
  have d (x : F) : ‖e x - 1‖ = ‖x - 1‖ := by rw [← n (x-1), map_sub, map_one]
  change Amp.fluct (GL2.map (e : F →+* E) g) = _
  simp [Amp.fluct, d, n]

lemma rough_isoG {e : F ≃+* E} (he : Isometry e) {A : Amp (GL2 F)} (r : A.Rough id) :
    (A.push (isoG he)).Rough id := by
  let i := isoG he
  obtain ⟨C,hC,K,hK,h⟩ := r.push (map_continuous i)
  refine ⟨C,hC,K,hK,?_⟩
  have hy : Tendsto i.symm (𝓝 1) (𝓝 1) := by simpa using (map_continuous i.symm).tendsto 1
  filter_upwards [hy.eventually h] with g hg
  rw [id_eq, ContinuousMulEquiv.apply_symm_apply, ← fluct_isoG he (i.symm g),
    show isoG he (i.symm g) = g from i.apply_symm_apply g] at hg
  exact hg

end Arch

open Arch
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Spot
variable (v : Spot K none)


def realG (d : v.deg = 1) : GL2 v.F ≃ₜ* GL2 ℝ := isoG (v.real_isometry d)


def cplxG (d : v.deg = 2) : GL2 v.F ≃ₜ* GL2 ℂ := isoG (v.cplx_isometry d)

end Spot

namespace Knob
variable (h : Knob) (v : Spot K none)

def loc : Amp (GL2 v.F) :=
  if d : v.deg = 1 then h.real.push (v.realG d).symm
  else h.complex.push (v.cplxG (v.arch_cases.resolve_left d)).symm

lemma loc_real (d : v.deg = 1) : h.loc v = h.real.push (v.realG d).symm :=
  dite_eq_left d

lemma loc_complex (d : v.deg = 2) : h.loc v = h.complex.push (v.cplxG d).symm :=
  dite_eq_right (by omega)

lemma smooth_loc : (h.loc v).Smooth := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d]; exact h.smooth_real.push_equiv _
  · rw [h.loc_complex _ d]; exact h.smooth_complex.push_equiv _

lemma rough_loc : (h.loc v).Rough id := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d]
    exact rough_isoG (iso_symm (v.real_isometry d)) h.rough_real
  · rw [h.loc_complex _ d]
    exact rough_isoG (iso_symm (v.cplx_isometry d)) h.rough_complex

lemma push_real (d : v.deg = 1) {p : v.F →+* ℝ} (hp : Continuous p) :
    (h.loc v).push (GL2.map p) = h.real := by
  let q := p.comp ((v.real d).symm : ℝ →+* v.F)
  have qc : Continuous q := hp.comp (iso_symm (v.real_isometry d)).continuous
  have qi : q = RingHom.id ℝ := by
    ext x
    exact Rat.denseRange_cast.induction_on x (isClosed_eq qc continuous_id)
      (fun _ ↦ map_ratCast q _)
  rw [h.loc_real _ d, Amp.push_push _ (map_continuous _) (GL2.continuous_map hp)]
  change h.real.push (GL2.map q) = h.real
  rw [qi]; exact Amp.push_id _

lemma push_complex (d : v.deg = 2) {p : v.F →+* ℂ} (hp : Continuous p) :
    (h.loc v).push (GL2.map p) = h.complex := by
  let q := p.comp ((v.cplx d).symm : ℂ →+* v.F)
  have qc : Continuous q := hp.comp (iso_symm (v.cplx_isometry d)).continuous
  rw [h.loc_complex _ d, Amp.push_push _ (map_continuous _) (GL2.continuous_map hp)]
  change h.complex.push (GL2.map q) = h.complex
  rcases Complex.ringHom_eq_id_or_conj_of_continuous qc with e|e
  · rw [e]; exact Amp.push_id _
  · rw [e]; exact h.push_conjG


lemma push_loc (w : Spot L none) {p : v.F →+* w.F} (hp : Continuous p)
    (e : v.deg = w.deg) : (h.loc v).push (GL2.map p) = h.loc w := by
  rcases w.arch_cases with d|d
  · apply Amp.push_injective (map_continuous (w.realG d)) (w.realG d).injective
    rw [Amp.push_push _ (GL2.continuous_map hp) (map_continuous _)]
    let q : w.F →+* ℝ := w.real d
    have qc : Continuous q := (w.real_isometry d).continuous
    exact (h.push_real v (e.trans d) (p := q.comp p) (qc.comp hp)).trans (h.push_real w d qc).symm
  · apply Amp.push_injective (map_continuous (w.cplxG d)) (w.cplxG d).injective
    rw [Amp.push_push _ (GL2.continuous_map hp) (map_continuous _)]
    let q : w.F →+* ℂ := w.cplx d
    have qc : Continuous q := (w.cplx_isometry d).continuous
    exact (h.push_complex v (e.trans d) (p := q.comp p) (qc.comp hp)).trans (h.push_complex w d qc).symm

end Knob
namespace Arch


lemma real_power (n : ℕ) (hn : n ≠ 0) (x : ℝˣ) (hx : 0 < (x:ℝ)) : ∃ y, y^n = x := by
  refine ⟨Arch.ray ℝ (Real.log x / n), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Arch.val_real_ray, ← Real.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn), Real.exp_log hx]

lemma complex_power (n : ℕ) (hn : n ≠ 0) (x : ℂˣ) : ∃ y, y^n = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x:ℂ) (Nat.pos_of_ne_zero hn)
  have hy' : y ≠ 0 := by rintro rfl; rw [zero_pow hn] at hy; exact x.ne_zero hy.symm
  exact ⟨Units.mk0 y hy', Units.ext (by simpa)⟩

end Arch
namespace Knob
variable (h : Knob) (v : Spot K none)

lemma within_power (n : ℕ) (hn : n ≠ 0) :
    (h.loc v).Within {g | ∃ x, x^n = det g} := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d]
    refine (h.within_real.push _).mono ?_
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨x,hx⟩ := real_power n hn _ (pos_real.mp hg)
    let e : ℝ →+* v.F := (v.real d).symm
    refine ⟨Units.map e.toMonoidHom x, ?_⟩
    rw [← map_pow, hx]; exact (det_map g e).symm
  · apply (Amp.within_univ _).mono
    intro g _
    obtain ⟨x,hx⟩ := complex_power n hn (Units.map (v.cplx d).toMonoidHom (det g))
    refine ⟨Units.map (v.cplx d).symm.toMonoidHom x, ?_⟩
    rw [← map_pow, hx]
    ext; exact (v.cplx d).symm_apply_apply _

end Knob
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Abel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {𝕜 : Type} [RCLike 𝕜]

lemma continuous_tri_comp {X : Type*} [TopologicalSpace X]
    {z t : X → ℝ} {u : X → 𝕜} (hz : Continuous z) (ht : Continuous t) (hu : Continuous u) :
    Continuous fun x ↦ tri (z x) (t x) (u x) := by
  unfold tri
  exact ((continuous_scalar.comp (ray_continuous.comp (hz.sub (ht.div_const _)))).mul
    (continuous_diagA.comp (ray_continuous.comp ht))).mul (continuous_upper.comp hu)

lemma closed_tri (z t : ℝ) : IsClosedEmbedding (tri z t (𝕜 := 𝕜)) :=
  Function.LeftInverse.isClosedEmbedding
    (fun u ↦ congrArg Prod.snd (coords_tri z t u))
    continuous_coords.snd (continuous_const.mul GL2.continuous_upper)

variable [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

lemma pair_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : 𝕜 → F} (hf : Integrable f) :
    (∫ u, f u) = ∫ u, (2:ℂ)⁻¹ • (f u + f (-u)) := by
  rw [integral_smul, integral_add hf hf.comp_neg, integral_neg_eq_self,
    ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

lemma ray_change (x : ℝ) (f : 𝕜 → ℂ) :
    (∫ u, f u) = (Real.exp x : ℂ) * ∫ u, f ((ray 𝕜 x : 𝕜) * u) := by
  simp only [val_ray, ← Algebra.smul_def]
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := (Real.exp_pos _).le),
    ← Real.exp_nat_mul, ← dim, mul_div_cancel₀ _ (dim_pos 𝕜).ne',
    Complex.real_smul, Complex.ofReal_inv]
  field_simp


def braid (h : Knob) (t : ℝ) : ℂ := (h.curve t : ℂ) * Real.exp (-(t/2))

namespace Shade

variable (s : Shade 𝕜) (h : Knob)

lemma tri_integral (z t : ℝ) :
    (∫ u, s.kernel h (tri z t u)) = (h.curve z : ℂ) * braid h t := by
  have hint : Integrable (fun u ↦ s.kernel h (tri z t u)) :=
    ((s.kernel_cont h).comp (continuous_const.mul GL2.continuous_upper)).integrable_of_hasCompactSupport
      ((s.kernel_compact h).comp_isClosedEmbedding (closed_tri z t))
  rw [pair_neg hint, ray_change (-(t/2)), braid, ← s.abel h t, shell,
    Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  simp only [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  let x := (ray 𝕜 (-(t/2)) : 𝕜) * u
  have e : radial (tri z t (-x)) = radial (tri z t x) := by simp [radial_tri]
  simp only [kernel, recipe, depth_tri]
  rw [e, radial_tri_ray,
    smul_eq_mul, ← s.pair z t x]
  ring

variable [Components 𝕜]


def showAt (f : GL2 𝕜 → ℂ) : ℂ :=
  ∫ k : rots 𝕜, ∫ z, ∫ t, ∫ u,
    s.kernel h (tri z t u * (k:GL2 𝕜)⁻¹) * f (tri z t u * (k:GL2 𝕜)⁻¹)
    ∂volume ∂volume ∂volume ∂kVol


lemma abel_test {f : GL2 𝕜 → ℂ} (p : rots 𝕜 → ℝ → ℝ → ℂ)
    (hp : ∀ (k : rots 𝕜) z t u, s.χ k * f (tri z t u * (k:GL2 𝕜)⁻¹) = p k z t) :
    s.showAt h f =
      ∫ k, ∫ z, (h.curve z : ℂ) * ∫ t, braid h t * p k z t
      ∂volume ∂volume ∂kVol := by
  unfold showAt
  refine integral_congr_ae (.of_forall fun k ↦ integral_congr_ae (.of_forall fun z ↦ ?_))
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← s.tri_integral, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [s.kernel_right, ← hp k z t u]; ring)

lemma abel_line {f : GL2 𝕜 → ℂ} (p : ℝ → ℝ → ℂ)
    (hp : ∀ (k : rots 𝕜) z t u, f (tri z t u * (k:GL2 𝕜)) = p z t * s.χ k) :
    s.showAt h f = ∫ z, (h.curve z : ℂ) * ∫ t, braid h t * p z t := by
  rw [s.abel_test h (fun _ ↦ p), integral_const]
  · simp
  intro k z t u
  change s.χ k * f (_ * (k⁻¹ : rots 𝕜).val) = _
  rw [hp, s.χ_inv]
  have := s.χ_ne k
  field_simp

lemma show_fixed {f : GL2 𝕜 → ℂ} (c : ℂ)
    (hp : ∀ (k : rots 𝕜) z t u,
      f (tri z t u * (k:GL2 𝕜)) = (Real.exp (t/2) : ℂ) * c * s.χ k) :
    s.showAt h f = c := by
  rw [s.abel_line h (fun _ t ↦ (Real.exp (t/2) : ℂ) * c) hp]
  have e (t : ℝ) : braid h t * ((Real.exp (t/2) : ℂ) * c) = (h.curve t : ℂ) * c := by
    rw [braid, Real.exp_neg, Complex.ofReal_inv]
    have : (Real.exp (t/2) : ℂ) ≠ 0 := by simp
    field_simp
  simp only [e, integral_mul_const, integral_complex_ofReal, h.curve_one, Complex.ofReal_one,
    one_mul]

end Shade

def Shifted (h' h : Knob) (x : ℝ) : Prop :=
  ∀ t, h'.curve t = (h.curve (t+x) + h.curve (t-x)) / 2

def fee (x : ℝ) : ℂ := Real.exp (-(x/2))

lemma fee_zero : fee 0 = 1 := by simp [fee]

lemma fee_add (x y : ℝ) : fee (x+y) = fee x * fee y := by
  simp [fee, add_div, Real.exp_add, mul_comm]

lemma Shifted.curve {h' h : Knob} {x : ℝ} (sh : Shifted h' h x) {p : ℝ → ℂ}
    (hp : Continuous p) :
    (∫ t, (h'.curve t : ℂ) * p t) =
      ∫ t, (h.curve t : ℂ) * ((p (x+t) + p (-x+t)) / 2) := by
  let f (y t : ℝ) := (h.curve t : ℂ) * p (y+t)
  have i (y) : Integrable (f y) :=
    ((Complex.continuous_ofReal.comp h.curve_smooth.continuous).mul
      (hp.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        (h.curve_compact.comp_left Complex.ofReal_zero).mul_right
  calc
    _ = ∫ t, (f x (t + -x) + f (-x) (t+x)) / 2 := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [f]
      rw [show x+(t + -x)=t by ring, show -x+(t+x)=t by ring, sh t, sub_eq_add_neg]
      push_cast; ring
    _ = ∫ t, (f x t + f (-x) t) / 2 := by
      rw [integral_div, integral_add ((i _).comp_add_right _) ((i _).comp_add_right _),
        integral_add_right_eq_self, integral_add_right_eq_self, integral_div,
        integral_add (i _) (i _)]
    _ = _ := integral_congr_ae (.of_forall fun t ↦ by dsimp only [f]; ring)

namespace Shade

variable [Components 𝕜]

lemma parabolic (s : Shade 𝕜) (h : Knob) {f : GL2 𝕜 → ℂ}
    (p : rots 𝕜 → ℝ → ℂ)
    (hp : ∀ (k : rots 𝕜) z t u, f (tri z t u * (k:GL2 𝕜)⁻¹) = p k t) :
    s.showAt h f = ∫ k, ∫ t, (h.curve t : ℂ) * (fee t * (s.χ k * p k t)) ∂volume ∂kVol := by
  rw [s.abel_test h (fun k _ t ↦ s.χ k * p k t) (fun k z t u ↦ by rw [hp])]
  simp only [braid, fee, mul_assoc, integral_mul_const,
    integral_complex_ofReal, h.curve_one, Complex.ofReal_one, one_mul]

lemma show_shift (s : Shade 𝕜) {h' h : Knob} {x : ℝ} (sh : Shifted h' h x)
    {f : GL2 𝕜 → ℂ} (hf : Continuous f)
    (hp : ∀ g z t u, f (tri z t u * g) = f (tri 0 t 0 * g)) :
    s.showAt h' f = s.showAt h (fun g ↦
      (fee x * f (diagA (ray 𝕜 x) * g) + fee (-x) * f (diagA (ray 𝕜 (-x)) * g)) / 2) := by
  let p (k : rots 𝕜) (t : ℝ) := f (tri 0 t 0 * (k:GL2 𝕜)⁻¹)
  rw [s.parabolic h' p (fun k z t u ↦ hp _ z t u),
    s.parabolic h (fun k t ↦ (fee x * p k (x+t) + fee (-x) * p k (-x+t)) / 2)]
  · refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [sh.curve (p := fun t ↦ fee t * (s.χ k * p k t))
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).mul
        (continuous_const.mul (hf.comp ((tri_continuous.comp (((continuous_const (y := (0 : ℝ))).prodMk continuous_id).prodMk (continuous_const (y := (0 : 𝕜))))).mul continuous_const))))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [fee_add, fee_add]; ring
  · intro k z t u
    simp only [← mul_assoc, diagA_mul_tri]
    rw [hp, hp _ (z + -x/2)]

end Shade
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Chorus -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]

open Amp

section

variable [Components 𝕜] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant]

omit [MeasureSpace 𝕜] [Components 𝕜] in
lemma haar_snap :
    (Measure.haar (G := GL2 𝕜)).map snap = Measure.haar := by
  conv_lhs => rw [← Measure.map_inv_eq_self Measure.haar,
    Measure.map_map snap_continuous.measurable (by fun_prop)]
  apply haar_map_involution _ (snap_continuous.comp continuous_inv)
  · intro g
    simp only [Function.comp_apply, snap_inv, inv_inv]
    exact snap_involutive _
  · intro g h
    simp only [Function.comp_apply, mul_inv_rev, snap_mul]

omit [MeasureSpace 𝕜] [Components 𝕜] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant] in
lemma snap_mul_amp (A B : Amp (GL2 𝕜)) :
    (A * B).push snap = B.push snap * A.push snap := by
  have c := snap_continuous (𝕜 := 𝕜)
  apply Amp.ext; intro f hf
  have hfc : Continuous (fun x => f (snap x)) := hf.comp c
  have hfc2 : Continuous (fun p : GL2 𝕜 × GL2 𝕜 => f (snap (p.1 * p.2))) := hfc.comp continuous_mul
  rw [push_apply _ c hf, Amp.mul_apply _ _ hfc, Amp.mul_apply _ _ hf,
    A.swap B hfc2, push_apply _ c ((A.push snap).continuous (hf.comp continuous_mul))]
  refine congrArg _ (funext fun y ↦ ?_)
  rw [push_apply _ c (show Continuous (fun x => f (snap y * x)) from hf.comp (continuous_const.mul continuous_id))]
  simp only [snap_mul]

namespace Shade
variable (s : Shade 𝕜) (h : Knob)

lemma snap_amp {A : Amp (GL2 𝕜)} (smooth : A.Smooth) (withinPos : A.Within (pos 𝕜))
    (l : ∀ k : rots 𝕜, point (k:GL2 𝕜) * A = s.χ k • A)
    (r : ∀ k : rots 𝕜, A * point (k:GL2 𝕜) = s.χ k • A) :
    A.push snap = A := by
  obtain ⟨φ,d⟩ := smooth
  have z (g : GL2 𝕜) (hg : g ∉ pos 𝕜) : φ g = 0 := by
    by_contra hn
    exact hg (d.support_subset withinPos Components.clopen_pos.1 hn)
  have e (g : GL2 𝕜) : φ (snap g) = φ g := by
    by_cases hg : g ∈ pos 𝕜
    · refine s.snap_eq ?_ ?_ hg
      · intro k x
        have e := d.point_mul k
        rw [l k] at e
        exact congrFun (e.unique (d.smul _)) x
      · intro k x
        have e := d.mul_point k
        rw [r k] at e
        exact congrFun (e.unique (d.smul _)) x
    · have : snap g ∉ pos 𝕜 := fun hn ↦ hg (snap_pos hn)
      rw [z g hg, z _ this]
  have o := d.push_map snap_continuous d.cont d.compact e
  rw [haar_snap] at o
  exact o.eq d

lemma star_out : star (s.out h) = s.out h := by
  have d := s.density h
  apply d.star.eq
  simpa [s.kernel_inv] using d

lemma out_point (k : rots 𝕜) :
    s.out h * point (k:GL2 𝕜) = s.χ k • s.out h := by
  have e := congrArg star (s.point_out h k⁻¹)
  simpa [star_smul, s.star_out, s.conj_χ, s.χ_inv] using e

lemma snap_out : (s.out h).push snap = s.out h :=
  s.snap_amp (s.density h).smooth (s.within h) (s.point_out h) (s.out_point h)

lemma commute (h' : Knob) : Commute (s.out h) (s.out h') := by
  have w : (s.out h * s.out h').Within (pos 𝕜) :=
    ((s.within h).mul (s.within h')).mono (by
      rintro _ ⟨a,ha,b,hb,rfl⟩; exact (pos 𝕜).mul_mem ha hb)
  unfold Commute SemiconjBy
  rw [← s.snap_amp ((s.density h').smooth.mul_left (s.out h)) w]
  · rw [snap_mul_amp, s.snap_out, s.snap_out]
  · intro k; rw [← mul_assoc, s.point_out, smul_mul_assoc]
  · intro k; rw [mul_assoc, s.out_point, mul_smul_comm]

lemma orthogonal (s' : Shade 𝕜) (h' : Knob) {k} (e : s.χ k ≠ s'.χ k) :
    s.out h * s'.out h' = 0 := by
  by_contra hn
  have b := mul_assoc (s.out h) (point (k:GL2 𝕜)) (s'.out h')
  rw [s.out_point, s'.point_out, smul_mul_assoc, mul_smul_comm] at b
  exact e (smul_left_injective ℂ hn b)

lemma orthogonal_apply {k : rots 𝕜} {c : ℂ} {f : GL2 𝕜 → ℂ} (hf : Continuous f)
    (hc : ∀ g, f (g*(k:GL2 𝕜)) = c * f g) (e : s.χ k ≠ c) :
    s.out h f = 0 := by
  have b := mul_point_apply (s.out h) (k:GL2 𝕜) hf
  rw [s.out_point, Amp.smul_apply, funext hc, eval_left _ _ hf] at b
  by_contra hn
  exact e (mul_right_cancel₀ hn b)

omit [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant] in
lemma act_rotate (k : rots 𝕜) {f : GL2 𝕜 → ℂ} (hf : Continuous f) (g : GL2 𝕜) :
    (s.out h).act f (g*k) = s.χ k * (s.out h).act f g := by
  rw [← point_act _ ((s.out h).continuous_act hf), ← mul_act _ _ hf, s.point_out]
  rfl

variable [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

lemma eval {f : GL2 𝕜 → ℂ} (hf : Continuous f) :
    s.out h f = s.showAt h f := by
  have nz : (iwaFactor (𝕜 := 𝕜) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr iwa.1.ne'
  rw [(s.density h).eval hf]
  simp only [mul_assoc]
  rw [integral_const_mul, iwa.2 (fun x ↦ s.kernel h x * f x) ((s.kernel_cont h).mul hf) (s.kernel_compact h).mul_right,
    inv_mul_cancel_left₀ nz]
  · rfl
  · exact fun g hg ↦ by rw [s.kernel_zero h hg, zero_mul]

lemma act_fixed {f : GL2 𝕜 → ℂ} (hf : Continuous f)
    (hp : ∀ (k : rots 𝕜) z t u,
      f (tri z t u * (k:GL2 𝕜)) = (Real.exp (t/2) : ℂ) * s.χ k)
    {g : GL2 𝕜} (hg : g ∈ pos 𝕜) :
    (s.out h).act f g = f g := by
  obtain ⟨z,t,u,l,hl,rfl⟩ := exists_tri_rots hg
  have b : (s.out h).act f (tri z t u) = Real.exp (t/2) := by
    rw [act, s.eval h (by fun_prop)]
    refine s.show_fixed h _ ?_
    intro k z' t' u'
    rw [← mul_assoc, tri_mul, hp, add_div, Real.exp_add, Complex.ofReal_mul]
    ring
  let k : rots 𝕜 := ⟨l,hl⟩
  change (s.out h).act f (_ * k) = f (_ * (k:GL2 𝕜))
  rw [s.act_rotate h k hf, b, hp, mul_comm]

end Shade
end
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Pivot -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.GL

open XL.Auto GL2
variable {R : Type*} [CommRing R]


class Pivot (R : Type*) [CommRing R] : Prop where
  clear : ∀ g : GL2 R, ∃ x y : R, (g * (upper x * lower y)).c = 0

lemma clear_iff (g : GL2 R) (x y : R) :
    (g * (upper x * lower y)).c = 0 ↔ g.c + (g.c*x+g.d)*y = 0 := by
  rw [← mul_assoc]; simp

instance fieldPivot (F : Type*) [Field F] : Pivot F where
  clear g := by
    by_cases h : g.d = 0
    · exact ⟨1,-1, by rw [clear_iff, h]; ring⟩
    exact ⟨0,-g.c/g.d, by rw [clear_iff, mul_zero, zero_add, mul_div_cancel₀ _ h]; ring⟩

lemma triangular {g : GL2 R} (h : g.c = 0) :
    ∃ t u z, g = scalar z * upper t * diagA u := by
  have hu := g.unit
  rw [h, mul_zero, sub_zero, IsUnit.mul_iff] at hu
  let v := hu.1.unit
  let z := hu.2.unit
  refine ⟨↑(z⁻¹)*g.b,z⁻¹*v,z,?_⟩
  apply GL2.ext <;> simp [h, ← mul_assoc, -map_mul] <;> rfl

lemma pivot_factor [Pivot R] (g : GL2 R) :
    ∃ z t u y x, g = scalar z * upper t * diagA u * lower y * upper x := by
  obtain ⟨x,y,h⟩ := Pivot.clear g
  obtain ⟨t,u,z,e⟩ := triangular h
  exact ⟨z,t,u,-y,-x,by rw [← e, lower_neg, upper_neg, ← mul_assoc g]; simp⟩

lemma turn_factor : (turn : GL2 R) = upper (-1) * lower 1 * upper (-1) := by
  apply GL2.ext <;> simp

lemma turn_four : (turn : GL2 R) * turn * turn * turn = 1 := by apply GL2.ext <;> simp

lemma lower_factor (x : R) :
    lower x = turn * upper (-x) * (turn * turn * turn) := by
  apply GL2.ext <;> simp

lemma diagD_factor (z : Rˣ) :
    diagD z = turn * diagA z * (turn * turn * turn) := by
  apply GL2.ext <;> simp

lemma induct [Pivot R] {P : GL2 R → Prop}
    (diag : ∀ z, P (diagA z)) (unip : ∀ x, P (upper x)) (s : P turn)
    (mul : ∀ g h, P g → P h → P (g*h))
    (g : GL2 R) : P g := by
  obtain ⟨z,t,u,y,x,rfl⟩ := pivot_factor g
  rw [lower_factor, ← diagA_mul_diagD, diagD_factor]
  repeat first | apply mul | exact s | apply diag | apply unip

end OAI.NumberTheory.RankCircuits.LT.GL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Unimodular -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

open MeasureTheory
open scoped NNReal
variable {R : Type*} [CommRing R]

lemma GL.trivial_nnreal [GL.Pivot R]
    (f : GL2 R →* ℝ≥0) (e : ∀ z, f (scalar z) = 1) (g : GL2 R) : f g = 1 := by
  have one (a : ℝ≥0) (h : a*a = 1) : a = 1 := by simpa [← sq] using h
  have t : f turn = 1 := one _ (by
    rw [← map_mul, show (turn : GL2 R) * turn = scalar (-1) by apply GL2.ext <;> simp, e])
  have d (z : Rˣ) : f (diagA z) = 1 := by
    apply one
    have := e z
    rw [← diagA_mul_diagD, diagD_factor] at this
    simpa [t] using this
  refine GL.induct (P := fun g => f g = 1) d (fun x => ?_) t (by intro a b ha hb; rw [map_mul, ha, hb, one_mul]) g
  let h := upper x * diagA (-1)
  have hh : h * h = 1 := by apply GL2.ext <;> simp [h]
  have : f h = 1 := one _ (by rw [← map_mul, hh, map_one])
  simpa [h, d] using this

variable [GL.Pivot R] [TopologicalSpace R] [IsTopologicalRing R]
variable [T2Space R] [LocallyCompactSpace R]

lemma GL.modular_eq_one (g : GL2 R) : Measure.modularCharacterFun g = 1 := by
  refine GL.trivial_nnreal Measure.modularCharacter (fun z => ?_) g
  change Measure.modularCharacterFun _ = _
  rw [Measure.modularCharacterFun_eq_haarScalarFactor Measure.haar]
  refine Eq.trans ?_ (Measure.haarScalarFactor_self (Measure.haar (G := GL2 R)))
  congr 1
  rw [show (fun x => x * scalar z) = (scalar z * ·) from
      funext fun x => (scalar_commute x z).eq.symm,
    map_mul_left_eq_self]

scoped instance glRight [SecondCountableTopology R]
    (μ : Measure (GL2 R)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [μ.map_right_mul_eq_modularCharacterFun_smul, GL.modular_eq_one, one_smul]

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Theatre -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

open Arch Amp

namespace Knob
variable (h : Knob)

lemma star_real : star h.real = h.real := by
  rw [real,star_add, day.star_out, night.star_out]

lemma star_complex : star h.complex = h.complex := sphere.star_out _

lemma commute_complex (h' : Knob) : Commute h.complex h'.complex := sphere.commute _ _

lemma commute_cross (h' : Knob) : Commute (day.out h) (night.out h') := by
  have e : day.χ minus ≠ night.χ minus := by rw [day_χ, night_minus]; norm_num
  exact (day.orthogonal _ _ _ e).trans (night.orthogonal _ _ _ e.symm).symm

lemma commute_real (h' : Knob) : Commute h.real h'.real :=
  ((day.commute h h').add_right (h.commute_cross h')).add_left
    ((h'.commute_cross h).symm.add_right (night.commute _ _))

lemma complex_act_rotate {f : GL2 ℂ → ℂ} (hf : Continuous f)
    (g : GL2 ℂ) {k : GL2 ℂ} (hk : k ∈ orth ℂ) :
    h.complex.act f (g*k) = h.complex.act f g := by
  simpa [complex] using sphere.act_rotate h ⟨k,hk,mem_pos_complex _⟩ hf g

lemma real_eval_even {f : GL2 ℝ → ℂ} (hf : Continuous f)
    (he : ∀ g, f (g * scalar (-1)) = f g) :
    h.real f = day.out h f := by
  rw [real, Amp.add_apply, night.orthogonal_apply h (k := minus) (c := 1) hf, add_zero]
  · simpa [minus_coe]
  · rw [night_minus]; norm_num

lemma real_eval_odd {f : GL2 ℝ → ℂ} (hf : Continuous f)
    (he : ∀ g, f (g * scalar (-1)) = -f g) :
    h.real f = night.out h f := by
  rw [real, Amp.add_apply, day.orthogonal_apply h (k := minus) (c := -1) hf, zero_add]
  · simpa [minus_coe]
  · rw [day_χ]; norm_num

end Knob

namespace Arch


def globe (g : GL2 ℂ) : ℂ := ((‖(det g : ℂ)‖ / rowSize g : ℝ) : ℂ)

lemma continuous_globe : Continuous globe :=
  Complex.continuous_ofReal.comp <| Continuous.div (Units.continuous_val.comp GL2.continuous_det).norm
    ((GL2.continuous_c.norm.pow 2).add (GL2.continuous_d.norm.pow 2)) (fun g ↦ (rowSize_pos g).ne')

lemma globe_tri (z t : ℝ) (u : ℂ) {k : GL2 ℂ} (hk : k ∈ orth ℂ) :
    globe (tri z t u * k) = Real.exp (t/2) := by
  rw [globe, rowSize_mul_orth _ hk, rowSize_tri, map_mul, tri_det, Units.val_mul, norm_mul,
    orth_det hk, mul_one, norm_ray, dim_complex, ← Real.exp_sub]
  ring_nf

end Arch

lemma Knob.globe_fixed (h : Knob) : h.complex.act globe = globe :=
  funext fun _ ↦ sphere.act_fixed h continuous_globe
    (fun k _ _ _ ↦ by rw [globe_tri _ _ _ k.2.1, sphere_χ, mul_one]) (mem_pos_complex _)

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Coordinates -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.GL

open Filter Topology
open XL.Auto GL2
variable {R : Type*} [CommRing R]


def invdet (x : GL2 R) : R := ((det x)⁻¹ : Rˣ)

lemma invdet_eq (x : GL2 R) : invdet x = ↑((det x)⁻¹ : Rˣ) := rfl

lemma det_invdet (x : GL2 R) : (x.a * x.d - x.b * x.c) * invdet x = 1 :=
  Units.mul_inv (det x)

@[simp] lemma invdet_mul (x y : GL2 R) : invdet (x*y) = invdet x * invdet y := by
  simp [invdet, mul_comm]

@[simp] lemma invdet_one : invdet (1 : GL2 R) = 1 := by simp [invdet]
@[simp] lemma invdet_inv (x : GL2 R) : invdet x⁻¹ = det x := by simp [invdet]

@[simp] lemma invdet_map {S : Type*} [CommRing S] (f : R →+* S) (x : GL2 R) :
    invdet (GL2.map f x) = f (invdet x) := by
  simp [invdet, ← map_inv]

def coords (x : GL2 R) := (x.a,x.b,x.c,x.d,invdet x)

lemma exists_coords (a b c d i : R) (h : (a*d-b*c)*i = 1) :
    ∃ x, coords x = (a,b,c,d,i) := by
  let x : GL2 R := ⟨a,b,c,d,⟨⟨_,i,h,(mul_comm ..).trans h⟩,rfl⟩⟩
  have : invdet x = i := Units.inv_eq_of_mul_eq_one_right h
  exact ⟨x,by rw [coords, this]⟩

lemma range_coords :
    Set.range (coords (R := R)) =
    {z | (z.1*z.2.2.2.1-z.2.1*z.2.2.1)*z.2.2.2.2 = 1} := by
  ext ⟨a,b,c,d,i⟩
  refine ⟨?_, exists_coords a b c d i⟩
  rintro ⟨x,h⟩
  rw [← h]
  exact det_invdet x

lemma injective_coords : Function.Injective (coords (R := R)) := by
  intro x y e
  simp only [coords, Prod.mk.injEq] at e
  exact GL2.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1

variable [TopologicalSpace R] [IsTopologicalRing R]

lemma continuous_invdet : Continuous (invdet (R := R)) :=
  Units.continuous_val.comp continuous_det.inv

lemma continuous_coords : Continuous (coords (R := R)) :=
  continuous_a.prodMk (continuous_b.prodMk (continuous_c.prodMk (continuous_d.prodMk continuous_invdet)))

lemma embedding_coords : IsEmbedding (coords (R := R)) := by
  let f := coords (R := R)
  let g := Set.rangeFactorization f
  let v : Set.range f → GL2 R := fun z => z.property.choose
  have w (z : Set.range f) : f (v z) = z := z.property.choose_spec
  have wv : Continuous (fun z => coords (v z)) := by
    simp_rw [show coords = f from rfl, w]
    fun_prop
  simp only [coords, continuous_prodMk] at wv
  obtain ⟨a,b,c,d,i⟩ := wv
  have cv : Continuous v := by
    apply continuous_of_entries a b c d <;> simp only [inv_a, inv_b, inv_c, inv_d, ← invdet_eq]
    · exact i.mul d
    · exact i.mul b.neg
    · exact i.mul c.neg
    · exact i.mul a
  have : IsEmbedding g := .of_leftInverse (fun x => injective_coords (w (g x))) cv
    (continuous_coords.subtype_mk _)
  exact IsEmbedding.subtypeVal.comp this

lemma closedEmbedding_coords [T2Space R] : IsClosedEmbedding (coords (R := R)) := by
  refine ⟨embedding_coords, ?_⟩
  rw [range_coords]
  exact isClosed_eq (by fun_prop) continuous_const

lemma tendsto {ι : Type*} {l : Filter ι} {f : ι → GL2 R} {x : GL2 R} :
    Tendsto f l (𝓝 x) ↔
    Tendsto (fun i => (f i).a) l (𝓝 x.a) ∧
    Tendsto (fun i => (f i).b) l (𝓝 x.b) ∧
    Tendsto (fun i => (f i).c) l (𝓝 x.c) ∧
    Tendsto (fun i => (f i).d) l (𝓝 x.d) ∧
    Tendsto (fun i => invdet (f i)) l (𝓝 (invdet x)) := by
  rw [embedding_coords.tendsto_nhds_iff]
  simp only [Function.comp_def, coords, nhds_prod_eq, tendsto_prod_iff']

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] {f : R →+* S}

omit [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S] [IsTopologicalRing S] in
lemma coords_comp_map :
    coords ∘ GL2.map f = Prod.map f (Prod.map f (Prod.map f (Prod.map f f))) ∘ coords := by
  ext; all_goals simp [coords]

lemma embedding_map (h : IsEmbedding f) : IsEmbedding (GL2.map f) := by
  apply IsEmbedding.of_comp (GL2.continuous_map h.continuous) continuous_coords
  rw [coords_comp_map]
  exact (h.prodMap (h.prodMap (h.prodMap (h.prodMap h)))).comp embedding_coords

lemma closedEmbedding_map [T2Space R] (h : IsClosedEmbedding f) :
    IsClosedEmbedding (GL2.map f) := by
  apply IsClosedEmbedding.of_comp embedding_coords
  rw [coords_comp_map]
  exact (h.prodMap (h.prodMap (h.prodMap (h.prodMap h)))).comp closedEmbedding_coords

end OAI.NumberTheory.RankCircuits.LT.GL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Integral -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.GL

open Filter Topology
open XL.Auto GL2
variable {R : Type*} [CommRing R]

def integral (s : Subring R) : Subgroup (GL2 R) where
  carrier := {x | x.a ∈ s ∧ x.b ∈ s ∧ x.c ∈ s ∧ x.d ∈ s ∧ invdet x ∈ s}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨a,b,c,d,i⟩ ⟨e,f,g,h,j⟩
    simp only [Set.mem_ofPred_eq, mul_a, mul_b, mul_c, mul_d, invdet_mul]
    exact ⟨add_mem (mul_mem a e) (mul_mem b g), add_mem (mul_mem a f) (mul_mem b h),
/- -/ add_mem (mul_mem c e) (mul_mem d g), add_mem (mul_mem c f) (mul_mem d h),
      mul_mem i j⟩
  inv_mem' := by
    rintro x ⟨a,b,c,d,i⟩
    simp only [Set.mem_ofPred_eq, inv_a, inv_b, inv_c, inv_d, invdet_inv,
      ← invdet_eq, val_det]
    exact ⟨mul_mem i d, mul_mem i (neg_mem b), mul_mem i (neg_mem c), mul_mem i a,
      sub_mem (mul_mem a d) (mul_mem b c)⟩

lemma mem_integral {s : Subring R} {x : GL2 R} :
    x ∈ integral s ↔ x.a ∈ s ∧ x.b ∈ s ∧ x.c ∈ s ∧ x.d ∈ s ∧ invdet x ∈ s := Iff.rfl

lemma det_mem {s : Subring R} {x : GL2 R} (h : x ∈ integral s) : (det x : R) ∈ s :=
  invdet_inv x ▸ (mem_integral.mp ((integral s).inv_mem h)).2.2.2.2

@[simp] lemma upper_mem_integral {s : Subring R} {x : R} : upper x ∈ integral s ↔ x ∈ s := by
  simp [mem_integral, invdet]
@[simp] lemma lower_mem_integral {s : Subring R} {x : R} : lower x ∈ integral s ↔ x ∈ s := by
  simp [mem_integral, invdet]
@[simp] lemma turn_mem_integral (s : Subring R) : turn ∈ integral s := by
  simp [mem_integral, invdet]

lemma integral_box (s : Subring R) :
    (integral s : Set (GL2 R)) =
      coords ⁻¹' ((s : Set R) ×ˢ (s : Set R) ×ˢ (s : Set R) ×ˢ (s : Set R) ×ˢ (s : Set R)) := rfl

lemma compact_integral [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {s : Subring R} (h : IsCompact (s : Set R)) : IsCompact (integral s : Set (GL2 R)) := by
  rw [integral_box]
  exact closedEmbedding_coords.isCompact_preimage (h.prod (h.prod (h.prod (h.prod h))))

lemma open_integral [TopologicalSpace R] [IsTopologicalRing R]
    {s : Subring R} (h : IsOpen (s : Set R)) : IsOpen (integral s : Set (GL2 R)) := by
  rw [integral_box]
  exact (h.prod (h.prod (h.prod (h.prod h)))).preimage continuous_coords



variable {S : Type*} [CommRing S]
variable (f : R →ₙ+* S) (p : R →* S) (law : ∀ x, p x = f x + 1 - f 1)

include law

lemma slot_det (a b c d : R) :
    p (a * d - b * c) = p a * p d - f b * f c := by
  rw [← map_mul, law, law, map_sub, map_mul f b]
  ring

private lemma slot_off (x y : R) : p x * f y = f (x*y) := by
  rw [law, sub_mul, add_mul, ← map_mul, one_mul, ← map_mul, one_mul, add_sub_cancel_right]

def slot : GL2 R →* GL2 S where
  toFun x := ⟨p x.a, f x.b, f x.c, p x.d, by rw [← slot_det f p law]; exact x.unit.map p⟩
  map_one' := by apply GL2.ext <;> simp
  map_mul' x y := by
    apply GL2.ext <;> simp only [mul_a, mul_b, mul_c, mul_d]
    · rw [← map_mul, law, law, ← map_mul, map_add]; ring
    · rw [mul_comm (f x.b), slot_off f p law, slot_off f p law, map_add, mul_comm x.b]
    · rw [mul_comm (f x.c), slot_off f p law, slot_off f p law, map_add, mul_comm x.c]
    · rw [← map_mul, ← map_mul, law, law, map_add]; ring

variable (x : GL2 R)

lemma det_slot : det (slot f p law x) = Units.map p (det x) :=
  Units.ext (slot_det f p law ..).symm

lemma continuous_slot [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]
    (hf : Continuous f) (hp : Continuous p) : Continuous (slot f p law) :=
  continuous_hom _ (hp.comp continuous_a) (hf.comp continuous_b) (hf.comp continuous_c)
    (hp.comp continuous_d)

end OAI.NumberTheory.RankCircuits.LT.GL
end
end
end

