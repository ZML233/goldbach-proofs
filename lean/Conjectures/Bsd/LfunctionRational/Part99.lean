import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part96
import Conjectures.Bsd.LfunctionRational.Part98
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.UrysohnsLemma

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Drift -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


structure Drift (K M : Type) [Field K] [Ring M] [Algebra K M] where
  a : M →ₐ[K] M
  stable : ∀ x y, a x = x → a y - y = x → x = 0

namespace Drift

variable {K M : Type} [Field K] [Ring M] [Algebra K M] (d : Drift K M)

def sub : Module.End K M := d.a.toLinearMap - 1

variable [FiniteDimensional K M]

theorem compl : IsCompl (LinearMap.ker d.sub) (LinearMap.range d.sub) := by
  rw [Submodule.isCompl_iff_disjoint]
  · rw [Submodule.disjoint_def]
    rintro x h ⟨y,e⟩
    exact d.stable _ _ (sub_eq_zero.mp h) e
  · rw [add_comm,LinearMap.finrank_range_add_finrank_ker]

def proj : Module.End K M := Submodule.projection _ _ d.compl

theorem proj_of_fixed {x} (hx : d.a x = x) : d.proj x = x :=
  Submodule.projection_apply_of_mem_left d.compl (sub_eq_zero.mpr hx)

theorem proj_one : d.proj 1 = 1 := d.proj_of_fixed (map_one _)

theorem fixed (x) : d.a (d.proj x) = d.proj x :=
  sub_eq_zero.mp (Submodule.projection_apply_mem d.compl _)

theorem proj_sub (x) : d.proj (d.a x - x) = 0 :=
  Submodule.projection_apply_of_mem_right d.compl ⟨x,rfl⟩

def liftMap (k : ℕ) : Module.End K M := d.sub + k • d.proj

theorem liftMap_apply (k : ℕ) (x) : d.liftMap k x = d.a x - x + k • d.proj x := rfl

def vol (k : ℕ) : K := LinearMap.det (d.liftMap k)

theorem vol_ne_zero [CharZero K] {k} (hk : 0 < k) : d.vol k ≠ 0 := by
  have inj : Function.Injective (d.liftMap k) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    rw [liftMap_apply] at h
    have e := congrArg d.proj h
    rw [map_zero,map_add,d.proj_sub,map_nsmul,d.proj_of_fixed (d.fixed _),zero_add,
      ← Nat.cast_smul_eq_nsmul K] at e
    have ex := (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
    rw [ex,smul_zero,add_zero] at h
    exact (d.proj_of_fixed (sub_eq_zero.mp h)).symm.trans ex
  exact (LinearEquiv.ofBijective (d.liftMap k) ⟨inj,LinearMap.surjective_of_injective inj⟩).isUnit_det'.ne_zero

variable {L N : Type} [Field L] [Ring N] [Algebra L N] [FiniteDimensional L N]
    (e : Drift L N)

theorem map_proj (j : M →+ N) (h : ∀ x, j (d.a x) = e.a (j x)) (x) :
    e.proj (j x) = j (d.proj x) := by
  have f : e.a (j (d.proj x)) = _ := (h _).symm.trans (congrArg j (d.fixed x))
  obtain ⟨y,hy⟩ := Submodule.sub_projection_mem d.compl x
  change d.a y - y = x - d.proj x at hy
  rw [← e.proj_of_fixed f, ← sub_eq_zero, ← map_sub, ← map_sub,
      ← hy, map_sub, h, e.proj_sub]

theorem proj_mul {x} (hx : d.a x = x) (y) : d.proj (x*y) = x*d.proj y :=
  d.map_proj d (AddMonoidHom.mulLeft x) (fun z => by simp [hx]) y

theorem map_vol (i : K →+* L) (j : M →+ N) (h : ∀ x, j (d.a x) = e.a (j x))
    (sm : ∀ (c : K) x, j (c • x) = i c • j x)
    {ι : Type} [Fintype ι] (b : Module.Basis ι K M) (c : Module.Basis ι L N)
    (bas : ∀ t, j (b t) = c t) (k) :
    i (d.vol k) = e.vol k := by
  classical
  have eq (x) : c.equivFun (j x) = fun t => i (b.equivFun x t) := by
    apply c.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply,Module.Basis.equivFun_symm_apply]
    nth_rw 1 [← b.equivFun.symm_apply_apply x]
    simp only [Module.Basis.equivFun_symm_apply,map_sum,sm,bas]
  have cast (x) : j (d.liftMap k x) = e.liftMap k (j x) := by
    rw [liftMap_apply,liftMap_apply,map_add,map_sub,map_nsmul,h,d.map_proj e j h]
  rw [vol,vol, ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, i.map_det]
  congr 1
  ext s t
  rw [RingHom.mapMatrix_apply, Matrix.map_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
      ← bas, ← cast]
  exact congrFun (eq _).symm s

end Drift

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Bend -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

variable (σ : R →+* R) (δ : GL2 R)

def bend : Pane R →+* Pane R where
  toFun x := GL2.mat δ * σ.mapMatrix x * GL2.mat δ⁻¹
  map_zero' := by simp
  map_one' := by rw [map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  map_add' := by intros; rw [map_add, mul_add, add_mul]
  map_mul' x y := by
    have e : GL2.mat δ⁻¹ * GL2.mat δ = 1 := by rw [← map_mul, inv_mul_cancel,map_one]
    rw [map_mul]; simp only [mul_assoc]
    rw [← mul_assoc (GL2.mat δ⁻¹) (GL2.mat δ),e,one_mul]

theorem bend_apply (x) : bend σ δ x = GL2.mat δ * σ.mapMatrix x * GL2.mat δ⁻¹ := rfl

theorem bend_mat (g) :
    bend σ δ (GL2.mat g) = GL2.mat (δ * GL2.map σ g * δ⁻¹) := by
  rw [bend_apply,map_mul,map_mul,GL2.mat_map]; rfl

theorem trace_bend (x) : (bend σ δ x).trace = σ x.trace := by
  rw [bend_apply,Matrix.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  simp [Matrix.trace,RingHom.mapMatrix_apply]

theorem bend_fixed (g) : bend σ δ (GL2.mat g) = GL2.mat g ↔ whirl σ δ g = δ := by
  rw [bend_mat, GL2.mat_injective.eq_iff, mul_inv_eq_iff_eq_mul, whirl,mul_assoc g⁻¹,
    inv_mul_eq_iff_eq_mul]

theorem map_bend {τ : S →+* S} (j : R →+* S) (h : ∀ x, j (σ x) = τ (j x)) (x) :
    j.mapMatrix (bend σ δ x) = bend τ (GL2.map j δ) (j.mapMatrix x) := by
  have e : j.mapMatrix (σ.mapMatrix x) = τ.mapMatrix (j.mapMatrix x) := by
    ext; exact h _
  rw [bend_apply,bend_apply,map_mul,map_mul,e, ← map_inv, GL2.mat_map, GL2.mat_map]
  rfl

variable {σ δ} {i : S →+* R} {n : ℕ}

namespace Sail

variable (s : Sail i σ n)
include s

private theorem trace_zero (x y : Pane R)
    (hx : bend σ δ x = x) (hy : bend σ δ y - y = x) : x.trace = 0 := by
  have fx : σ x.trace = x.trace := by rw [← trace_bend σ δ, hx]
  have recu : σ y.trace = y.trace + x.trace := by
    rw [← hy,Matrix.trace_sub,trace_bend]; abel
  have iter (m : ℕ) : σ^[m] y.trace = y.trace + m • x.trace := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,map_add,map_nsmul,fx,recu,succ_nsmul']
      abel
  apply (s.prism.unitNat s.pos).mul_right_inj.mp
  simpa [nsmul_eq_mul] using add_left_cancel
    ((iter n).symm.trans ((s.period _).trans (add_zero _).symm))

variable {p : Reed S} (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
include hδ

private theorem comm_fixed {x : Pane R} (hx : bend σ δ x = x) :
    Commute x (GL2.mat (GL2.map i p.mat)) := by
  have h : x * GL2.mat δ = GL2.mat δ * σ.mapMatrix x := calc
    _ = bend σ δ x * GL2.mat δ := by rw [hx]
    _ = _ := by rw [bend_apply,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  have e : bfold σ.mapMatrix n (GL2.mat δ) = GL2.mat (GL2.map i p.mat) := by
    rw [← hδ]
    symm
    exact map_bfold GL2.mat (fun _ => GL2.mat_map ..) n δ
  have f (m : ℕ) (a b) : (σ.mapMatrix)^[m] x a b = σ^[m] (x a b) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply', ← ih]; rfl
  have fx : (σ.mapMatrix)^[n] x = x := by ext; rw [f,s.period]
  simpa only [e,fx] using! bfold_intertwine σ.mapMatrix h n

theorem bend_stable (x y : Pane R) (hx : bend σ δ x = x) (hy : bend σ δ y - y = x) :
    x = 0 := by
  let b := GL2.mat (GL2.map i p.mat)
  have fb : bend σ δ b = b :=
    (bend_fixed ..).mpr ((s.fixed_whirl hδ _).mpr ⟨⟨_,p.mem.mpr (Commute.refl p.mat)⟩,rfl⟩)
  have ht : (x * b).trace = 0 :=
    s.trace_zero (δ := δ) _ (y * b) (by rw [map_mul,hx,fb])
      (by rw [map_mul,fb,← sub_mul,hy])
  apply (p.map i).zero_of_trace
  · rw [← p.map_mat]
    exact s.comm_fixed hδ hx
  · exact s.trace_zero _ _ hx hy
  · rw [← p.map_mat]; exact ht

def drift (K : Type) [Field K] [Algebra K R] (h : ∀ c, σ (algebraMap K R c) = algebraMap K R c) :
    Drift K (Pane R) where
  a := {
    bend σ δ with
    commutes' := by
      let f : R →ₐ[K] R := {σ with commutes' := h}
      intro c
      have e : σ.mapMatrix (algebraMap K (Pane R) c) = _ := f.mapMatrix.commutes c
      change bend σ δ _ = _
      rw [bend_apply,e, ← Algebra.commutes, mul_assoc, ← map_mul,mul_inv_cancel,map_one,mul_one]
  }
  stable := s.bend_stable hδ

end Sail

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Pulse -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

variable {X Y Z : Type}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z]


structure Tide (μ : Measure X) (ν : Measure Y) (e : OpenPartialHomeomorph X Y)
    (j : X → ℝ) : Prop where
  pos : ∀ x ∈ e.source, 0 < j x
  cont : ContinuousOn j e.source
  image : ∀ {s}, MeasurableSet s → s ⊆ e.source →
    ν (e '' s) = ∫⁻ x in s, ENNReal.ofReal (j x) ∂μ


def Pulse (μ : Measure X) (ν : Measure Y) (f : X → Y) (x : X) (r : ℝ) : Prop :=
  ∃ (e : OpenPartialHomeomorph X Y) (j : X → ℝ),
    Tide μ ν e j ∧ x ∈ e.source ∧ j x = r ∧ EqOn f e e.source

variable {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
  {e : OpenPartialHomeomorph X Y} {j : X → ℝ}

theorem Tide.restr (h : Tide μ ν e j) (s : Set X) :
    Tide μ ν (e.restr s) j :=
  ⟨fun x hx => h.pos x hx.1, h.cont.mono inter_subset_left,
    fun hs hsub => h.image hs (hsub.trans inter_subset_left)⟩

section
variable [BorelSpace X] [BorelSpace Y]

theorem tide_image_measurable {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have h := e.isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image'
    (hs.preimage (measurable_subtype_coe (p := (· ∈ e.source))))
  rwa [Set.domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hsub] at h

private theorem Tide.map_symm (h : Tide μ ν e j) {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    Measure.map e.symm (ν.restrict (e '' s)) =
      (μ.restrict s).withDensity fun x => ENNReal.ofReal (j x) := by
  have ms := tide_image_measurable hs hsub
  ext t ht
  rw [withDensity_apply _ ht, restrict_restrict ht, ← h.image (ht.inter hs)
      (inter_subset_right.trans hsub), map_apply_of_aemeasurable _ ht, restrict_apply' ms]
  · congr 1
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨by simpa [e.left_inv (hsub hx)] using hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨ht',hx⟩, rfl⟩
      simp [e.left_inv (hsub hx), ht', mem_image_of_mem _ hx]
  · exact (e.continuousOn_symm.mono ((image_mono hsub).trans e.image_source_subset)).aemeasurable ms

theorem Tide.map (h : Tide μ ν e j) {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    Measure.map e ((μ.restrict s).withDensity fun x => ENNReal.ofReal (j x)) =
      ν.restrict (e '' s) := by
  rw [← h.map_symm hs hsub, AEMeasurable.map_map_of_aemeasurable]
  · nth_rw 2 [← Measure.map_id (μ := ν.restrict (e '' s))]
    exact map_congr <| (ae_restrict_mem (tide_image_measurable hs hsub)).mono
      fun y hy => e.right_inv ((image_mono hsub).trans e.image_source_subset hy)
  · rw [h.map_symm hs hsub]
    exact ((e.continuousOn.mono hsub).aemeasurable hs).mono_ac (withDensity_absolutelyContinuous ..)
  · exact (e.continuousOn_symm.mono ((image_mono hsub).trans e.image_source_subset)).aemeasurable
      (tide_image_measurable hs hsub)

theorem Tide.lint (h : Tide μ ν e j) {s} (hs : MeasurableSet s) (hsub : s ⊆ e.source)
    {g : Y → ℝ≥0∞} (hg : ContinuousOn g (e '' s)) :
    ∫⁻ y in e '' s, g y ∂ν = ∫⁻ x in s, ENNReal.ofReal (j x) * g (e x) ∂μ := by
  rw [← h.map hs hsub, lintegral_map']
  · exact lintegral_withDensity_eq_lintegral_mul₀
      ((h.cont.mono hsub).aemeasurable hs).ennreal_ofReal
      ((hg.comp (e.continuousOn.mono hsub) (mapsTo_image _ _)).aemeasurable hs)
  · rw [h.map hs hsub]
    exact hg.aemeasurable (tide_image_measurable hs hsub)
  · exact ((e.continuousOn.mono hsub).aemeasurable hs).mono_ac (withDensity_absolutelyContinuous ..)

theorem Tide.integral (h : Tide μ ν e j) {g : Y → ℂ} (hg : Continuous g) :
    ∫ y in e.target, g y ∂ν = ∫ x in e.source, (j x : ℂ) * g (e x) ∂μ := by
  have hs := e.open_source.measurableSet
  rw [← e.image_source_eq_target, ← h.map hs subset_rfl, integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (h.cont.aemeasurable hs).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  · refine setIntegral_congr_fun hs fun x hx => ?_
    rw [ENNReal.toReal_ofReal (h.pos _ hx).le, Complex.real_smul]
  · exact (e.continuousOn.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous ..)
  · exact hg.aestronglyMeasurable

theorem Tide.trans (h : Tide μ ν e j) {e' : OpenPartialHomeomorph Y Z} {k}
    (h' : Tide ν ξ e' k) :
    Tide μ ξ (e.trans e') (fun x => j x * k (e x)) where
  pos _ hx := mul_pos (h.pos _ hx.1) (h'.pos _ hx.2)
  cont := (h.cont.mono inter_subset_left).mul (h'.cont.comp (e.continuousOn.mono inter_subset_left)
    fun _ hx => hx.2)
  image {s} hs hsub := by
    have sl : s ⊆ e.source := hsub.trans inter_subset_left
    have sr : e '' s ⊆ e'.source := image_subset_iff.mpr (hsub.trans inter_subset_right)
    rw [OpenPartialHomeomorph.coe_trans, image_comp, h'.image (tide_image_measurable hs sl) sr,
      h.lint hs sl]
    exact setLIntegral_congr_fun hs (fun x hx => (ENNReal.ofReal_mul (h.pos x (sl hx)).le).symm)
    exact ENNReal.continuous_ofReal.comp_continuousOn (h'.cont.mono sr)

theorem Tide.symm (h : Tide μ ν e j) :
    Tide ν μ e.symm (fun y => (j (e.symm y))⁻¹) := by
  have pj (y) (hy : y ∈ e.symm.source) : 0 < j (e.symm y) := h.pos _ (e.map_target hy)
  have cj : ContinuousOn (fun y => (j (e.symm y))⁻¹) e.symm.source :=
    (h.cont.comp e.continuousOn_symm e.mapsTo_symm).inv₀ (fun y hy => (pj _ hy).ne')
  refine ⟨fun y hy => inv_pos.mpr (pj _ hy), cj, ?_⟩
  intro t ht hsub
  have ms := tide_image_measurable ht hsub
  have ss : e.symm '' t ⊆ e.source := (image_mono hsub).trans e.symm.image_source_subset
  have eq : e '' (e.symm '' t) = t := by
    rw [← image_comp]
    exact (EqOn.image_eq (show EqOn (e ∘ e.symm) id t from e.rightInvOn.mono hsub)).trans (image_id _)
  conv_rhs => rw [← eq]
  rw [h.lint ms ss, ← setLIntegral_one]
  · refine setLIntegral_congr_fun ms (fun x hx => ?_)
    rw [e.left_inv (ss hx), ← ENNReal.ofReal_mul (h.pos x (ss hx)).le,
      mul_inv_cancel₀ (h.pos x (ss hx)).ne', ENNReal.ofReal_one]
  · rw [eq]
    exact ENNReal.continuous_ofReal.comp_continuousOn (cj.mono hsub)

end

variable {f : X → Y} {x : X} {r : ℝ}

theorem Pulse.unique [BorelSpace X] [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (h : Pulse μ ν f x r) {r'} (h' : Pulse μ ν f x r') : r = r' := by
  obtain ⟨e,j,h,hx,rfl,he⟩ := h
  obtain ⟨d,k,h',hx',rfl,hd⟩ := h'
  refine (ENNReal.ofReal_eq_ofReal_iff (h.pos _ hx).le (h'.pos _ hx').le).mp ?_
  have ms := e.open_source.inter d.open_source
  have cj := ENNReal.continuous_ofReal.comp_continuousOn
    (h.cont.mono (inter_subset_left (t := d.source)))
  have ck := ENNReal.continuous_ofReal.comp_continuousOn
    (h'.cont.mono (inter_subset_right (s := e.source)))
  refine Measure.eqOn_of_ae_eq (μ := μ) ?_ cj ck (by rw [ms.interior_eq]; exact subset_closure)
    (show x ∈ _ from ⟨hx,hx'⟩)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (cj.aemeasurable ms.measurableSet)
    (ck.aemeasurable ms.measurableSet) ?_
  intro t ht _
  have m := ht.inter ms.measurableSet
  simp only [Function.comp_apply]
  rw [restrict_restrict ht,
    ← h.image m (inter_subset_right.trans inter_subset_left),
    ← h'.image m (inter_subset_right.trans inter_subset_right)]
  exact congrArg ν (EqOn.image_eq (fun _ hy => (he hy.2.1).symm.trans (hd hy.2.2)))

theorem Pulse.pos (h : Pulse μ ν f x r) : 0 < r := by
  obtain ⟨_,_,h,hx,rfl,_⟩ := h
  exact h.pos x hx

theorem Pulse.small (h : Pulse μ ν f x r) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ (e : OpenPartialHomeomorph X Y) (j : X → ℝ),
      Tide μ ν e j ∧ x ∈ e.source ∧ j x = r ∧ EqOn f e e.source ∧ e.source ⊆ s := by
  obtain ⟨e,j,h,hx,rfl,he⟩ := h
  exact ⟨_,_,h.restr s,⟨hx,mem_interior_iff_mem_nhds.mpr hs⟩,rfl,he.mono inter_subset_left,
    inter_subset_right.trans interior_subset⟩

theorem Pulse.congr (h : Pulse μ ν f x r) {g} (he : g =ᶠ[𝓝 x] f) :
    Pulse μ ν g x r := by
  obtain ⟨e,j,ht,hx,rfl,hf,hsub⟩ := h.small he
  exact ⟨e,j,ht,hx,rfl,(show EqOn g f _ from fun _ hy => hsub hy).trans hf⟩

theorem Pulse.trans [BorelSpace X] [BorelSpace Y] (h : Pulse μ ν f x r)
    {g t} (h' : Pulse ν ξ g (f x) t) : Pulse μ ξ (g ∘ f) x (r*t) := by
  obtain ⟨e,_,h,hx,rfl,hf⟩ := h
  rw [hf hx] at h'
  obtain ⟨d,_,h',hx',rfl,hg⟩ := h'
  exact ⟨_,_,h.trans h', ⟨hx,hx'⟩,rfl,fun y hy => (congrArg g (hf hy.1)).trans (hg hy.2)⟩

theorem Pulse.smul (h : Pulse μ ν f x r) (c : ℝ≥0∞) :
    Pulse (c • μ) (c • ν) f x r := by
  obtain ⟨e,j,h,hx,rfl,hf⟩ := h
  refine ⟨e,j,⟨h.pos,h.cont,?_⟩,hx,rfl,hf⟩
  intro s hs hsub
  rw [restrict_smul, lintegral_smul_measure, Measure.smul_apply, h.image hs hsub]

theorem Pulse.continuousAt (h : Pulse μ ν f x r) : ContinuousAt f x := by
  obtain ⟨e,_,_,hx,_,hf⟩ := h
  exact (e.continuousAt hx).congr (hf.symm.eventuallyEq_of_mem (e.open_source.mem_nhds hx))

theorem Tide.of_gen [BorelSpace X] [BorelSpace Y] {C : Set (Set X)}
    (hj : ∀ x ∈ e.source, 0 < j x) (hc : ContinuousOn j e.source)
    (hf : ν e.target < ∞)
    (hg : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C) (hp : IsPiSystem C)
    (hj' : ∀ s, s ∈ C ∨ s = univ →
      ν (e '' (e.source ∩ s)) = ∫⁻ x in e.source ∩ s, ENNReal.ofReal (j x) ∂μ) :
    Tide μ ν e j := by
  let lhs := Measure.map e.symm (ν.restrict e.target)
  let rhs := (μ.restrict e.source).withDensity fun x => ENNReal.ofReal (j x)
  have iff' (s : Set X) (hs : MeasurableSet s) :
      lhs s = rhs s ↔ ν (e '' (e.source ∩ s)) =
        ∫⁻ x in e.source ∩ s, ENNReal.ofReal (j x) ∂μ := by
    unfold lhs rhs
    rw [e.image_source_inter_eq', map_apply_of_aemeasurable
        (e.continuousOn_symm.aemeasurable e.open_target.measurableSet) hs,
      restrict_apply' e.open_target.measurableSet, withDensity_apply _ hs,
      restrict_restrict hs, inter_comm _ e.target, inter_comm _ e.source]
  have : IsFiniteMeasure (ν.restrict e.target) := ⟨by rwa [restrict_apply_univ]⟩
  have eq : lhs = rhs := by
    refine ext_of_generate_finite C hg hp ?_ ((iff' _ MeasurableSet.univ).mpr (hj' _ (.inr rfl)))
    intro s hs
    exact (iff' s (by rw [hg]; exact MeasurableSpace.measurableSet_generateFrom hs)).mpr
      (hj' s (.inl hs))
  refine ⟨hj,hc,?_⟩
  intro s hs hsub
  simpa only [inter_eq_self_of_subset_right hsub] using (iff' s hs).mp (by rw [eq])

section pi
variable {ι : Type} [Fintype ι] {A B : ι → Type}
  [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
  [∀ i, SecondCountableTopology (A i)]
  [∀ i, TopologicalSpace (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)]
  [∀ i, SecondCountableTopology (B i)]
  {α : ∀ i, Measure (A i)} {β : ∀ i, Measure (B i)}
  [∀ i, SigmaFinite (α i)] [∀ i, SigmaFinite (β i)]

private theorem Tide.pi {d : ∀ i, OpenPartialHomeomorph (A i) (B i)} {k : ∀ i, A i → ℝ}
    (h : ∀ i, Tide (α i) (β i) (d i) (k i)) (hf : ∀ i, β i (d i).target < ∞) :
    Tide (Measure.pi α) (Measure.pi β) (.pi d) (fun x => ∏ i, k i (x i)) := by
  refine Tide.of_gen ?_ ?_ ?_ generateFrom_pi.symm isPiSystem_pi ?_
  · intro x hx
    exact Finset.prod_pos fun i _ => (h i).pos _ (hx i trivial)
  · exact continuousOn_finsetProd _ fun i _ => (h i).cont.comp
      (continuous_apply i).continuousOn (fun x hx => hx i trivial)
  · change Measure.pi β (univ.pi (fun i => (d i).target)) < ∞
    rw [pi_pi]
    exact ENNReal.prod_lt_top (fun i _ => hf i)
  intro s hs
  obtain ⟨S,ms,rfl⟩ : ∃ S, (∀ i, MeasurableSet (S i)) ∧ univ.pi S = s := by
    rcases hs with ⟨S,hS,rfl⟩ | rfl
    · exact ⟨S,mem_univ_pi.mp hS,rfl⟩
    exact ⟨_,fun _ => MeasurableSet.univ,pi_univ _⟩
  let T i := (d i).source ∩ S i
  have m (i) : MeasurableSet (T i) := (d i).open_source.measurableSet.inter (ms i)
  have p (i) : 0 ≤ᵐ[(α i).restrict (T i)] k i := by
    exact (ae_restrict_mem (m i)).mono fun x hx => ((h i).pos _ hx.1).le
  have hint (i) : Integrable (k i) ((α i).restrict (T i)) := by
    refine ⟨(((h i).cont.mono inter_subset_left).aemeasurable (m i)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (p i), ← (h i).image (m i) inter_subset_left]
    exact (measure_mono ((image_mono inter_subset_left).trans (d i).image_source_subset)).trans_lt (hf i)
  rw [show (OpenPartialHomeomorph.pi d).source ∩ univ.pi S = univ.pi T
        from (pi_inter_distrib ..).symm,
    show (OpenPartialHomeomorph.pi d) '' univ.pi T = _ from
      piMap_image_univ_pi (fun i => ⇑(d i)) T,
    pi_pi, restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hint),
    integral_fintype_prod_eq_prod k,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg_of_ae (p i))]
  · exact Finset.prod_congr rfl fun i _ =>
      ((h i).image (m i) inter_subset_left).trans
        (ofReal_integral_eq_lintegral_ofReal (hint i) (p i)).symm
  · rw [← restrict_pi_pi]
    exact (ae_restrict_mem (MeasurableSet.univ_pi m)).mono fun x hx =>
      Finset.prod_nonneg fun i _ => ((h i).pos _ (hx i trivial).1).le

theorem Pulse.pi [∀ i, IsLocallyFiniteMeasure (β i)]
    {g : ∀ i, A i → B i} {y : ∀ i, A i} {t : ι → ℝ}
    (h : ∀ i, Pulse (α i) (β i) (g i) (y i) (t i)) :
    Pulse (Measure.pi α) (Measure.pi β) (fun x i => g i (x i)) y (∏ i, t i) := by
  choose s hs sf using fun i => (β i).finiteAt_nhds (g i (y i))
  choose d k hdk hy ht hg hsub using fun i => (h i).small ((h i).continuousAt (hs i))
  have hf (i) : β i (d i).target < ∞ := by
    rw [← (d i).image_source_eq_target, ← (hg i).image_eq]
    exact (measure_mono (image_subset_iff.mpr (hsub i))).trans_lt (sf i)
  exact ⟨_,_,Tide.pi hdk hf, mem_univ_pi.mpr hy,
    Finset.prod_congr rfl (fun i _ => ht i), fun _ hx => funext fun i => hg i (hx i trivial)⟩

end pi

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Vector -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ENNReal


class VectorJac (K : Type) [NontriviallyNormedField K] : Prop where
  pulse {E : Type} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {x : E} {L : E →L[K] E}
    (hc : AnalyticAt K f x) (hs : HasFDerivAt f L x)
    (hn : LinearMap.det (L : E →ₗ[K] E) ≠ 0) :
    Pulse μ μ f x ‖LinearMap.det (L : E →ₗ[K] E)‖

instance : VectorJac ℝ where
  pulse {E} _ _ _ _ _ μ _ {f x L} hc hs hn := by
    rw [← hs.fderiv] at hn ⊢
    let e := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt f (e : E →L[ℝ] E) x := hc.hasStrictFDerivAt
    let j (y) := |(fderiv ℝ f y).det|
    have jc (y) (hy : AnalyticAt ℝ f y) : ContinuousAt j y :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp hy.fderiv.continuousAt).abs
    let S := {y | AnalyticAt ℝ f y ∧ 0 < j y}
    have hx : x ∈ interior S := mem_interior_iff_mem_nhds.mpr
      (hc.eventually_analyticAt.and ((jc _ hc).eventually
        (lt_mem_nhds (show 0 < j x from abs_pos.mpr hn))))
    let d := (hd.toOpenPartialHomeomorph f).restr S
    refine ⟨d,j,⟨?_,?_,?_⟩, ⟨hd.mem_toOpenPartialHomeomorph_source,hx⟩,rfl,fun _ _ => rfl⟩
    · exact fun y hy => (show y ∈ S from interior_subset hy.2).2
    · exact fun y hy => (jc _ (show y ∈ S from interior_subset hy.2).1).continuousWithinAt
    · intro t ht sub
      exact (lintegral_abs_det_fderiv_eq_addHaar_image μ (f' := fderiv ℝ f) ht
        (fun y hy => (show y ∈ S from interior_subset (sub hy).2).1.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (d.injOn.mono sub)).symm

open IsUltrametricDist

private theorem tide_ball {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    [IsUltrametricDist E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) {x y : E} {r : ℝ}
    (h : ∀ x ∈ e.source, ∀ y ∈ e.source, dist (e x) (e y) = dist x y)
    (hs : e.source = ball x r) (ht : e.target = ball y r) :
    Tide μ μ e (fun _ => 1) := by
  let C : Set (Set E) := {s | ∃ z a, s = ball z a}
  have hb : TopologicalSpace.IsTopologicalBasis C := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨_,_,h⟩ => h ▸ isOpen_ball) ?_
    intro z s hz h
    obtain ⟨a,ha,hsub⟩ := Metric.isOpen_iff.mp h z hz
    exact ⟨_,⟨_,_,rfl⟩,mem_ball_self ha,hsub⟩
  have inter {z w v : E} {a b} (h : v ∈ ball z a ∩ ball w b) :
      ball z a ∩ ball w b = ball v (min a b) := by
    rw [ball_eq_of_mem h.1, ball_eq_of_mem h.2]
    ext; simp
  have hp : IsPiSystem C := by
    rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ ⟨v,hv⟩
    exact ⟨_,_,inter hv⟩
  refine Tide.of_gen (fun _ _ => zero_lt_one) continuousOn_const
      (ht.symm ▸ measure_ball_lt_top)
      (BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom) hp ?_
  have same (z w : E) (a) : μ (ball z a) = μ (ball w a) := by
    rw [← measure_preimage_add μ (z-w) (ball z a), preimage_add_ball]
    simp
  intro s hs'
  rw [ENNReal.ofReal_one, setLIntegral_one]
  rcases hs' with ⟨z,a,rfl⟩ | rfl
  swap
  · rw [inter_univ, e.image_source_eq_target, hs, ht]
    exact same ..
  obtain hempty | ⟨v,hv,hz⟩ := (e.source ∩ ball z a).eq_empty_or_nonempty
  · simp [hempty]
  rw [ball_eq_of_mem hz]
  have im : e '' (e.source ∩ ball v a) = e.target ∩ ball (e v) a := by
    conv_rhs =>
      rw [← e.image_source_eq_target, ← image_inter_preimage]
    congr 1
    ext w
    by_cases hw : w ∈ e.source
    · simp [hw,h w hw v hv]
    · simp [hw]
  rw [im, hs, ht]
  have ev := ht ▸ e.map_source hv
  have aa : 0 < a := pos_of_mem_ball hz
  rw [inter ⟨ev,mem_ball_self aa⟩, inter ⟨hs ▸ hv,mem_ball_self aa⟩]
  exact same ..

private theorem pulse_id_ultra {K E : Type} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] [ProperSpace E]
    [IsUltrametricDist E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {x} (h : HasStrictFDerivAt f (.id K E) x) :
    Pulse μ μ f x 1 := by
  obtain ⟨s,hs,hf⟩ := h.approximates_deriv_on_nhds (c := 1/2) (.inr (by norm_num))
  change HasStrictFDerivAt f (ContinuousLinearEquiv.refl K E : E →L[K] E) x at h
  let e := (h.toOpenPartialHomeomorph f).restr s
  have hx : x ∈ e.source := ⟨h.mem_toOpenPartialHomeomorph_source, mem_interior_iff_mem_nhds.mpr hs⟩
  have iso (a) (ha : a ∈ e.source) (b) (hb : b ∈ e.source) :
      dist (e a) (e b) = dist a b := by
    by_cases hab : a = b
    · simp [hab]
    have hlt : dist (e a - e b) (a - b) < ‖a - b‖ := by
      rw [dist_eq_norm_sub]
      exact (hf a (interior_subset ha.2) b (interior_subset hb.2)).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) (by norm_num))
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    by_contra hn
    rw [dist_eq_max_of_dist_ne_dist _ 0 _ (by rw [dist_zero_right,dist_zero_left]; exact hn),
      dist_zero_left] at hlt
    exact (not_lt_of_ge (le_max_right ..)) hlt
  obtain ⟨a,ha,sa⟩ := Metric.isOpen_iff.mp e.open_source x hx
  obtain ⟨b,hb,sb⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let r := min a b
  let d := e.restr (ball x r)
  have ds : d.source = ball x r := by
    rw [show d.source = _ from e.restr_source _, isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right ((ball_subset_ball (min_le_left ..)).trans sa)
  refine ⟨d,_,tide_ball μ d (y := e x) (fun a ha b hb => iso a ha.1 b hb.1) ds ?_,
    ds.symm ▸ mem_ball_self (lt_min ha hb),rfl,fun _ _ => rfl⟩
  ext y
  change (y ∈ e.target ∧ e.symm y ∈ interior (ball x r)) ↔ _
  rw [isOpen_ball.interior_eq]
  constructor
  · rintro ⟨hy,hby⟩
    rwa [mem_ball, ← e.right_inv hy, iso _ (e.map_target hy) x hx]
  · intro hy
    have ty := sb (ball_subset_ball (min_le_right ..) hy)
    refine ⟨ty, ?_⟩
    rwa [mem_ball, ← iso _ (e.map_target ty) x hx, e.right_inv ty]

theorem tide_homeo {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (e : X ≃ₜ Y)
    {c : ℝ} (hc : 0 < c) (hm : ∀ s, ν (e '' s) = ENNReal.ofReal c * μ s) :
    Tide μ ν e.toOpenPartialHomeomorph (fun _ => c) :=
  ⟨fun _ _ => hc,continuousOn_const, fun {s} _ _ => (hm s).trans (setLIntegral_const ..).symm⟩

theorem pulse_homeo {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (e : X ≃ₜ Y)
    {c : ℝ} (hc : 0 < c) (hm : ∀ s, ν (e '' s) = ENNReal.ofReal c * μ s) (x : X) :
    Pulse μ ν e x c :=
  ⟨_,_, tide_homeo μ ν e hc hm,trivial,rfl,fun _ _ => rfl⟩

section

variable {K E : Type} [NontriviallyNormedField K] [ProperSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem pulse_id_fd {f : E → E} {x} (h : HasStrictFDerivAt f (.id K E) x) :
    Pulse μ μ f x 1 := by
  borelize K
  let ι := Fin (Module.finrank K E)
  let e : E ≃L[K] (ι → K) := (Module.finBasis K E).equivFun.toContinuousLinearEquiv
  let ν := Measure.map e μ
  have : ν.IsAddHaarMeasure :=
    e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map μ e.continuous e.symm.continuous
  have image (s) : ν (e '' s) = μ s := by
    have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [show ν = _ from rfl, he.map_apply, preimage_image_eq _ e.injective]
  have p : Pulse μ ν e x 1 :=
    pulse_homeo μ ν e.toHomeomorph zero_lt_one (fun s => (image s).trans (by simp)) x
  have q (y) : Pulse ν μ e.symm y 1 :=
    pulse_homeo ν μ e.symm.toHomeomorph zero_lt_one (fun s => by
      change μ (e.symm '' s) = _
      rw [← image]; simp [← image_comp]) y
  have hd : HasStrictFDerivAt (fun y => e (f (e.symm y))) (.id K _) (e x) := by
    rw [← e.symm_apply_apply x] at h
    simpa using (e.hasStrictFDerivAt.comp (e x) (h.comp (e x) e.symm.hasStrictFDerivAt))
  have : IsUltrametricDist (ι → K) :=
    ⟨fun x y z => (dist_pi_le_iff (by positivity)).mpr fun i =>
      (IsUltrametricDist.dist_triangle_max _ (y i) _).trans (max_le_max (dist_le_pi_dist ..) (dist_le_pi_dist ..))⟩
  have middle := pulse_id_ultra ν hd
  simpa [Function.comp_def] using ((p.trans middle).trans (q _))

private theorem pulse_fd [JacGround K] {f : E → E} {x} {L : E →L[K] E}
    (h : HasStrictFDerivAt f L x) (hn : LinearMap.det (L : E →ₗ[K] E) ≠ 0) :
    Pulse μ μ f x ‖LinearMap.det (L : E →ₗ[K] E)‖ := by
  let e := (L.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  change HasStrictFDerivAt f e.toContinuousLinearMap x at h
  have hd : HasStrictFDerivAt (fun y => e.symm (f y)) (.id K _) x := by
    simpa using e.symm.hasStrictFDerivAt.comp x h
  have p (y) : Pulse μ μ e y ‖LinearMap.det (L : E →ₗ[K] E)‖ :=
    pulse_homeo μ μ e.toHomeomorph (norm_pos_iff.mpr hn) (JacGround.image_det μ hn) y
  simpa [Function.comp_def] using ((pulse_id_fd μ hd).trans (p _))

end

instance (p : ℕ) [Fact p.Prime] : VectorJac ℚ_[p] where
  pulse {_} _ _ _ _ _ μ _ {_ _ _} hc hs hn := pulse_fd μ (hs.fderiv ▸ hc.hasStrictFDerivAt) hn

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Units -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

private theorem haar_adjust [T2Space G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (j : G → ℝ) (hp : ∀ x, 0 < j x) (hc : Continuous j)
    (hm : ∀ x y, j (x*y) = j x * j y)
    (hl : ∀ x s, μ ((x * ·) '' s) = ENNReal.ofReal (j x) * μ s) :
    ∃ ν : Measure G, ν.IsHaarMeasure ∧ Tide μ ν (.refl G) (fun x => (j x)⁻¹) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (j x)⁻¹
  have ci : Continuous fun x => (j x)⁻¹ := hc.inv₀ (fun x => (hp x).ne')
  have t : Tide μ ν (.refl G) (fun x => (j x)⁻¹) := by
    refine ⟨fun _ _ => inv_pos.mpr (hp _),ci.continuousOn,?_⟩
    intro s hs _
    change ν (id '' s) = _
    rw [image_id]
    exact withDensity_apply _ hs
  have ti (s) (hs : MeasurableSet s) :
      μ s = ∫⁻ x in s, ENNReal.ofReal (j x) ∂ν := by
    simpa using t.symm.image hs (subset_univ _)
  have li (x : G) (s) (hs : MeasurableSet s) :
      ν ((x * ·) '' s) = ν s := by
    have e := (t.symm.trans ((tide_homeo μ μ (Homeomorph.mulLeft x) (hp x) (hl x)).trans t)).image
      hs (fun _ _ => ⟨trivial,trivial,trivial⟩)
    have one (y) : ((j y)⁻¹)⁻¹ * (j x * (j (x*y))⁻¹) = 1 := by
      rw [hm, inv_inv, ← mul_assoc, mul_comm (j y)]
      exact mul_inv_cancel₀ (mul_ne_zero (hp x).ne' (hp y).ne')
    exact e.trans ((show _ = ∫⁻ _ in s, 1 ∂ν from
      setLIntegral_congr_fun hs (fun y _ => (congrArg ENNReal.ofReal (one y)).trans ENNReal.ofReal_one)).trans
      (setLIntegral_one ..))
  refine ⟨ν,?_,t⟩
  refine { lt_top_of_isCompact := ?_, map_mul_left_eq_self := ?_, open_pos := ?_ }
  · intro s hs
    change μ.withDensity _ _ < _
    rw [withDensity_apply _ hs.measurableSet]
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => inv_nonneg.mpr (hp x).le)).mp
        (ci.continuousOn.integrableOn_compact hs).2
  · intro x
    ext s hs
    have mx : Measurable (x * ·) := by fun_prop
    rw [Measure.map_apply mx hs, ← li x _ (hs.preimage mx),
      image_preimage_eq _ (Group.mulLeft_bijective x).surjective]
  · intro U hU ne hz
    have h := ti U hU.measurableSet
    rw [restrict_eq_zero.mpr hz, lintegral_zero_measure] at h
    exact hU.measure_pos μ ne |>.ne' h

variable {K M : Type} [NontriviallyNormedField K] [ProperSpace K]
  [NormedRing M] [NormedAlgebra K M] [FiniteDimensional K M]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]


theorem pulse_units [JacGround K] [VectorJac K]
    (ν : Measure G) [ν.IsHaarMeasure] (u : G →* M) (hu : IsOpenEmbedding u)
    (f : G → G) (hf : f 1 = 1)
    (F : M → M) (hm : ∀ᶠ g in 𝓝 (1 : G), F (u g) = u (f g))
    (L : M →L[K] M) (ha : AnalyticAt K F 1) (hd : HasFDerivAt F L 1)
    (hn : L.det ≠ 0) :
    Pulse ν ν f 1 ‖L.det‖ := by
  borelize M
  have : ProperSpace M := FiniteDimensional.proper K M
  let vol : Measure M := addHaar
  let μ := Measure.comap u vol
  have μeq (s) : μ s = vol (u '' s) := hu.measurableEmbedding.comap_apply ..
  have : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro s hs
    rw [μeq]
    exact (hs.image hu.continuous).measure_lt_top
  have : μ.IsOpenPosMeasure := by
    constructor
    intro s hs ne
    rw [μeq]
    exact ((hu.isOpenMap s hs).measure_pos vol (ne.image _)).ne'
  let m (x : G) := LinearMap.mulLeft K (u x)
  let j (x : G) := ‖LinearMap.det (m x)‖
  have jm x y : j (x * y) = j x * j y := by
    have : m (x*y) = m x * m y := by
      ext z
      change u (x*y) * z = u x * (u y * z)
      rw [map_mul, mul_assoc]
    unfold j
    rw [this,map_mul,norm_mul]
  have j1 : j 1 = 1 := by
    have : m 1 = 1 := by ext z; change u 1 * z = z; rw [map_one, one_mul]
    unfold j
    rw [this,map_one,norm_one]
  have jp x : 0 < j x := by
    refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
    have h := jm x x⁻¹
    rw [mul_inv_cancel,j1,← e,zero_mul] at h
    exact one_ne_zero h
  have jc : Continuous j :=
    (ContinuousLinearMap.continuous_det.comp
      ((ContinuousLinearMap.mul K M).continuous.comp hu.continuous)).norm
  have hl (x) (s) : μ ((x * ·) '' s) = ENNReal.ofReal (j x) * μ s := by
    rw [μeq,μeq]
    have e : u '' ((x * ·) '' s) = (m x) '' (u '' s) := by
      rw [← image_comp, ← image_comp]
      exact EqOn.image_eq fun _ _ => map_mul u _ _
    rw [e]
    exact JacGround.image_det vol (norm_pos_iff.mp (jp x)) _
  obtain ⟨η, hη, ti⟩ := haar_adjust μ j jp jc jm hl
  let d := hu.toOpenPartialHomeomorph u
  have td : Tide μ vol d (fun _ => 1) :=
    ⟨fun _ _ => zero_lt_one,continuousOn_const,
      fun {s} _ _ => (μeq s).symm.trans (by simp)⟩
  have p : Pulse η vol d 1 1 :=
    ⟨_,_,ti.symm.trans td,⟨trivial,trivial⟩,by simp [j1],fun _ _ => rfl⟩
  have q : Pulse vol η d.symm (F (d 1)) 1 := by
    have h1 : F (d 1) = d 1 := hm.self_of_nhds.trans (congrArg _ hf)
    rw [h1]
    exact ⟨_,_,td.symm.trans ti,⟨d.map_source trivial,trivial⟩,
      by simp [d.left_inv (show 1 ∈ d.source from trivial), j1],fun _ _ => rfl⟩
  have mid : Pulse vol vol F (d 1) ‖L.det‖ :=
    (show d 1 = 1 from map_one u).symm ▸ (VectorJac.pulse vol ha hd hn)
  have result := (p.trans mid).trans q
  rw [one_mul,mul_one] at result
  have endp : Pulse η η f 1 ‖L.det‖ := by
    apply result.congr
    filter_upwards [hm] with g hg
    exact (d.left_inv (show f g ∈ d.source from trivial)).symm.trans
      (congrArg d.symm hg.symm)
  rw [isMulLeftInvariant_eq_smul ν η]
  exact endp.smul _

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem Pulse.untranslate {ν : Measure G} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {f : G → G} {x r} (a b : G)
    (h : Pulse ν ν (fun g => a * f (g*x) * b) 1 r) :
    Pulse ν ν f x r := by
  have pl (y z : G) : Pulse ν ν (y * ·) z 1 := by
    apply pulse_homeo ν ν (Homeomorph.mulLeft y) zero_lt_one _ z
    intro s
    change ν ((y * ·) '' s) = _
    rw [← measure_preimage_mul ν y (_ '' s), preimage_image_eq _ (mul_right_injective y),
      ENNReal.ofReal_one, one_mul]
  have pr (y z : G) : Pulse ν ν (· * y) z 1 := by
    apply pulse_homeo ν ν (Homeomorph.mulRight y) zero_lt_one _ z
    intro s
    change ν ((· * y) '' s) = _
    rw [← measure_preimage_mul_right ν y (_ '' s), preimage_image_eq _ (mul_left_injective y),
      ENNReal.ofReal_one, one_mul]
  rw [← mul_inv_cancel x] at h
  simpa [Function.comp_def] using
    ((((pr x⁻¹ x).trans h).trans (pr b⁻¹ _)).trans (pl a⁻¹ _))

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Jacobian -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {K M : Type} [NontriviallyNormedField K]
  [NormedRing M] [NormedAlgebra K M] [FiniteDimensional K M]

private theorem det_change (p A : Module.End K M)
    (hp : p 1 = 1) (hp' : ∀ x y, p (p x * y) = p x * p y)
    (ha : ∀ x, A (p x) = p x)
    (s : ℕ) (z : M) (hz : p z = 1) :
    LinearMap.det (A - 1 + s • (p * LinearMap.mulRight K z)) =
      LinearMap.det (A - 1 + s • p) := by
  let T := LinearMap.mulRight K z - 1
  let H := A - 1 + s • p
  let Q := p * T
  have pq : p * Q = Q := by
    ext x
    change p (p (T x)) = p (T x)
    simpa only [hp, mul_one] using hp' (T x) 1
  have aq : A * Q = Q := by ext x; exact ha _
  have qp : Q * p = 0 := by
    ext x
    change p (p x * z - p x) = 0
    have hh : p (p x) = p x := by simpa only [hp,mul_one] using hp' x 1
    rw [map_sub,hp',hz,mul_one,hh,sub_self]
  have symm : LinearMap.det (1 + p * Q) = LinearMap.det (1 + Q * p) := by
    let b := Module.finBasis K M
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
    simp only [map_add, LinearMap.toMatrix_one, LinearMap.toMatrix_mul]
    exact Matrix.det_one_add_mul_comm ..
  rw [pq,qp,add_zero,map_one] at symm
  have eq : H * (1 + Q) = A - 1 + s • (p * LinearMap.mulRight K z) := by
    unfold H
    rw [mul_add,mul_one,add_mul,sub_mul,aq,one_mul,sub_self,zero_add,
      smul_mul_assoc,pq,add_assoc, ← smul_add]
    unfold Q T
    rw [mul_sub,mul_one,add_sub_cancel]
  rw [← eq, map_mul,symm,mul_one]

omit [FiniteDimensional K M] in
private theorem power_deriv (p : M →L[K] M) (hp : p 1 = 1) (s : ℕ) :
    HasFDerivAt (fun x => p x ^ s) (s • p) 1 := by
  induction s with
  | zero => simpa only [pow_zero, zero_nsmul] using
      (hasFDerivAt_const (𝕜 := K) (1 : M) (1 : M))
  | succ s ih =>
    simp_rw [pow_succ', succ_nsmul]
    have h := p.hasFDerivAt.mul' ih
    simp only [hp, one_pow, MulOpposite.op_one, one_smul] at h
    exact h

variable [ProperSpace K]

private theorem chart_deriv (p a : Module.End K M) (hp : p 1 = 1) (ha : a 1 = 1) (s : ℕ) :
    HasFDerivAt (fun x => Ring.inverse x * p x ^ s * a x)
      ((LinearMap.toContinuousLinearMap (a - 1 + s • p))) 1 := by
  have := FiniteDimensional.complete K M
  have h := ((hasFDerivAt_ringInverse (𝕜 := K) (1 : Mˣ)).mul'
    (power_deriv (LinearMap.toContinuousLinearMap p) hp s)).mul' (LinearMap.toContinuousLinearMap a).hasFDerivAt
  convert! h using 1
  ext x
  simp [hp,ha]
  abel






theorem pulse_orbit [JacGround K] [VectorJac K]
    (u : G →* M) (hu : IsOpenEmbedding u)
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (p a : Module.End K M)
    (hp : p 1 = 1) (hp' : ∀ x y, p (p x * y) = p x * p y)
    (ha : ∀ x, a (p x) = p x)
    (α : G →* G) (hα : ∀ g, u (α g) = a (u g)) (δ g₀ g : G)
    (s : ℕ)
    (hn : LinearMap.det (a - 1 + s • p) ≠ 0)
    (F : G → G)
    (hq : p (u (g * g₀⁻¹)) = 1)
    (hf : ∀ᶠ x in 𝓝 g,
      u (F x) = u x⁻¹ * p (u (x * g₀⁻¹)) ^ s * u (α x) * u δ) :
    Pulse ν ν F g ‖LinearMap.det (a - 1 + s • p)‖ := by
  apply Pulse.untranslate g (α g * δ)⁻¹
  let q := p * LinearMap.mulRight K (u (g * g₀⁻¹))
  have q1 : q 1 = 1 := by change p (1 * _) = _; rw [one_mul,hq]
  have a1 : a 1 = 1 := hp ▸ ha 1
  let f (y) := g * F (y*g) * (α g * δ)⁻¹
  let P (x) := Ring.inverse x * q x ^ s * a x
  have P1 : P 1 = 1 := by simp [P,q1,a1]
  have hm : ∀ᶠ y in 𝓝 (1 : G), P (u y) = u (f y) := by
    have tend : Tendsto (· * g) (𝓝 1) (𝓝 g) := by
      simpa using (show Continuous (· * g) from continuous_id.mul continuous_const).tendsto 1
    filter_upwards [tend.eventually hf] with y hy
    change Ring.inverse (u y) * p (u y * u (g * g₀⁻¹)) ^ s * a (u y) = _
    have inv : Ring.inverse (u y) = u y⁻¹ := Ring.inverse_unit (u.toHomUnits y)
    unfold f
    conv_rhs => rw [map_mul,map_mul,hy]
    rw [inv, ← map_mul u, ← hα, ← mul_assoc y g g₀⁻¹, map_mul α]
    simp only [← mul_assoc]
    rw [← map_mul u g, mul_inv_rev y, mul_inv_cancel_left]
    simp only [mul_assoc, ← map_mul u]
    rw [← mul_assoc (α g), mul_inv_cancel, mul_one]
  have hd : LinearMap.det (a - 1 + s • q) = LinearMap.det (a - 1 + s • p) :=
    det_change p a hp hp' ha s _ hq
  rw [← hd] at hn ⊢
  refine pulse_units ν u hu f ?_ P hm _ ?_ (chart_deriv q a q1 a1 s) hn
  · exact hu.injective (by rw [← hm.self_of_nhds, map_one, P1])
  · have := FiniteDimensional.complete K M
    exact ((analyticAt_inverse (1 : Mˣ)).mul
      ((LinearMap.toContinuousLinearMap q).analyticAt 1 |>.pow s)).mul
      ((LinearMap.toContinuousLinearMap a).analyticAt 1)

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Fog -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

namespace Fog

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mul_integrable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℂ)) {g} (hg : Continuous g) :
    Integrable (fun x => f x * g x) μ :=
  (f.continuous.mul hg).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right


theorem extend [T2Space X] {s K : Set X} (hs : IsOpen s) {f : X → ℂ}
    (hc : ContinuousOn f s) (hK : IsCompact K) (hsub : K ⊆ s)
    (hf : ∀ x ∈ s, f x ≠ 0 → x ∈ K) :
    ∃ g : C_c(X, ℂ), EqOn g f s ∧ tsupport g ⊆ K := by
  have he : Function.support (s.indicator f) ⊆ K := by simpa [subset_def]
  have ct : Continuous (s.indicator f) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ s
    · exact (hc.continuousAt (hs.mem_nhds hx)).congr
        ((hs.eventually_mem hx).mono fun y hy => (indicator_of_mem hy _).symm)
    · exact (continuousAt_const (y := (0 : ℂ))).congr
        ((hK.isClosed.isOpen_compl.eventually_mem (mt (@hsub x) hx)).mono fun y hy =>
          (not_not.mp (mt (@he y) hy)).symm)
  exact ⟨⟨⟨_,ct⟩,HasCompactSupport.of_support_subset_isCompact hK he⟩,
    fun _ hx => indicator_of_mem hx _, closure_minimal he hK.isClosed⟩

def slice [T2Space Y] (b : C_c(X × Y, ℂ)) (x : X) : C_c(Y, ℂ) :=
  ⟨⟨fun y => b (x,y), by fun_prop⟩,
    HasCompactSupport.of_support_subset_isCompact
      (b.hasCompactSupport.isCompact.image continuous_snd)
      (fun _ h => ⟨(x,_), subset_tsupport _ h, rfl⟩)⟩

theorem marginal [T2Space X] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasureOnCompacts μ] (b : C_c(X × Y, ℂ)) :
    ∃ D : C_c(X, ℂ), (∀ x, D x = ∫ y, b (x,y) ∂μ) ∧ tsupport D ⊆ Prod.fst '' tsupport b := by
  have hk := b.hasCompactSupport.isCompact
  let d x := ∫ y, b (x,y) ∂μ
  have dc : Continuous d :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (hk.image continuous_snd)
      b.continuous.continuousOn fun x y _ hy =>
        not_not.mp fun h => hy ⟨(x,y), subset_tsupport _ h, rfl⟩)
  have ds : Function.support d ⊆ Prod.fst '' tsupport b := by
    intro x hx
    by_contra h
    have l (y) : b (x,y) = 0 := not_not.mp fun hy => h ⟨(x,y), subset_tsupport _ hy, rfl⟩
    exact hx (by simp [d,l])
  have k := hk.image continuous_fst
  exact ⟨⟨⟨d, dc⟩,HasCompactSupport.of_support_subset_isCompact k ds⟩, fun _ => rfl,
    closure_minimal ds k.isClosed⟩

theorem induction [T2Space X] [LocallyCompactSpace X] {P : C_c(X, ℂ) → Prop}
    (zero : P 0) (add : ∀ {f g}, P f → P g → P (f+g))
    (loc : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ f : C_c(X, ℂ), tsupport f ⊆ U → P f)
    (f : C_c(X, ℂ)) : P f := by
  suffices ∃ w : C_c(X, ℂ), (∀ x ∈ tsupport f, w x = 1) ∧ ∀ g, P (g*w) by
    obtain ⟨w,hw,h⟩ := this
    have e : f*w = f := by
      ext x
      by_cases hx : f x = 0
      · simp [hx]
      · simp [hw x (subset_tsupport _ hx)]
    exact e ▸ h f
  refine f.hasCompactSupport.isCompact.induction_on ⟨0, by simp [zero]⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨w,hw,a⟩
    exact ⟨w, fun x hx => hw x (h hx), a⟩
  · rintro _ _ ⟨v,hv,a⟩ ⟨w,hw,b⟩
    refine ⟨v+(w-v*w), ?_, fun g => ?_⟩
    · rintro x (h|h)
      · simp [hv x h]
      · simp [hw x h]
    · rw [mul_add, mul_sub, ← mul_assoc, ← sub_mul]
      exact add (a _) (b _)
  intro x _
  obtain ⟨U,hU,h⟩ := loc x
  obtain ⟨K,k,xK,sub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨w,e,kw,sw,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k isOpen_interior sub
  let w' : C_c(X, ℂ) :=
    ⟨⟨fun x => w x, by fun_prop⟩, HasCompactSupport.comp_left (f := w) kw Complex.ofReal_zero⟩
  have s : tsupport w' ⊆ U := (tsupport_comp_subset Complex.ofReal_zero w).trans
    (sw.trans interior_subset)
  exact ⟨K, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp xK), w',
    fun y hy => (congrArg Complex.ofReal (e hy)).trans Complex.ofReal_one,
    fun g => h _ (tsupport_mul_subset_right.trans s)⟩

end Fog

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Shuffle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]


structure Eye (i : L →* H) where
  dom : Set H
  q : H → L
  op : IsOpen dom
  cont : ContinuousOn q dom
  stable : ∀ t g, g ∈ dom → i t * g ∈ dom
  q_mul : ∀ t g, g ∈ dom → q (i t * g) = t * q g

namespace Eye

variable {i : L →* H} (e : Eye i)

theorem mem (t : L) (g : H) : i t * g ∈ e.dom ↔ g ∈ e.dom :=
  ⟨fun h => by simpa using e.stable t⁻¹ _ h, e.stable t g⟩

open Classical in
private def Q (g : H) : L := if g ∈ e.dom then e.q g else 1

private def swap (x : L × H) : L × H :=
  let t := x.1 * (e.Q x.2)⁻¹
  let y := i t * x.2
  (t⁻¹ * e.Q y, y)

private theorem swap_mem (x) : (e.swap x).2 ∈ e.dom ↔ x.2 ∈ e.dom := e.mem _ _

private theorem swap_swap (x) : e.swap (e.swap x) = x := by
  simp [swap, mul_assoc]

private theorem swap_on (z : L) {g : H} (hg : g ∈ e.dom) :
    e.swap (z,g) = (e.q g, i (z * (e.q g)⁻¹) * g) := by
  dsimp [swap,Q]
  rw [ite_eq_left hg, ite_eq_left (e.stable _ _ hg), e.q_mul _ _ hg, inv_mul_cancel_left]

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

variable (ci : Continuous i) (ν : Measure L) [ν.IsHaarMeasure]
    (μ : Measure H) [μ.IsHaarMeasure]
include ci

omit [T2Space H] in
private theorem swap_preserving : MeasurePreserving e.swap (ν.prod μ) (ν.prod μ) := by
  classical
  have m : Measurable e.Q :=
    e.cont.measurable_piecewise (continuousOn_const (c := 1)) e.op.measurableSet
  have a := (MeasurePreserving.id μ).skew_product (μc := ν) (μd := ν)
    (g := fun g z => z * (e.Q g)⁻¹)
    (measurable_snd.mul (m.comp measurable_fst).inv)
    (Eventually.of_forall fun _ => (measurePreserving_mul_right _ _).map_eq)
  have b := (ν.measurePreserving_inv).skew_product (μc := μ) (μd := μ)
    (g := fun t g => i t * g)
    ((ci.measurable.comp measurable_fst).mul measurable_snd)
    (Eventually.of_forall fun _ => (measurePreserving_mul_left _ _).map_eq)
  have c := (MeasurePreserving.id μ).skew_product (μc := ν) (μd := ν)
    (g := fun g z => z * e.Q g)
    (measurable_snd.mul (m.comp measurable_fst))
    (Eventually.of_forall fun _ => (measurePreserving_mul_right _ _).map_eq)
  have swap := Measure.measurePreserving_swap (μ := ν) (ν := μ)
  have swap' := Measure.measurePreserving_swap (μ := μ) (ν := ν)
  exact (swap'.comp (c.comp swap)).comp (b.comp (swap'.comp (a.comp swap)))

theorem distribute (w : C_c(L, ℂ)) (ψ : C_c(H, ℂ)) (hs : tsupport ψ ⊆ e.dom) :
    ∃ (D : C_c(L, ℂ)) (b : C_c(H, ℂ)), tsupport D ⊆ e.q '' tsupport ψ ∧
      D 1 = (∫ g, b g ∂μ) ∧
      (∀ g, b g = w (e.q g) * ψ (i (e.q g)⁻¹ * g)) ∧
      (∀ p : L → ℂ, Continuous p →
        (∫ z, D z * p z ∂ν) = (∫ z, w z ∂ν) * ∫ g, ψ g * p (e.q g) ∂μ) := by
  let S : Set (L × H) := Prod.snd ⁻¹' e.dom
  let K := tsupport w ×ˢ tsupport ψ
  have cont : ContinuousOn e.swap S := by
    have c := e.cont.comp (continuous_snd.continuousOn (s := S)) fun _ h => h
    refine ContinuousOn.congr (f := fun x => (e.q x.2, i (x.1 * (e.q x.2)⁻¹) * x.2)) ?_
      (fun x hx => e.swap_on _ hx)
    exact c.prodMk ((ci.comp_continuousOn (continuousOn_fst.mul c.inv)).mul continuousOn_snd)
  have sub : K ⊆ S := fun _ h => hs h.2
  have ck : IsCompact (e.swap '' K) :=
    (w.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image_of_continuousOn
      (cont.mono sub)
  have sub' : e.swap '' K ⊆ S := image_subset_iff.mpr fun x h => (e.swap_mem x).mpr (sub h)
  have mem (x) (h : w (e.swap x).1 * ψ (e.swap x).2 ≠ 0) : x ∈ e.swap '' K :=
    ⟨e.swap x, ⟨subset_tsupport _ (left_ne_zero_of_mul h),
      subset_tsupport _ (right_ne_zero_of_mul h)⟩, e.swap_swap x⟩
  obtain ⟨B,be,bs⟩ := Fog.extend (e.op.preimage continuous_snd)
    ((w.continuous.comp_continuousOn cont.fst).mul (ψ.continuous.comp_continuousOn cont.snd))
    ck sub' (fun x _ => mem x)
  obtain ⟨D,de,ds⟩ := Fog.marginal μ B
  refine ⟨D, Fog.slice B 1, ?_, de 1, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := ds hz
    obtain ⟨⟨z,g⟩,h,rfl⟩ := bs hx
    rw [e.swap_on _ (hs h.2)]
    exact mem_image_of_mem _ h.2
  · intro g
    change B (1,g) = _
    by_cases hg : g ∈ e.dom
    · simpa [Function.comp_def, e.swap_on _ hg] using be (show (1,g) ∈ S from hg)
    · have z₁ : B (1,g) = 0 := not_not.mp fun h => hg (sub' (bs (subset_tsupport _ h)))
      have z₂ : ψ (i (e.q g)⁻¹ * g) = 0 := not_not.mp fun h =>
        hg ((e.mem ..).mp (hs (subset_tsupport _ h)))
      rw [z₁,z₂,mul_zero]
  intro p pc
  let F x := B x * p x.1
  have mp := e.swap_preserving ci ν μ
  calc
    _ = ∫ x, F x ∂(ν.prod μ) := by
      rw [integral_prod F (Fog.mul_integrable B (pc.comp continuous_fst))]
      simp [F, integral_mul_const, de]
    _ = ∫ x, F (e.swap x) ∂(ν.prod μ) := by
      nth_rw 1 [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable
        (B.continuous.mul (pc.comp continuous_fst)).aestronglyMeasurable
    _ = _ := by
      rw [← integral_prod_mul]
      congr 1
      funext ⟨z,g⟩
      change B (e.swap (z,g)) * p _ = w z * (ψ g * p (e.q g))
      by_cases hg : g ∈ e.dom
      · rw [be ((e.swap_mem _).mpr hg)]
        change w (e.swap _).1 * ψ (e.swap _).2 * _ = _
        rw [e.swap_swap]
        rw [e.swap_on _ hg,mul_assoc]
      · have z₁ : B (e.swap (z,g)) = 0 := not_not.mp fun h =>
          hg ((e.swap_mem _).mp (sub' (bs (subset_tsupport _ h))))
        have z₂ : ψ g = 0 := not_not.mp fun h => hg (hs (subset_tsupport _ h))
        simp [z₁,z₂]

end Eye

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Ribbon -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

variable {P : Type} [TopologicalSpace P] [MeasurableSpace H]

structure Ribbon (μ : Measure H) (χ : H → P) (orbit : H → H) (i : L →* H)
    (r : L → P) (c : ℝ) : Prop where
  cast_cont : Continuous χ
  orb_cont : Continuous orbit
  inc_cont : Continuous i
  rad_cont : Continuous r
  cast : ∀ y, χ y = r 1 ↔ ∃ g, orbit g = y
  stabilizer : ∀ x y, orbit x = orbit y ↔ ∃ t, i t * x = y
  charts : ∀ g, ∃ (e : Eye i) (F : H → H), g ∈ e.dom ∧ e.q g = 1 ∧
    (∀ x ∈ e.dom, χ (F x) = r (e.q x)) ∧
    (∀ x ∈ e.dom, e.q x = 1 → F x = orbit x ∧ Pulse μ μ F x c)

namespace Ribbon

variable {μ : Measure H} {χ : H → P} {orbit : H → H} {i : L →* H}
    {r : L → P} {c : ℝ} (a : Ribbon μ χ orbit i r c)
include a

theorem on_orbit (x) : χ (orbit x) = r 1 := (a.cast _).mpr ⟨x,rfl⟩

theorem act (t x) : orbit (i t * x) = orbit x := ((a.stabilizer ..).mpr ⟨t,rfl⟩).symm

theorem injective : Function.Injective i := by
  obtain ⟨e,_,d,one,_⟩ := a.charts 1
  intro x y h
  simpa only [e.q_mul _ _ d, one, mul_one (M := L)] using
    congrArg e.q (show i x * 1 = i y * 1 by rw [h])

theorem compact_preimage [T2Space H] {K} (h : IsCompact K) : IsCompact (i ⁻¹' K) := by
  obtain ⟨e,_,d,one,_⟩ := a.charts 1
  let S := {x | orbit 1 = orbit x}
  have cs : IsClosed S := isClosed_eq continuous_const a.orb_cont
  have sub : K ∩ S ⊆ e.dom := by
    rintro x ⟨_,hx⟩
    obtain ⟨_,rfl⟩ := (a.stabilizer ..).mp hx
    exact e.stable _ _ d
  have eq : i ⁻¹' K = e.q '' (K ∩ S) := by
    ext t
    constructor
    · intro ht
      exact ⟨i t * 1, ⟨by simpa using ht, (a.act ..).symm⟩, by rw [e.q_mul _ _ d,one,mul_one]⟩
    · rintro ⟨x, ⟨hx,he⟩,rfl⟩
      obtain ⟨_,rfl⟩ := (a.stabilizer ..).mp he
      rw [e.q_mul _ _ d,one,mul_one]
      simpa using hx
  exact eq.symm ▸ (h.inter_right cs).image_of_continuousOn (e.cont.mono sub)

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space P]

private theorem baire :
    ∃ (g : H) (K : Set H), IsCompact K ∧
      ∀ᶠ y in 𝓝 (orbit g), χ y = r 1 → y ∈ orbit '' K := by
  let S := {y | χ y = r 1}
  have : Nonempty S := ⟨⟨orbit 1,a.on_orbit _⟩⟩
  have : LocallyCompactSpace S :=
    (isClosed_eq a.cast_cont continuous_const).locallyCompactSpace
  have cover : ⋃ n, (Subtype.val : S → H) ⁻¹' (orbit '' compactCovering H n) = univ := by
    rw [← preimage_iUnion, ← image_iUnion, iUnion_compactCovering, image_univ]
    exact eq_univ_of_forall fun y => (a.cast _).mp y.2
  obtain ⟨n,⟨y,hy⟩,h⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => ((isCompact_compactCovering H n).image a.orb_cont).isClosed.preimage
      continuous_subtype_val) cover
  obtain ⟨g,rfl⟩ := (a.cast _).mp hy
  obtain ⟨_,mem,sub⟩ := (mem_nhds_subtype ..).mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨g,_,isCompact_compactCovering H n,?_⟩
  filter_upwards [mem] with y hy he using @sub ⟨y,he⟩ hy

theorem isolates [IsTopologicalGroup H] [IsTopologicalGroup L] :
    ∀ᶠ z in 𝓝 (1 : L), r z = r 1 → z = 1 := by
  obtain ⟨g,K,k,covers⟩ := a.baire
  obtain ⟨e,F,d,one,cast,jac⟩ := a.charts g
  obtain ⟨fg,p⟩ := jac _ d one
  obtain ⟨u,_,_,ug,_,eq⟩ := p
  let N x := i (e.q x)⁻¹ * x
  let U := e.dom ∩ (N ⁻¹' u.source)
  have cont : ContinuousOn N e.dom :=
    (a.inc_cont.comp_continuousOn e.cont.inv).mul continuousOn_id
  have closed : IsClosed (orbit '' (K \ U)) :=
    ((k.diff (cont.isOpen_inter_preimage e.op u.open_source)).image a.orb_cont).isClosed
  have notin : orbit g ∉ orbit '' (K \ U) := by
    rintro ⟨x,⟨_,hx⟩,he⟩
    obtain ⟨t,rfl⟩ := (a.stabilizer ..).mp he.symm
    have n : N (i t * g) = g := by
      unfold N; rw [e.q_mul _ _ d,one,mul_one,map_inv,inv_mul_cancel_left]
    exact hx ⟨e.stable _ _ d, show N _ ∈ u.source by rwa [n]⟩
  have mul : Tendsto (fun z => i z * g) (𝓝 1) (𝓝 g) := by
    simpa using! (a.inc_cont.mul (continuous_const (y := g))).tendsto 1
  have tends : Tendsto (fun z => F (i z * g)) (𝓝 1) (𝓝 (orbit g)) := by
    rw [← fg]
    exact (jac _ d one).2.continuousAt.tendsto.comp mul
  filter_upwards [tends.eventually covers, tends.eventually (closed.isOpen_compl.eventually_mem notin),
    mul.eventually (u.open_source.eventually_mem ug)] with z cov not src hz
  have q : e.q (i z * g) = z := by rw [e.q_mul _ _ d,one,mul_one]
  obtain ⟨x,hx,h⟩ := cov ((cast _ (e.stable _ _ d)).trans ((congrArg _ q).trans hz))
  have xu : x ∈ U := not_not.mp fun hn => not ⟨x,⟨hx,hn⟩,h⟩
  have n : e.q (N x) = 1 := (e.q_mul _ _ xu.1).trans (inv_mul_cancel _)
  have h' : F (N x) = F (i z * g) :=
    (jac _ (e.stable _ _ xu.1) n).1.trans ((a.act ..).trans h)
  have xz : N x = i z * g :=
    u.injOn xu.2 src ((eq xu.2).symm.trans (h'.trans (eq src)))
  rwa [← q, ← xz]

end Ribbon

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.LocalRibbon -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open XL.Auto
open scoped Matrix.Norms.Operator

variable {K : Type} [NontriviallyNormedField K] [ProperSpace K]

private theorem Drift.eye {M G L : Type}
    [NormedRing M] [NormedAlgebra K M] [FiniteDimensional K M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup L] [TopologicalSpace L]
    (d : Drift K M) {u : G →* M} (hu : IsOpenEmbedding u)
    {i : L →* G} (hi : IsEmbedding i)
    (fixed : ∀ g, d.a (u g) = u g ↔ ∃ t, i t = g)
    (g₀ : G) :
    ∃ e : Eye i, g₀ ∈ e.dom ∧ e.q g₀ = 1 ∧
      ∀ g ∈ e.dom, u (i (e.q g)) = d.proj (u (g*g₀⁻¹)) := by
  let p (g) := d.proj (u (g*g₀⁻¹))
  have pc : Continuous p := d.proj.continuous_of_finiteDimensional.comp
    (hu.continuous.comp (continuous_id.mul continuous_const))
  let S := p ⁻¹' range u
  have ex (g) (hg : g ∈ S) : ∃ t, u (i t) = p g := by
    obtain ⟨x,hx⟩ := hg
    obtain ⟨t,rfl⟩ := (fixed x).mp (by rw [hx]; exact d.fixed _)
    exact ⟨t,hx⟩
  choose! q eq using ex
  have pm (t g) (hg : g ∈ S) : u (i (t*q g)) = p (i t * g) := by
    rw [map_mul,map_mul,eq _ hg]
    unfold p
    rw [mul_assoc,map_mul u (i t),d.proj_mul ((fixed _).mpr ⟨t,rfl⟩)]
  have stable (t g) (hg : g ∈ S) : i t * g ∈ S := ⟨_,pm t g hg⟩
  have one : u (i 1) = p g₀ := by simp [p,d.proj_one,-map_mul]
  have base : g₀ ∈ S := ⟨_,one⟩
  have emb := hu.isEmbedding.comp hi
  let e : Eye i := {
    dom := S
    q := q
    op := hu.isOpen_range.preimage pc
    cont := emb.continuousOn_iff.mpr (pc.continuousOn.congr fun _ hg => eq _ hg)
    stable := stable
    q_mul := fun t g hg => emb.injective ((eq _ (stable t g hg)).trans (pm t g hg).symm)
  }
  exact ⟨e,base,emb.injective ((eq _ base).trans one.symm),eq⟩

variable {R S : Type} [NormedCommRing R] [NormedCommRing S]
    [ProperSpace R] [ProperSpace S]

theorem matOpen : IsOpenEmbedding (GL2.mat (R := R)) := by
  have hu : IsOpenEmbedding (Units.val (α := R)) := Units.isOpenEmbedding_val
  have hdet : Continuous (Matrix.det : Pane R → R) := continuous_id.matrix_det
  have hr : Set.range (GL2.mat (R := R)) = Matrix.det ⁻¹' Set.range (Units.val (α := R)) := by
    ext M
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨GL2.det g, by rw [← GL2.det_mat]⟩
    · rintro ⟨u, hu'⟩
      refine ⟨⟨M 0 0, M 0 1, M 1 0, M 1 1, ?_⟩, ?_⟩
      · rw [← Matrix.det_fin_two, ← hu']; exact u.isUnit
      · ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hopen : IsOpen (Set.range (GL2.mat (R := R))) := hr ▸ hu.isOpen_range.preimage hdet
  let v : Set.range (GL2.mat (R := R)) → GL2 R := fun z => z.property.choose
  have w (z : Set.range (GL2.mat (R := R))) : GL2.mat (v z) = z.1 := z.property.choose_spec
  have ha : Continuous (fun z => (v z).a) := by simpa [← GL2.mat_00, w] using continuous_subtype_val.matrix_elem 0 0
  have hb : Continuous (fun z => (v z).b) := by simpa [← GL2.mat_01, w] using continuous_subtype_val.matrix_elem 0 1
  have hc : Continuous (fun z => (v z).c) := by simpa [← GL2.mat_10, w] using continuous_subtype_val.matrix_elem 1 0
  have hd : Continuous (fun z => (v z).d) := by simpa [← GL2.mat_11, w] using continuous_subtype_val.matrix_elem 1 1
  have hdu : Continuous (fun z => GL2.det (v z)) :=
    hu.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def, ← GL2.det_mat, w] using hdet.comp continuous_subtype_val)
  have hi : Continuous (fun z => GL.invdet (v z)) := Units.continuous_val.comp hdu.inv
  have cv : Continuous v := GL.embedding_coords.continuous_iff.mpr (ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk hi))))
  have hemb : IsEmbedding (GL2.mat (R := R)) :=
    IsEmbedding.subtypeVal.comp (.of_leftInverse (fun x => GL2.mat_injective (w ⟨GL2.mat x, x, rfl⟩)) cv
      (GL2.continuous_mat.subtype_mk _))
  exact ⟨hemb, hopen⟩

omit [ProperSpace R] in
theorem glmap_emb {i : S →+* R} (h : IsEmbedding i) : IsEmbedding (GL2.map i) := by
  have m : IsEmbedding (i.mapMatrix : Pane S → Pane R) :=
    IsEmbedding.piMap fun _ => IsEmbedding.piMap fun _ => h
  apply IsEmbedding.of_comp (GL2.continuous_map h.continuous) GL2.continuous_mat
  have e : GL2.mat ∘ GL2.map i = i.mapMatrix ∘ GL2.mat := funext fun g => GL2.mat_map ..
  rw [e]
  exact m.comp matOpen.isEmbedding

variable [NormedAlgebra K R] [FiniteDimensional K R] [CharZero K] [JacGround K] [VectorJac K]
    {i : S →+* R} {σ : R →+* R} {n : ℕ} {p : Reed S} {δ : GL2 R} {k : ℕ}

theorem Sail.ribbon (s : Sail i σ n) (hi : IsEmbedding i) (cσ : Continuous σ)
    (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
    (hK : ∀ c, σ (algebraMap K R c) = algebraMap K R c)
    (hk : 0 < k) (μ : Measure (GL2 R)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    Ribbon μ (fun x => traceDet (bfold (GL2.map σ) n x)) (whirl σ δ) (p.inc i)
      (fun t => traceDet (GL2.map i ((t : GL2 S) ^ (k*n) * p.mat)))
      ‖(s.drift hδ K hK).vol k‖ := by
  have emb : IsEmbedding (p.inc i) :=
    (glmap_emb hi).comp IsInducing.subtypeVal.isEmbedding
  refine ⟨continuous_traceDet.comp (continuous_bfold (GL2.continuous_map cσ) n),
    continuous_whirl _ cσ _, emb.continuous,
    continuous_traceDet.comp ((glmap_emb hi).continuous.comp
      ((continuous_subtype_val.pow _).mul continuous_const)),
    (fun y => by simpa using s.fiber hδ y), s.stabilizer hδ, ?_⟩
  intro g₀
  let d := s.drift hδ K hK
  obtain ⟨e,dom,one,eq⟩ := d.eye matOpen emb
    (fun g => (bend_fixed ..).trans (s.fixed_whirl hδ g)) g₀
  let F (x) := whirl σ (p.inc i (e.q x) ^ k * δ) x
  refine ⟨e,F,dom,one, ?_, ?_⟩
  · intro x _
    dsimp only [F,whirl]
    rw [bfold_traceDet_action σ s.period, s.radial hδ]
  · intro x hx hq
    refine ⟨by simp [F,hq], ?_⟩
    let α : GL2 R →* GL2 R := (MulAut.conj δ).toMonoidHom.comp (GL2.map σ)
    refine pulse_orbit GL2.mat matOpen μ d.proj d.a.toLinearMap
      d.proj_one (fun _ => d.proj_mul (d.fixed _)) d.fixed α
      (fun g => (bend_mat ..).symm) δ g₀ x k (d.vol_ne_zero hk) F
      (by rw [← eq x hx,hq,map_one,map_one]) ?_
    filter_upwards [e.op.eventually_mem hx] with g hg
    rw [← eq g hg, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    change g⁻¹ * (_ * δ) * GL2.map σ g =
      g⁻¹ * _ * (δ * GL2.map σ g * δ⁻¹) * δ
    simp [mul_assoc]

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.FiberRow -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

private theorem recode {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [MeasurableSpace H] {μ : Measure H} {χ : H → P} {o : H → H} {i : L →* H}
    {r : L → P} {c} (h : Ribbon μ χ o i r c) {f : P → Q} (cf : Continuous f)
    (inj : Function.Injective f) {r' : L → Q} (eq : ∀ x, f (r x) = r' x) :
    Ribbon μ (f ∘ χ) o i r' c where
  cast_cont := cf.comp h.cast_cont
  orb_cont := h.orb_cont
  inc_cont := h.inc_cont
  rad_cont := (cf.comp h.rad_cont).congr eq
  cast y := by rw [Function.comp_apply,← eq, inj.eq_iff, h.cast]
  stabilizer := h.stabilizer
  charts g := by
    obtain ⟨e,u,d,one,a,b⟩ := h.charts g
    exact ⟨e,u,d,one, fun x hx => (congrArg f (a x hx)).trans (eq _), b⟩

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

variable {t : Flight F E}

def Token.radial (q : Token t) (r : Row) (x : (q.loc r).torus) : B E r × B E r :=
  Prod.map (B.map r t.i) (B.map r t.i) (traceDet ((x : GL2 (B F r)) ^ t.d * (q.loc r).mat))

namespace Side

variable (s : Side t K)

def castB (r : Row) (x : GL2 (B K r)) : B E r × B E r :=
  Prod.map (B.map r s.j) (B.map r s.j) (traceDet (bfold (GL2.map (B.map r s.σ)) s.n x))

theorem baseB (r : Row) (x) : B.map r s.j (B.map r s.i x) = B.map r t.i x := by
  apply B.ext; intro a
  simp
  congr 1
  apply XL.Seed.Emb.ext; intro y
  simp [s.base]

theorem solvesB_of_cast (q : Token t) (r : Row) {x} (h : s.castB r x = q.radial r 1) :
    ∃ δ, s.SolvesB q r δ := by
  have he : traceDet (bfold (GL2.map (B.map r s.σ)) s.n x) =
      traceDet (GL2.map (B.map r s.i) (q.loc r).mat) := by
    apply Function.Injective.prodMap (B.map_isometry r s.j).injective
      (B.map_isometry r s.j).injective
    rw [← castB,h,Token.radial,traceDet_map]; simp [Prod.map,s.baseB]
  obtain ⟨_,h'⟩ := (s.sailB r).center _ he
  exact ⟨_,h'⟩

private theorem scalar (r : Row) (c) : B.map r s.σ (algebraMap (Ground r) (B K r) c) =
    algebraMap (Ground r) (B K r) c := by apply B.ext; intro a; simp

variable {q : Token t} {δ} (h : s.Solves q δ)

include h in
theorem fiber_row :
    ∃ D : ℚ, D ≠ 0 ∧ ∀ r,
      Ribbon Measure.haar (s.castB r) (whirl (B.map r s.σ) (GL2.map (B.diag r) δ))
        ((q.loc r).inc (B.map r s.i)) (q.radial r) ‖(D : Ground r)‖ := by
  let d := s.sail.drift h ℚ s.σ.map_rat_algebraMap
  refine ⟨d.vol s.k,d.vol_ne_zero s.kpos,fun r => ?_⟩
  have : JacGround (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
  have : VectorJac (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
  let e := (s.sailB r).drift (s.solves_block h r) (Ground r) (s.scalar r)
  have eq : ((d.vol s.k : ℚ) : Ground r) = e.vol s.k := by
    rw [← eq_ratCast (algebraMap ℚ (Ground r))]
    let b := Module.finBasis ℚ K
    refine d.map_vol e _ (B.diag r).mapMatrix.toAddMonoidHom ?_ ?_
      (b.matrix _ _) ((B.basis r b).matrix _ _) ?_ s.k
    · exact map_bend _ _ _ (fun x => (B.map_diag ..).symm)
    · intro c x
      ext i j
      simp [RingHom.mapMatrix_apply, B.diag_qsmul]
    · rintro ⟨i,j,k⟩
      simp [Module.Basis.matrix_apply, RingHom.mapMatrix_apply, B.basis_apply]
  rw [eq]
  have emb := (B.map_isometry r s.j).isEmbedding
  refine recode ((s.sailB r).ribbon (B.map_isometry _ _).isEmbedding (B.continuous_map ..)
    (s.solves_block h r) (s.scalar r) s.kpos Measure.haar)
    (emb.continuous.prodMap emb.continuous) (emb.injective.prodMap emb.injective) ?_
  intro x
  simp only [traceDet_map, Token.radial,s.kn,Prod.map,s.baseB]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Gallery -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {ι : Type} [Fintype ι] {L H P : ι → Type}
    [∀ j, CommGroup (L j)] [∀ j, TopologicalSpace (L j)]
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
    {i : ∀ j, L j →* H j}

def Eye.pi (e : ∀ j, Eye (i j)) : Eye (MonoidHom.piMap i) where
  dom := {x | ∀ j, x j ∈ (e j).dom}
  q x j := (e j).q (x j)
  op := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (e j).op.preimage (continuous_apply j)
  cont := continuousOn_pi.mpr fun j =>
    (e j).cont.comp (continuous_apply j).continuousOn fun _ h => h j
  stable _ _ h j := (e j).stable _ _ (h j)
  q_mul _ _ h := funext fun j => (e j).q_mul _ _ (h j)

variable [∀ j, TopologicalSpace (P j)] [∀ j, IsTopologicalGroup (H j)]
    [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
    [∀ j, LocallyCompactSpace (H j)] [∀ j, SecondCountableTopology (H j)]
    {χ : ∀ j, H j → P j} {orbit : ∀ j, H j → H j} {r : ∀ j, L j → P j}
    {μ : ∀ j, Measure (H j)} [∀ j, (μ j).IsHaarMeasure] {c : ι → ℝ}

theorem Ribbon.pi (m : Measure (∀ j, H j)) [m.IsHaarMeasure]
    (a : ∀ j, Ribbon (μ j) (χ j) (orbit j) (i j) (r j) (c j)) :
    Ribbon m (Pi.map χ) (Pi.map orbit) (MonoidHom.piMap i) (Pi.map r) (∏ j, c j) where
  cast_cont := continuous_pi fun j => (a j).cast_cont.comp (continuous_apply j)
  orb_cont := continuous_pi fun j => (a j).orb_cont.comp (continuous_apply j)
  inc_cont := continuous_pi fun j => (a j).inc_cont.comp (continuous_apply j)
  rad_cont := continuous_pi fun j => (a j).rad_cont.comp (continuous_apply j)
  cast y := by
    constructor
    · intro h
      choose g hg using fun j => ((a j).cast (y j)).mp (congrFun h j)
      exact ⟨g, funext hg⟩
    · rintro ⟨g,rfl⟩
      exact funext fun j => (a j).on_orbit (g j)
  stabilizer x y := by
    constructor
    · intro h
      choose t ht using fun j => ((a j).stabilizer (x j) (y j)).mp (congrFun h j)
      exact ⟨t, funext ht⟩
    · rintro ⟨t,rfl⟩
      exact funext fun j => ((a j).act (t j) (x j)).symm
  charts g := by
    choose e F hd hq he hf using fun j => (a j).charts (g j)
    refine ⟨Eye.pi e,Pi.map F,hd,funext hq,
      (fun x h => funext fun j => he j _ (h j)), fun x h one => ?_⟩
    have l j := hf j _ (h j) (congrFun one j)
    refine ⟨funext (fun j => (l j).1), ?_⟩
    rw [Measure.isMulLeftInvariant_eq_smul m (Measure.pi μ)]
    exact (Pulse.pi fun j => (l j).2).smul ↑(m.haarScalarFactor (Measure.pi μ))

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Head -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

variable {t : Flight F E}

abbrev Hall (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  ∀ r : S, GL2 (B K r)

abbrev Param (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  ∀ r : S, B K r × B K r

def head (K : Type) [Field K] [NumberField K] (S : Finset Row) : GL2 (Ade K) →* Hall K S :=
  MonoidHom.pi (fun r => Ade.getG r)

abbrev Deck (q : Token t) (S : Finset Row) :=
  ∀ r : S, (q.loc r).torus

def radial (q : Token t) (S : Finset Row) : Deck q S → Param E S :=
  Pi.map (fun r => q.radial r)

namespace Side

variable (s : Side t K) (S : Finset Row)

def castH : Hall K S → Param E S := Pi.map (fun r => s.castB r)

def orbitH (δ : GL2 K) : Hall K S → Hall K S :=
  Pi.map (fun r => whirl (B.map r s.σ) (B.diagG r δ))

def inc (q : Token t) : Deck q S →* Hall K S :=
  MonoidHom.piMap (fun r => (q.loc r).inc (B.map _ s.i))

theorem ribbon {q δ} (h : s.Solves q δ) :
    ∀ᶠ A in atTop, ∀ (μ : Measure (Hall K A)) [μ.IsHaarMeasure],
      Ribbon μ (s.castH A) (s.orbitH A δ) (s.inc A q) (radial q A) 1 := by
  obtain ⟨D,hd,r⟩ := s.fiber_row h
  filter_upwards [Ade.rational_pf hd] with A hA μ _
  have e : ∏ a : A, ‖(D : Ground a)‖ = 1 :=
    (Finset.prod_attach A _).trans hA
  rw [← e]
  exact Ribbon.pi μ (fun a : A => r a)

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Radial -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L P : Type} [One L] [TopologicalSpace L] [MeasurableSpace L]
  [TopologicalSpace P]



def Radial (ν : Measure L) (r : L → P) (I : (P → ℂ) → ℂ) (d : ℂ) : Prop :=
  ∃ D : C_c(L, ℂ), D 1 = d ∧ (∀ z ∈ tsupport D, r z = r 1 → z = 1) ∧
    ∃ U ∈ 𝓝 (r 1), ∀ p, Continuous p → Function.support p ⊆ U →
      I p = ∫ z, D z * p (r z) ∂ν

namespace Radial

variable {ν : Measure L} {r : L → P} {I J : (P → ℂ) → ℂ} {d d' : ℂ}

theorem zero : Radial ν r (fun _ => 0) 0 := by
  refine ⟨0,rfl,?_,univ,univ_mem,?_⟩ <;> simp

theorem congr_near (h : Radial ν r I d) {U} (hu : U ∈ 𝓝 (r 1))
    (he : ∀ p, Continuous p → Function.support p ⊆ U → I p = J p) : Radial ν r J d := by
  obtain ⟨D,e,m,V,hv,l⟩ := h
  exact ⟨D,e,m,U ∩ V, inter_mem hu hv, fun p pc ps =>
    (he p pc (ps.trans inter_subset_left)).symm.trans (l p pc (ps.trans inter_subset_right))⟩

theorem congr (h : Radial ν r I d) (he : ∀ p, Continuous p → I p = J p) :
    Radial ν r J d := h.congr_near univ_mem fun p pc _ => he p pc

theorem scale (h : Radial ν r I d) (c : ℂ) : Radial ν r (fun p => c * I p) (c*d) := by
  obtain ⟨D,rfl,m,U,hu,l⟩ := h
  refine ⟨c • D,rfl, fun z hz => m z (tsupport_smul_subset_right (fun _ => c) D hz),
    U,hu, fun p pc ps => ?_⟩
  simp [l p pc ps, mul_assoc,integral_const_mul]

variable [OpensMeasurableSpace L] [IsFiniteMeasureOnCompacts ν]

theorem add (h : Radial ν r I d) (h' : Radial ν r J d') (cr : Continuous r) :
    Radial ν r (fun p => I p + J p) (d+d') := by
  obtain ⟨C,rfl,m,U,hu,l⟩ := h
  obtain ⟨D,rfl,m',V,hv,l'⟩ := h'
  refine ⟨C+D,rfl, ?_,U∩V,inter_mem hu hv,fun p pc ps => ?_⟩
  · intro z hz
    rcases tsupport_add C D hz with hz|hz
    · exact m z hz
    · exact m' z hz
  have cc : Continuous (fun z => p (r z)) := pc.comp cr
  simp [l p pc (ps.trans inter_subset_left), l' p pc (ps.trans inter_subset_right), add_mul,
    integral_add (μ := ν) (Fog.mul_integrable C cc) (Fog.mul_integrable D cc)]

variable [T2Space P] [LocallyCompactSpace P] [ν.IsOpenPosMeasure]

theorem eq_zero (h : Radial ν r (fun _ => 0) d) (cr : Continuous r) : d = 0 := by
  by_contra hd
  obtain ⟨D,e,m,U,hu,l⟩ := h.scale d⁻¹
  rw [inv_mul_cancel₀ hd] at e
  let K := tsupport D ∩ {z | (D z).re ≤ 0}
  have ko : IsOpen (r '' K)ᶜ :=
    ((D.hasCompactSupport.isCompact.inter_right (isClosed_le (by fun_prop) continuous_const)).image cr).isClosed.isOpen_compl
  have one : r 1 ∈ interior U ∩ (r '' K)ᶜ := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hu, ?_⟩
    rintro ⟨z,⟨hz,hn⟩,hz'⟩
    norm_num [m z hz hz',e] at hn
  obtain ⟨w,e',_,s,n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
    (isOpen_interior.inter ko) (singleton_subset_iff.mpr one)
  have e' : w (r 1) = 1 := e' rfl
  have p : Continuous (fun y => (w y : ℂ)) := by fun_prop
  have l' := l _ p fun y hy => interior_subset
    (s (subset_tsupport _ (show w y ≠ 0 by simpa using hy))).1
  let f := fun z => D z * (w (r z) : ℂ)
  have fs : HasCompactSupport f := D.hasCompactSupport.mul_right
  have ne : 0 < ∫ z, RCLike.re (f z) ∂ν := by
    change 0 < ∫ z, (f z).re ∂ν
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (by unfold f; fun_prop) (fs.comp_left Complex.zero_re) ?_ (by simp [f,e,e'])
    intro z
    by_cases hz : w (r z) = 0
    · simp [f,hz]
    by_cases hn : D z = 0
    · simp [f,hn]
    have re : 0 < (D z).re := not_le.mp fun hle =>
      (s (subset_tsupport _ hz)).2 ⟨z,⟨subset_tsupport _ hn,hle⟩,rfl⟩
    simpa [f] using mul_nonneg re.le (n (r z)).1
  have iz : ∫ z, f z ∂ν = 0 := l'.symm.trans (mul_zero _)
  rw [integral_re (show Integrable f ν from Fog.mul_integrable D (p.comp cr)), iz, map_zero] at ne
  exact lt_irrefl _ ne

theorem unique (h : Radial ν r I d) (h' : Radial ν r I d') (cr : Continuous r) : d = d' := by
  have j := h.add (h'.scale (-1)) cr
  simp only [neg_one_mul, add_neg_cancel] at j
  exact sub_eq_zero.mp (j.eq_zero cr)

end Radial

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Density -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

variable {P : Type} [TopologicalSpace P] [MeasurableSpace H]


def Curtain {Λ : Type} (ℓ : Λ → L) (w : C_c(L, ℂ)) : Prop :=
  ∀ z, HasSum (fun t => w (ℓ t * z)) 1

namespace Ribbon

variable {μ : Measure H} {χ : H → P} {orbit : H → H} {i : L →* H}
    {r : L → P} (a : Ribbon μ χ orbit i r 1)
include a

variable [IsTopologicalGroup L] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H]
    [μ.IsHaarMeasure] [T2Space P]

private theorem localize (g₀ : H) :
    ∃ U ∈ 𝓝 (orbit g₀), ∀ f : C_c(H, ℂ), tsupport f ⊆ U →
      ∃ (e : Eye i) (ψ : C_c(H, ℂ)),
        tsupport ψ ⊆ e.dom ∧ (∀ z ∈ e.q '' tsupport ψ, r z = r 1 → z = 1) ∧
        (∀ g, ψ (i (e.q g)⁻¹ * g) = f (orbit g)) ∧
        ∀ p, Continuous p →
          ∫ x, f x * p (χ x) ∂μ = ∫ g, ψ g * p (r (e.q g)) ∂μ := by
  obtain ⟨e,F,d,one,cc,jac⟩ := a.charts g₀
  have nhds : ∀ᶠ g in 𝓝 g₀, g ∈ e.dom ∧ (r (e.q g) = r 1 → e.q g = 1) :=
    (e.op.eventually_mem d).and ((e.cont.continuousAt (e.op.mem_nhds d)).eventually
      (by rw [one]; exact a.isolates))
  obtain ⟨u,j,tide,src,_,fu,small⟩ := (jac _ d one).2.small nhds
  have dom : u.source ⊆ e.dom := fun _ h => (small h).1
  have cast (x) (hx : x ∈ u.source) : χ (u x) = r (e.q x) := by
    rw [← fu hx]; exact cc _ (dom hx)
  have base (x) (hx : x ∈ u.source) (h : e.q x = 1) :
      u x = orbit x ∧ j x = 1 :=
    ⟨(fu hx).symm.trans (jac _ (dom hx) h).1,
      ((jac _ (dom hx) h).2.unique ⟨_,_,tide,hx,rfl,fu⟩).symm⟩
  rw [← (base _ src one).1]
  refine ⟨_,u.open_target.mem_nhds (u.map_source src), ?_⟩
  intro f hs
  have k := f.hasCompactSupport.isCompact.image_of_continuousOn (u.continuousOn_symm.mono hs)
  have sub : u.symm '' tsupport f ⊆ u.source := image_subset_iff.mpr fun _ h => u.map_target (hs h)
  have ct : ContinuousOn (fun g => (j g : ℂ) * f (u g)) u.source :=
    (Complex.continuous_ofReal.comp_continuousOn tide.cont).mul (f.continuous.comp_continuousOn u.continuousOn)
  obtain ⟨ψ,eq,kψ⟩ := Fog.extend u.open_source ct k sub fun x hx hn =>
    ⟨_,subset_tsupport _ (right_ne_zero_of_mul hn),u.left_inv hx⟩
  have s := kψ.trans sub
  refine ⟨e,ψ,s.trans dom,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (small (s hx)).2
  · intro g
    let n := i (e.q g)⁻¹ * g
    change ψ n = _
    by_cases hn : n ∈ u.source
    · have gd := (e.mem ..).mp (dom hn)
      have b := base n hn ((e.q_mul _ g gd).trans (inv_mul_cancel _))
      rw [eq hn]
      change (j n : ℂ) * f (u n) = _
      rw [b.1,b.2,Complex.ofReal_one,one_mul, show orbit n = _ from a.act ..]
    · have : ψ n = 0 := not_not.mp fun h => hn (s (subset_tsupport _ h))
      rw [this]
      symm
      by_contra h
      apply hn
      let x := u.symm (orbit g)
      have tgt := hs (subset_tsupport _ h)
      have hx : x ∈ u.source := u.map_target tgt
      have ux : u x = orbit g := u.right_inv tgt
      have qx := (small hx).2 (by rw [← cast _ hx,ux,a.on_orbit])
      obtain ⟨t,tx⟩ := (a.stabilizer x g).mp (((base x hx qx).1).symm.trans ux)
      have nx : n = x := by
        unfold n
        rw [← tx,e.q_mul _ _ (dom hx),qx,mul_one,map_inv,inv_mul_cancel_left]
      rwa [nx]
  · intro p pc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := u.target) (f := fun x => f x * _),
        tide.integral (show Continuous (fun x => f x * p (χ x)) from
          f.continuous.mul (pc.comp a.cast_cont)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := u.source)
          (f := fun g => ψ g * _)]
    · refine setIntegral_congr_fun u.open_source.measurableSet fun x hx => ?_
      simp [eq hx,cast _ hx,mul_assoc]
    · exact fun x hx => not_not.mp fun h => hx (s (subset_tsupport _ (left_ne_zero_of_mul h)))
    · exact fun x hx => not_not.mp fun h => hx (hs (subset_tsupport _ (left_ne_zero_of_mul h)))

variable [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L]




theorem density (ν : Measure L) [ν.IsHaarMeasure] {Λ : Type} {ℓ : Λ → L} {w : C_c(L, ℂ)}
    (hw : Curtain ℓ w) (f : C_c(H, ℂ)) :
    ∃ b : C_c(H, ℂ), (∀ g, HasSum (fun t => b (i (ℓ t) * g)) (f (orbit g))) ∧
      Radial ν r (fun p => (∫ z, w z ∂ν) * ∫ x, f x * p (χ x) ∂μ) (∫ g, b g ∂μ) := by
  induction f using Fog.induction with
  | zero => exact ⟨0,fun g => hasSum_zero, by simpa using (Radial.zero (ν := ν) (r := r))⟩
  | @add f f' h h' =>
    obtain ⟨b,u,v⟩ := h
    obtain ⟨b',u',v'⟩ := h'
    refine ⟨b+b', fun g => (u g).add (u' g), ?_⟩
    simp only [CompactlySupportedContinuousMap.add_apply,
      integral_add (μ := μ) b.integrable b'.integrable]
    refine (v.add v' a.rad_cont).congr fun p pc => ?_
    have cp : Continuous (fun x => p (χ x)) := pc.comp a.cast_cont
    simp [add_mul,integral_add (μ := μ) (Fog.mul_integrable f cp) (Fog.mul_integrable f' cp),mul_add]
  | loc y =>
    by_cases hy : χ y = r 1
    · obtain ⟨g₀,rfl⟩ := (a.cast _).mp hy
      obtain ⟨U,u,loc⟩ := a.localize g₀
      refine ⟨U,u,fun f hs => ?_⟩
      obtain ⟨e,ψ,s,isol,read,change⟩ := loc f hs
      obtain ⟨D,b,sd,db,eq,push⟩ := e.distribute a.inc_cont ν μ w ψ s
      refine ⟨b, ?_, D,db,fun z h => isol z (sd h), univ,univ_mem,?_⟩
      · intro g
        simp_rw [eq,read,a.act]
        by_cases hz : f (orbit g) = 0
        · simp [hz]
        · rw [← read] at hz
          have d := (e.mem ..).mp (s (subset_tsupport _ hz))
          simp_rw [e.q_mul _ _ d]
          simpa only [one_mul] using (hw (e.q g)).mul_right (f (orbit g))
      · intro p pc _
        simp only [change p pc]
        exact (push (fun z => p (r z)) (pc.comp a.rad_cont)).symm
    · obtain ⟨U,V,u,v,yU,one,dis⟩ := t2_separation hy
      refine ⟨_, (u.preimage a.cast_cont).mem_nhds yU, ?_⟩
      intro f hs
      refine ⟨0, fun g => ?_, ?_⟩
      · have z : f (orbit g) = 0 := not_not.mp fun h =>
          disjoint_left.mp dis (show χ _ ∈ U from hs (subset_tsupport _ h)) (by rwa [a.on_orbit])
        rw [z]; exact hasSum_zero
      · simp only [CompactlySupportedContinuousMap.zero_apply,integral_zero]
        refine Radial.zero.congr_near (v.mem_nhds one) fun p _ sp => ?_
        have van (x) : f x * p (χ x) = 0 := not_not.mp fun h =>
          disjoint_left.mp dis (show χ _ ∈ U from hs (subset_tsupport _ (left_ne_zero_of_mul h)))
            (sp (right_ne_zero_of_mul h))
        simp [van]

end Ribbon

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Zone -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped Pointwise


structure Zone (V : Subgroup G) (π : G →* H) : Prop where
  op : IsOpen (V : Set G)
  cont : Continuous π
  compact : IsCompact {x ∈ V | π x = 1}
  split : ∃ i : H → G, Continuous i ∧ ∀ y, i y ∈ V ∧ π (i y) = y

namespace Zone

variable {V : Subgroup G} {π : G →* H} (z : Zone V π)
include z

theorem surj (y) : ∃ x ∈ V, π x = y := by
  obtain ⟨_,_,h⟩ := z.split; exact ⟨_,h y⟩

variable [IsTopologicalGroup G]

theorem precompact {K} (k : IsCompact K) : IsCompact ((V : Set G) ∩ π ⁻¹' K) := by
  obtain ⟨i,c,h⟩ := z.split
  have eq : (V : Set G) ∩ π ⁻¹' K = {x ∈ V | π x = 1} * (i '' K) := by
    ext x
    constructor
    · rintro ⟨xv,xk⟩
      exact ⟨x * (i (π x))⁻¹, ⟨V.mul_mem xv (V.inv_mem (h _).1), by simp [(h _).2]⟩,
        _, mem_image_of_mem _ (show π x ∈ K from xk), inv_mul_cancel_right ..⟩
    · rintro ⟨x,⟨xv,xk⟩,_,⟨y,yk,rfl⟩,rfl⟩
      exact ⟨V.mul_mem xv (h y).1, by simpa [xk,(h y).2]⟩
  rw [eq]; exact z.compact.mul (k.image c)

theorem lift [T2Space G] (f : C_c(H, ℂ)) :
    ∃ g : C_c(G, ℂ), Function.support g ⊆ (V : Set G) ∧ ∀ x ∈ V, g x = f (π x) := by
  obtain ⟨g,e,s⟩ := Fog.extend z.op (f.continuous.comp z.cont).continuousOn
    (z.precompact f.hasCompactSupport.isCompact) inter_subset_left
    (fun _ xv h => ⟨xv,subset_tsupport _ h⟩)
  exact ⟨g,fun x h => (s (subset_tsupport _ h)).1,fun x xv => e xv⟩

omit [IsTopologicalGroup G] in
theorem descend [T2Space H] (g : C_c(G, ℂ))
    (inv : ∀ a ∈ V, π a = 1 → ∀ x, g (x*a) = g x) :
    ∃ f : C_c(H, ℂ), ∀ x ∈ V, g x = f (π x) := by
  obtain ⟨i,c,h⟩ := z.split
  have eq (x) (xv : x ∈ V) : g (i (π x)) = g x := by
    simpa using inv _ (V.mul_mem (V.inv_mem xv) (h (π x)).1) (by simp [(h _).2]) x
  refine ⟨⟨⟨_,g.continuous.comp c⟩,HasCompactSupport.of_support_subset_isCompact
    (g.hasCompactSupport.isCompact.image z.cont)
    (fun y hy => ⟨i y,subset_tsupport _ hy,(h y).2⟩)⟩,
    fun x xv => (eq x xv).symm⟩

variable [MeasurableSpace G] [MeasurableSpace H]

def projMeasure (V : Subgroup G) (π : G →* H) (μ : Measure G) : Measure H :=
  Measure.map π (μ.restrict (V : Set G))

variable [BorelSpace G] [BorelSpace H] (μ : Measure G)

omit [IsTopologicalGroup G] in
theorem integral {g : G → ℂ} (sg : Function.support g ⊆ (V : Set G))
    {f} (cf : Continuous f) (eq : ∀ x ∈ V, g x = f (π x)) :
    ∫ x, g x ∂μ = ∫ y, f y ∂projMeasure V π μ := by
  rw [projMeasure, integral_map z.cont.measurable.aemeasurable cf.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set G)) (f := g)
      (fun x hx => not_not.mp (mt (@sg x) hx))]
  exact setIntegral_congr_fun z.op.measurableSet fun x xv => eq x xv

omit [IsTopologicalGroup G] in
private theorem apply {A} (h : MeasurableSet A) :
    projMeasure V π μ A = μ ((V : Set G) ∩ π ⁻¹' A) := by
  rw [projMeasure,Measure.map_apply z.cont.measurable h,
    Measure.restrict_apply' z.op.measurableSet,inter_comm]

theorem haar [IsTopologicalGroup H] [T2Space H] [μ.IsHaarMeasure] :
    (projMeasure V π μ).IsHaarMeasure where
  lt_top_of_isCompact _ k := by
    rw [z.apply μ k.measurableSet]
    exact (z.precompact k).measure_lt_top
  open_pos A op ne := by
    obtain ⟨y,hy⟩ := ne
    obtain ⟨x,xv,rfl⟩ := z.surj y
    rw [z.apply μ op.measurableSet]
    exact ((z.op.inter (op.preimage z.cont)).measure_pos μ ⟨x,xv,hy⟩).ne'
  map_mul_left_eq_self y := by
    obtain ⟨x,xv,rfl⟩ := z.surj y
    ext A h
    rw [Measure.map_apply (measurable_const_mul _) h,
      z.apply μ (h.preimage (measurable_const_mul _)), z.apply μ h]
    conv_rhs => rw [← measure_preimage_mul μ x]
    congr 1
    ext
    simp [V.mul_mem_cancel_left xv]

end Zone

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Law -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


def Escapes (p : Ade E × Ade E) : Prop :=
  ∀ x : E, x ≠ 0 → p.1 ^ 2 ≠ Ade.diag (x + x⁻¹ + 2) * p.2


class Law : Prop where
  comparison {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E}
    {A : Amp (GL2 (Ade E))} {B : Amp (GL2 (Ade F))}
    {f : GL2 (Ade E) → ℂ} {g : GL2 (Ade F) → ℂ} {s : ℝ}
    (hs : 0 < s)
    (matchup : t.Matches A B)
    (hf : A.Has f) (hg : B.Has g)
    (levUp : Ade.rightLevel E A) (levDown : Ade.rightLevel F B)
    (escUp : ∀ x, f x ≠ 0 → Escapes (t.castUp x))
    (escDown : ∀ x, g x ≠ 0 → Escapes (t.castDown x)) :
    Kernel.tr (t.d * s) id g = t.d * Kernel.tr s (GL2.map (Ade.map t.job)) f

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Boom -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

abbrev Step := Multiplicative ℤ

def knob (K : Type) [Field K] [NumberField K] (a : ℝ) :
    Step →* (Ade K)ˣ where
  toFun m := Ade.dial K a ^ m.toAdd
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add]

theorem knob_scale (a : ℝ) (n : ℕ) (m : Step) :
    knob K (n*a) m = knob K a m ^ n := by
  have h : Ade.dial K (n*a) = Ade.dial K a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_one_mul,Ade.dial_add,ih,pow_succ]
  simp only [knob, MonoidHom.coe_mk, OneHom.coe_mk, h]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem map_dial (f : F →+* K) (a) : Ade.mapU f (Ade.dial F a) = Ade.dial K a := by
  apply Units.ext; apply Ade.ext; intro r
  cases r
  · apply B.ext; intro b
    simp [Ade.dial, Ade.mapU]
  · simp [Ade.dial, Ade.mapU, Ade.post_apply_of_ne]

theorem map_knob (f : F →+* K) (a m) : Ade.mapU f (knob F a m) = knob K a m := by
  change Ade.mapU f (Ade.dial F a ^ m.toAdd) = _
  rw [map_zpow,map_dial]
  rfl

def boom (K : Type) [Field K] [NumberField K] (a : ℝ) : Step →* GL2 (Ade K) :=
  scalar.comp (knob K a)

theorem boom_comm (a m) (x : (GL2 (Ade K))) : Commute (boom K a m) x := scalar_commute ..

theorem map_boom (f : F →+* K) (a m) : Ade.mapG f (boom F a m) = boom K a m := by
  change GL2.map _ (scalar _) = _
  rw [map_scalar]
  exact congrArg scalar (map_knob ..)

theorem wall_eq (a) (r : Latch K) :
    wall K a r = boom K a r.2 * Ade.diagG r.1 := wall_apply a r

theorem map_wall (f : F →+* K) (a) (r : Latch F) :
    Ade.mapG f (wall F a r) = wall K a (GL2.map f r.1,r.2) := by
  rw [wall_eq,map_mul,map_boom,Ade.mapG_diagG,wall_eq]

theorem map_id (x : Ade K) : Ade.map (RingHom.id _) x = x := by
  apply Ade.ext; intro r
  rw [Ade.map_apply,Side.block_id,RingHom.id_apply]

def expand (z : Ade E) (p : Ade E × Ade E) := (z * p.1,z^2 * p.2)

theorem continuous_expand (z : Ade E) : Continuous (expand z) := by unfold expand; fun_prop

namespace Side

variable (s : Side t K)

theorem period (x : Ade K) : (Ade.map s.σ)^[s.n] x = x := by
  apply Ade.ext; intro r
  have comm : Function.Semiconj (fun y : Ade K => y r) (Ade.map s.σ) (B.map r s.σ) :=
    fun y => Ade.map_apply ..
  exact (comm.iterate_right s.n x).trans ((s.sailB r).period _)

def cast (x : (GL2 (Ade K))) : Ade E × Ade E :=
  Prod.map (Ade.map s.j) (Ade.map s.j) (traceDet (bfold (Ade.mapG s.σ) s.n x))

theorem continuous_cast : Continuous s.cast :=
  ((Ade.continuous_map s.j).prodMap (Ade.continuous_map s.j)).comp
    (continuous_traceDet.comp (continuous_bfold (GL2.continuous_map (Ade.continuous_map s.σ)) s.n))

theorem cast_up (t : Flight F E) : (up t).cast = t.castUp := by
  funext x
  rw [cast, Prod.map_apply, show (up t).j = RingHom.id _ from rfl, map_id, map_id]
  rfl

theorem cast_down (t : Flight F E) : (down t).cast = t.castDown := by
  funext x
  rw [cast, show (down t).n = 1 from rfl, bfold_one, Flight.castDown, traceDet_map]
  rfl

theorem cast_whirl (x y : (GL2 (Ade K))) : s.cast (whirl (Ade.map s.σ) x y) = s.cast x :=
  congrArg (Prod.map (Ade.map s.j) (Ade.map s.j)) (bfold_traceDet_action _ s.period x y)

theorem cast_boom (a m) (x : (GL2 (Ade K))) :
    s.cast (boom K a m * x) = expand (knob E (s.n*a) m) (s.cast x) := by
  unfold cast
  dsimp only [boom,MonoidHom.coe_comp,Function.comp_apply]
  rw [bfold_scalar_mul,bfold_fixed,traceDet_scalar,← knob_scale,← map_knob s.j]
  · simp only [expand,Prod.map_apply,map_mul,map_pow]
    rfl
  · exact map_knob ..

theorem cast_diag (x : GL2 K) :
    s.cast (Ade.diagG x) = Prod.map (Ade.diag ∘ s.j) (Ade.diag ∘ s.j)
      (traceDet (bfold (GL2.map s.σ) s.n x)) := by
  have h := glmap_bfold s.σ (τ := Ade.map s.σ) Ade.diag
    (fun y => (Ade.map_diag ..).symm) s.n x
  unfold cast
  rw [← h, traceDet_map]
  simp only [Prod.map_apply',Ade.map_diag,Function.comp_apply]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Escape -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

theorem Escapes.root {b d : E} (hd : d ≠ 0) {z}
    (esc : Escapes (expand z (Ade.diag b, Ade.diag d))) (x : E) :
    x^2 ≠ -d + b*x := by
  intro h
  obtain ⟨y, rfl⟩ : ∃ y, b = x+y := ⟨_, (add_sub_cancel x b).symm⟩
  have : d = x*y := by linear_combination h
  subst d
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hd
  have r : (x+y)^2 = (x/y + (x/y)⁻¹ + 2) * (x*y) := by
    field_simp; ring
  apply esc (x/y) (div_ne_zero hx hy)
  dsimp only [expand]
  rw [mul_pow,← map_pow,r,map_mul]
  ring

namespace Side

variable (s : Side t K) (a : ℝ)


def sight (r : Latch K) (x : (GL2 (Ade K))) : (GL2 (Ade K)) := whirl (Ade.map s.σ) (wall K a r) x

theorem tag_of_escapes (r : Latch K) (x : (GL2 (Ade K))) (esc : Escapes (s.cast (s.sight a r x))) :
    ∃ q, s.Tagged q r.1 := by
  rw [sight,cast_whirl,wall_eq,cast_boom,cast_diag] at esc
  obtain ⟨b,d,h⟩ : ∃ b d, traceDet (bfold (GL2.map s.σ) s.n r.1) = (s.i b,s.i d) := by
    have h := bfold_traceDet_fixed _ s.sail.period r.1
    rw [Prod.map_apply',Prod.ext_iff] at h
    simp only [s.sail.fixed] at h
    obtain ⟨⟨b,hb⟩,d,hd⟩ := h
    exact ⟨b,d,Prod.ext hb.symm hd.symm⟩
  have hd : d ≠ 0 := by
    have hi : s.i d ≠ 0 := by
      rw [← show _ = s.i d from congrArg Prod.snd h]
      exact Units.ne_zero _
    simpa using hi
  simp only [h,Prod.map_apply,Function.comp_apply,s.base] at esc
  have irr := esc.root (by simpa using hd)
  have sep : b^2 + 4 * -d ≠ 0 := by
    intro he
    apply irr (t.i (b/2))
    rw [← map_pow,← map_neg,← map_mul,← map_add]
    congr 1
    linear_combination - he / 4
  rw [← map_neg] at irr
  refine ⟨⟨⟨-d,b,isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hd),isUnit_iff_ne_zero.mpr sep⟩,irr⟩,?_⟩
  rw [Tagged,h,traceDet_map,Reed.traceDet_mat]
  simp

theorem lower {q δ} (h : s.Tagged q δ) : δ.c ≠ 0 := by
  intro h0
  have hc (j) : (bfold (GL2.map s.σ) j δ).c = 0 := by
    induction j with
    | zero => rw [bfold_zero,one_c]
    | succ j ih => rw [bfold_succ,mul_c,ih,iterate_glmap,map_c,h0,map_zero,mul_zero,zero_mul,add_zero]
  rw [Tagged,traceDet_map,Reed.traceDet_mat,Prod.map_apply,map_neg,
    traceDet,Prod.mk.injEq,val_det,hc] at h
  apply q.irreducible (s.j (bfold (GL2.map s.σ) s.n δ).a)
  rw [← s.base,← s.base,← map_pow,← map_mul,← map_add,← h.1,← neg_neg (s.i q.p.a),← h.2]
  congr 1
  ring


def wind (r h : Latch K) : Latch K := (whirl s.σ r.1 h.1,r.2)

theorem sight_wall (r h : Latch K) (x : (GL2 (Ade K))) :
    s.sight a r (wall K a h * x) = s.sight a (s.wind r h) x := by
  rw [sight,sight,whirl_mul]
  congr 1
  change (_ : (GL2 (Ade K)))⁻¹ * _ * Ade.mapG s.σ _ = _
  rw [map_wall,← map_inv,← map_mul,← map_mul]
  congr 1
  refine Prod.ext rfl ?_
  simp only [Prod.snd_mul,Prod.snd_inv,wind]
  rw [mul_right_comm,inv_mul_cancel,one_mul]

def orbit (δ : GL2 K) (x : (GL2 (Ade K))) : (GL2 (Ade K)) := whirl (Ade.map s.σ) (Ade.diagG δ) x

theorem sight_one (δ) (x) : s.sight a (δ,1) x = s.orbit δ x := by
  rw [sight,wall_main,orbit]

theorem sight_boom (δ m) (x) : s.sight a (δ,m) x = boom K a m * s.orbit δ x := by
  rw [sight,wall_eq,orbit,whirl,whirl,← mul_assoc x⁻¹,← (boom_comm a m x⁻¹).eq]
  simp only [mul_assoc]

end Side

abbrev Label (t : Flight F E) := Token t × Step

abbrev Mast (q : Token t) := q.p.torus × Step

namespace Side

variable (s : Side t K)

def Flag (l : Label t) (r : Latch K) : Prop := s.Tagged l.1 r.1 ∧ r.2 = l.2

theorem flag_unique {l l' r} (h : s.Flag l r) (h' : s.Flag l' r) :
    l = l' := Prod.ext (s.tagged_unique h.1 h'.1) (h.2.symm.trans h'.2)

theorem flag_escapes {a r x} (esc : Escapes (s.cast (s.sight a r x))) :
    ∃ l, s.Flag l r := by
  obtain ⟨q,h⟩ := s.tag_of_escapes a r x esc
  exact ⟨(q,_),h,rfl⟩

theorem flag_wind (l r h) : s.Flag l (s.wind r h) ↔ s.Flag l r :=
  and_congr_left' (s.tagged_whirl ..)

def sling (q : Token t) : Mast q →* Latch K :=
  (q.p.inc s.i).prodMap (MonoidHom.id _)

theorem sling_injective (q) : Function.Injective (s.sling q) := by
  intro x y h
  exact Prod.ext (Subtype.ext (GL2.map_injective s.i s.i.injective (congrArg Prod.fst h)))
    (show (s.sling q x).2 = (s.sling q y).2 from congrArg Prod.snd h)

def line (a : ℝ) (q : Token t) : Mast q →* (GL2 (Ade K)) :=
  (wall K a).comp (s.sling q)

variable {q δ} (sol : s.Solves q δ)
include sol

theorem flag_fiber (m r) :
    s.Flag (q,m) r ↔ ∃ h, s.wind (δ,m) h = r := by
  rw [Flag, s.tagged_fiber sol]
  constructor
  · rintro ⟨⟨g,e⟩,h⟩
    exact ⟨(g,1),Prod.ext e h.symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨_,rfl⟩,rfl⟩

theorem line_fiber (m h h') :
    s.wind (δ,m) h = s.wind (δ,m) h' ↔ ∃ z, s.sling q z * h = h' := by
  simp only [wind,Prod.mk.injEq,and_true]
  rw [s.sail.stabilizer sol]
  constructor
  · rintro ⟨x,e⟩
    exact ⟨(x,h'.2/h.2),Prod.ext e (div_mul_cancel ..)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.1,rfl⟩

theorem stab (a z x) : s.orbit δ (s.line a q z * x) = s.orbit δ x := by
  rw [← s.sight_one a,line,MonoidHom.comp_apply,sight_wall,
    ← (s.line_fiber sol 1 1 (s.sling q z)).mpr ⟨z,mul_one _⟩]
  simp only [wind,Prod.fst_one,whirl_one,sight_one]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Bound -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

open scoped Pointwise

variable {R : Type} [CommRing R]

private def weight (x : GL2 R) : R := x.c * x⁻¹.c

private theorem weight_scalar (z : Rˣ) (x : GL2 R) :
    weight (scalar z * x) = weight x := by
  simp [weight, ← map_inv]
  rw [mul_comm _ (↑(z⁻¹) : R), mul_mul_mul_comm, Units.mul_inv, one_mul]

private theorem weight_diag (z : Rˣ) (x : GL2 R) :
    weight ((diagA z)⁻¹ * x * diagA z) = (z : R)^2 * weight x := by
  simp [weight, ← map_inv]
  ring

private theorem weight_wall (a) (r : Latch K) :
    weight (wall K a r) = Ade.diag (weight r.1) := by
  rw [wall_apply,weight_scalar,weight,← map_inv,map_c,map_c,← map_mul,weight]

namespace Side

variable (s : Side t K) {a : ℝ} (ground : FloorAt K a)

private theorem weight_ne {q δ} (h : s.Tagged q δ) : weight δ ≠ 0 := by
  rw [weight,inv_c]
  exact mul_ne_zero (s.lower h) (mul_ne_zero (Units.ne_zero _) (neg_ne_zero.mpr (s.lower h)))

private theorem undo {C D : Set (GL2 (Ade K))} (hc : IsCompact C) (hd : IsCompact D) :
    ∃ B : Set (GL2 (Ade K)), IsCompact B ∧ ∀ y ∈ D, ∀ z, whirl (Ade.map s.σ) z y ∈ C → z ∈ B := by
  let f (p : (GL2 (Ade K)) × (GL2 (Ade K))) := p.1 * p.2 * (Ade.mapG s.σ p.1)⁻¹
  refine ⟨_,(hd.prod hc).image (f := f) ((continuous_fst.mul continuous_snd).mul ((GL2.continuous_map (Ade.continuous_map s.σ)).comp continuous_fst).inv),?_⟩
  intro y hy z hz
  exact ⟨(y,_),⟨hy,hz⟩,by simp [f,mul_assoc,Ade.mapG]⟩

include ground

private theorem bounded {B : Set (GL2 (Ade K))} (hb : IsCompact B) :
    ∃ N : ℕ, ∀ l r, s.Flag l r → ∀ n : ℕ,
      s.sight a r (diagA (Ade.dial K a ^ n)) ∈ B → n < N := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ground.depart (hb.image (f := weight) (GL2.continuous_c.mul (GL2.continuous_c.comp continuous_inv))))
  refine ⟨N,?_⟩
  intro l r h n hn
  by_contra! hi
  refine s.weight_ne h.1 (hN (n*2) (by omega) _ ⟨_,hn,?_⟩)
  have e : GL2.map (Ade.map s.σ) (diagA (Ade.dial K a ^ n)) =
      diagA (Ade.dial K a ^ n) := by
    rw [map_diagA]
    congr 1
    change Ade.mapU s.σ (Ade.dial K a ^ n) = _
    rw [map_pow,map_dial]
  rw [sight,whirl,e,weight_diag,weight_wall,
      Units.val_pow_eq_pow_val,pow_mul]

private theorem reduce {C : Set (GL2 (Ade K))} (hc : IsCompact C) :
    ∃ Y : Set (GL2 (Ade K)), IsCompact Y ∧ ∃ R : Set (Latch K), R.Finite ∧
      ∀ l r, s.Flag l r → ∀ x, s.sight a r x ∈ C →
        ∃ h, s.wind r h ∈ R ∧ ∃ y ∈ Y, x = wall K a h * y := by
  obtain ⟨D,hd,cover⟩ := ground.siegel
  obtain ⟨B,hb,mB⟩ := s.undo hc hd
  obtain ⟨N,short⟩ := s.bounded ground hb
  let f (n : ℕ) := diagA (Ade.dial K a ^ n)
  have hy := ((finite_Iio N).image f).isCompact.mul hd
  obtain ⟨A,ha,mA⟩ := s.undo hc hy
  refine ⟨_,hy,_,ground.discrete ha,?_⟩
  intro l r flag x hx
  obtain ⟨h,n,d,hd',rfl⟩ := cover x
  rw [mul_assoc,sight_wall] at hx
  have hn : n < N := short l _ ((s.flag_wind ..).mpr flag) n (mB d hd' _ (by
    rwa [sight,← whirl_mul]))
  have hym := Set.mul_mem_mul (mem_image_of_mem f (mem_Iio.mpr hn)) hd'
  exact ⟨h,mA _ hym _ hx,_,hym,mul_assoc ..⟩

theorem labels {C : Set (GL2 (Ade K))} (hc : IsCompact C) :
    {l | ∃ r, s.Flag l r ∧ ∃ x, s.sight a r x ∈ C}.Finite := by
  obtain ⟨_,_,R,hR,red⟩ := s.reduce ground hc
  have h (r) : {l | s.Flag l r}.Finite :=
    Set.Subsingleton.finite fun _ h _ h' => s.flag_unique h h'
  refine (hR.biUnion (fun r _ => h r)).subset ?_
  rintro l ⟨r,flag,x,hx⟩
  obtain ⟨z,hz,-⟩ := red l r flag x hx
  exact mem_biUnion hz ((s.flag_wind l r z).mpr flag)

theorem capture {q δ} (sol : s.Solves q δ) {C : Set (GL2 (Ade K))} (hc : IsCompact C) :
    ∃ D : Set (GL2 (Ade K)), IsCompact D ∧ ∀ x, s.orbit δ x ∈ C → ∃ z, s.line a q z * x ∈ D := by
  classical
  obtain ⟨Y,hY,R,hR,red⟩ := s.reduce ground hc
  let f (r) := Classical.epsilon (fun h => s.wind (δ,1) h = r)
  refine ⟨_,(hR.image (wall K a ∘ f)).isCompact.mul hY,?_⟩
  intro x hx
  obtain ⟨h,hr,y,hy,rfl⟩ := red (q,1) (δ,1) ⟨congrArg traceDet sol,rfl⟩ x (by rwa [sight_one])
  let r := s.wind (δ,1) h
  have he : s.wind (δ,1) (f r) = r :=
    Classical.epsilon_spec (show ∃ h', s.wind (δ,1) h' = r from ⟨h,rfl⟩)
  obtain ⟨z,e⟩ := (s.line_fiber sol 1 h (f r)).mp he.symm
  refine ⟨z,?_⟩
  rw [line,MonoidHom.comp_apply,← mul_assoc,← map_mul,e]
  exact Set.mul_mem_mul (mem_image_of_mem _ hr) hy

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Curtain -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open scoped Pointwise

variable {G Γ : Type} [TopologicalSpace G]


def Thin (w : Γ → G) : Prop := ∀ ⦃K⦄, IsCompact K → (w ⁻¹' K).Finite

theorem Thin.summable [Group G] [IsTopologicalGroup G] {w : Γ → G} (h : Thin w)
    {E : Type} [AddCommMonoid E] [TopologicalSpace E] {f : G → E}
    (s : HasCompactSupport f) (x) :
    Summable (fun γ => f (w γ * x)) := by
  apply summable_of_hasFiniteSupport
  exact (h (s.comp_homeomorph (Homeomorph.mulRight x)).isCompact).subset
    fun _ hx => subset_tsupport _ hx

variable [CommGroup G] [IsTopologicalGroup G]

theorem Thin.curtain [Group Γ] [LocallyCompactSpace G] [T2Space G] {w : Γ →* G}
    (h : Thin w) {K} (k : IsCompact K) (covers : ∀ x, ∃ γ, w γ * x ∈ K) :
    ∃ b, Curtain w b := by
  obtain ⟨f,e,s,_,p⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen k isOpen_univ (subset_univ _)
  have fs : HasCompactSupport f := s
  let D x := ∑' γ, f (w γ * x)
  have per (γ x) : D (w γ * x) = D x := by
    simpa [D,mul_assoc] using (Equiv.mulRight γ).tsum_eq (fun t => f (w t * x))
  have pos (x) : 0 < D x := by
    obtain ⟨γ,hγ⟩ := covers x
    calc
      _ < f (w γ * x) := by rw [e hγ]; exact one_pos
      _ ≤ D x := (h.summable fs x).le_tsum γ fun _ _ => (p _).1
  have cont : Continuous D := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨C,c,hx⟩ := exists_compact_mem_nhds x
    have fin := h (s.mul c.inv)
    have loc : Continuous fun y => ∑ γ ∈ fin.toFinset, f (w γ * y) := by fun_prop
    refine loc.continuousAt.congr ?_
    filter_upwards [hx] with y hy
    exact (tsum_eq_sum fun γ hγ => not_not.mp fun hn =>
      hγ (fin.mem_toFinset.mpr ⟨_, subset_tsupport _ hn,
        y⁻¹, inv_mem_inv.mpr hy, mul_inv_cancel_right ..⟩)).symm
  let v x := f x * (D x)⁻¹
  have vc : Continuous v := f.continuous.mul (cont.inv₀ fun x => (pos x).ne')
  have vs : HasCompactSupport v := fs.mul_right
  refine ⟨⟨⟨_,Complex.continuous_ofReal.comp vc⟩, vs.comp_left Complex.ofReal_zero⟩,
    fun x => ?_⟩
  rw [← Complex.ofReal_one]
  refine Complex.hasSum_ofReal.mpr ?_
  change HasSum (fun γ => f (w γ * x) * (D (w γ * x))⁻¹) _
  simp_rw [per]
  rw [← mul_inv_cancel₀ (pos x).ne']
  exact (h.summable fs x).hasSum.mul_right _

theorem Curtain.transfer {Δ : Type} {v : Δ → G} {w : Γ → G}
    {b} (hb : Curtain w b)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {n : ℕ} (t : Fin n → G) (f : Δ × Fin n → Γ) (hf : Function.Bijective f)
    (eq : ∀ d i, w (f (d,i)) = t i * v d) :
    ∃ a, Curtain v a ∧ (∫ x, a x ∂μ) = n * ∫ x, b x ∂μ := by
  let c (i) : C_c(G, ℂ) :=
    ⟨⟨fun x => b (t i * x), by fun_prop⟩, b.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft (t i))⟩
  let a := ∑ i, c i
  have arg (x) : a x = ∑ i, c i x := by simp [a]
  refine ⟨a,fun x => ?_, ?_⟩
  · have h := (Equiv.ofBijective f hf).hasSum_iff.mpr (hb x)
    change HasSum (fun y => b (w (f y) * x)) 1 at h
    exact h.prod_fiberwise fun d => by
      simp only [eq,mul_assoc,arg]
      exact hasSum_fintype _
  · have int (i) : (∫ x, c i x ∂μ) = ∫ x, b x ∂μ := integral_mul_left_eq_self b (t i)
    simp_rw [arg]
    rw [integral_finsetSum _ fun i _ => (c i).integrable]
    simp [int]

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Pages -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

def shift (a : ℝ) (m : Step) (f : C_c((GL2 (Ade K)), ℂ)) : C_c((GL2 (Ade K)), ℂ) :=
  ⟨⟨fun x => f (boom K a m * x), by fun_prop⟩,
    f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _)⟩

theorem shift_apply (a m) (f : C_c((GL2 (Ade K)), ℂ)) (x) : shift a m f x = f (boom K a m * x) := rfl

theorem wall_thin {a} (ground : FloorAt K a) : Thin (wall K a) := fun _ => ground.discrete

namespace Side

variable (s : Side t K) (a : ℝ) (f : C_c(GL2 (Ade K), ℂ))

def page (l : Label t) (x : (GL2 (Ade K))) : ℂ :=
  ∑' r : {r // s.Flag l r}, f (s.sight a r.val x)

def contribution (l : Label t) : ℂ :=
  ∫ x, s.page a f l x ∂room K a

private theorem page_zero (l) (x)
    (hz : ∀ r, s.Flag l r → f (s.sight a r x) = 0) : s.page a f l x = 0 := by
  rw [page,tsum_congr (g := fun _ => 0) (fun r => hz _ r.2),tsum_zero]

theorem missing {q} (no : ¬∃ δ, s.Solves q δ) (m) :
    Integrable (s.page a f (q,m)) (room K a) ∧ s.contribution a f (q,m) = 0 := by
  have h : s.page a f (q,m) = fun _ => 0 :=
    funext fun _ => s.page_zero _ _ _ _ fun _ flag => (no (s.tagged_solves flag.1)).elim
  rw [contribution,h]
  exact ⟨integrable_zero ..,integral_zero ..⟩

variable {a}

private theorem stackPages (ground : FloorAt K a)
    (esc : ∀ x, f x ≠ 0 → Escapes (s.cast x)) (x) :
    HasSum (fun l => s.page a f l x) (kernel a f x (Ade.mapG s.σ x)) := by
  let px (r) := f (s.sight a r x)
  have sm : Summable px := by
    have h := (wall_thin ground).summable
      (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹)) (Ade.mapG s.σ x)
    simpa [px,sight,whirl,mul_assoc,Ade.mapG] using h
  let i (p : Σ l : Label t, {r // s.Flag l r}) := p.2.val
  have inj : Function.Injective i := by
    rintro ⟨l,r,hr⟩ ⟨l',r',hr'⟩ (e : r = r')
    subst r'
    cases s.flag_unique hr hr'
    rfl
  have hz (r) (h : r ∉ range i) : px r = 0 := by
    by_contra hf
    obtain ⟨l,hl⟩ := s.flag_escapes (esc _ hf)
    exact h ⟨⟨l,r,hl⟩,rfl⟩
  exact ((inj.hasSum_iff hz).mpr sm.hasSum).sigma fun l => (sm.subtype _).hasSum

theorem collect (ground : FloorAt K a)
    (esc : ∀ x, f x ≠ 0 → Escapes (s.cast x))
    (int : ∀ l, Integrable (s.page a f l) (room K a)) :
    HasSum (s.contribution a f) (tr a (Ade.mapG s.σ) f) := by
  obtain ⟨I,hI⟩ : ∃ I : Finset (Label t), ∀ l ∉ I, ∀ x, s.page a f l x = 0 := by
    have h := s.labels ground f.hasCompactSupport
    refine ⟨h.toFinset,fun l hl x => s.page_zero _ _ l x fun r hr => ?_⟩
    by_contra hf
    exact hl (h.mem_toFinset.mpr ⟨r,hr,x,subset_tsupport _ hf⟩)
  have e (x) := (s.stackPages f ground esc x).unique
    (hasSum_sum_of_ne_finset_zero (fun l h => hI l h x))
  unfold contribution tr
  simp_rw [e]
  rw [integral_finsetSum I (fun l _ => int l)]
  exact hasSum_sum_of_ne_finset_zero fun l hl => by simp_rw [hI l hl]; exact integral_zero ..

private theorem pairings {q δ} (sol : s.Solves q δ) (m) :
    ∃ h : {r // s.Flag (q,m) r} → Latch K, (∀ r, s.wind (δ,m) (h r) = r.val) ∧
      Function.Bijective (fun p : _ × Mast q => s.sling q p.2 * h p.1) := by
  have hc (r : {r // s.Flag (q,m) r}) := (s.flag_fiber sol m r.val).mp r.2
  choose h he using hc
  have hw r z : s.wind (δ,m) (s.sling q z * h r) = r.val :=
    ((s.line_fiber sol m _ _).mpr ⟨z,rfl⟩).symm.trans (he r)
  refine ⟨h,he,?_,?_⟩
  · rintro ⟨r,z⟩ ⟨r',z'⟩ e
    change s.sling q z * h r = s.sling q z' * h r' at e
    have hh : r = r' := Subtype.ext (by rw [← hw r z,e,hw])
    subst r'
    exact Prod.ext rfl (s.sling_injective q (mul_right_cancel e))
  · intro x
    let r : {r // s.Flag (q,m) r} := ⟨_,(s.flag_fiber sol m _).mpr ⟨x,rfl⟩⟩
    obtain ⟨z,hz⟩ := (s.line_fiber sol m (h r) x).mp (he r)
    exact ⟨(r,z),hz⟩

theorem turn_page (ground : FloorAt K a)
    {q δ} (sol : s.Solves q δ) {m} (g : C_c((GL2 (Ade K)), ℂ))
    (hg : ∀ x, HasSum (fun z => g (s.line a q z * x)) (shift a m f (s.orbit δ x))) :
    Integrable (s.page a f (q,m)) (room K a) ∧
      s.contribution a f (q,m) = ∫ x, g x ∂Measure.haar := by
  obtain ⟨h,he,bije⟩ := s.pairings sol m
  have e : s.page a f (q,m) = fun x => ∑' y, g (wall K a y * x) := by
    funext x
    have sm := ((wall_thin ground).summable g.hasCompactSupport x).hasSum
    have hm := (bije.injective.hasSum_iff (fun y hy => (hy (bije.surjective y)).elim)).mpr sm
    unfold page
    apply HasSum.tsum_eq
    refine hm.prod_fiberwise (fun r => ?_)
    rw [show r.val = s.wind (δ,m) (h r) from (he r).symm,← sight_wall,sight_boom,← shift_apply]
    simp only [Function.comp_apply,map_mul,mul_assoc]
    exact hg _
  rw [contribution,e]
  exact ground.unfolds g.continuous g.hasCompactSupport

theorem line_thin (ground : FloorAt K a) (q) : Thin (s.line a q) :=
  fun D h => show (s.sling q ⁻¹' (wall K a ⁻¹' D)).Finite from
    (ground.discrete h).preimage (s.sling_injective q).injOn

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

