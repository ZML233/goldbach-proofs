import Conjectures.Bsd.LfunctionRational.Part100
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part96
import Conjectures.Bsd.LfunctionRational.Part97
import Conjectures.Bsd.LfunctionRational.Part98
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Ensemble -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped InnerProductSpace
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : IsFiniteMeasure (room K s) := room_light K s
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : (room K s).IsOpenPosMeasure := room_open K s
variable {A T D : Amp (GL2 (Ade K))}

variable {S : Set (Amp (GL2 (Ade K)))} {m : ℕ}

lemma sound_eigen_iff (A : Amp (GL2 (Ade K))) (f : voices K s) (b : ℂ) :
    sound s A f = b • f ↔ A.act f.val = b • f.val := by
  rw [← sound_val]
  exact Subtype.ext_iff

lemma sound_power {f : voices K s} {b : ℂ} (e : sound s A f = b • f) (n : ℕ) :
    sound s (A ^ n) f = b^n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A, map_mul, mul_apply_eq_comp, ih, map_smul, e,
      smul_smul, pow_succ b]

variable [Fact (0 < s)]

lemma overlap {f g : voices K s} {b c : ℂ} (h : ⟪mic g,mic f⟫_ℂ ≠ 0)
    (ef : sound s A f = b • f) (eg : sound s (star A) g = c • g) :
    b = star c := by
  have e := sound_adjoint A g f
  rw [ef,eg,map_smul,map_smul,inner_smul_right,inner_smul_left] at e
  exact mul_right_cancel₀ h e


structure Ensemble (s : ℝ) [Fact (0 < s)] (D : Amp (GL2 (Ade K))) (S : Set (Amp (GL2 (Ade K)))) (m : ℕ) where
  selfadj : star D = D
  panel : PanelReady D S
  soft : Soft s (D^m)
  I : Type
  v : I → voices K s
  orth : Orthonormal ℂ (fun i => mic (v i))
  t : I → ℂ
  tone (i) : sound s D (v i) = t i • v i
  active (i) : t i ≠ 0
  common (i) (A : Amp (GL2 (Ade K))) (h : A ∈ S) : ∃ b : ℂ, sound s A (v i) = b • v i
  full (y) (z) (perp : ∀ i, ⟪mic (v i),z⟫_ℂ = 0) : ⟪soft.tap y,z⟫_ℂ = 0

lemma ensemble (e : star D = D) (p : PanelReady D S)
    (hm : 0 < m) (a : Soft s (D^m)) :
    Nonempty (Ensemble s D S m) := by
  let S' := {A | A ∈ S ∨ ∃ n : ℕ, A = D^n}
  have adj A (h : A ∈ S') : star A ∈ S' := by
    rcases h with h|⟨n,rfl⟩
    · exact Or.inl (p.stable A h)
    · exact Or.inr ⟨n, by rw [star_pow,e]⟩
  have commute A (hA : A ∈ S') B (hB : B ∈ S') : Commute A B := by
    rcases hA with h|⟨n,rfl⟩ <;> rcases hB with h'|⟨j,rfl⟩
    · exact p.commute A h B h'
    · exact (p.compatible A h).pow_right _
    · exact (p.compatible B h').symm.pow_left _
    · exact ((Commute.refl D).pow_left _).pow_right _
  obtain ⟨P,c,symm,range,pull,kern⟩ := a.gram
  rw [star_pow,e,← pow_add] at pull
  obtain ⟨w⟩ := chorus mic_inj c symm range
    (B := ⇑(sound s)) (S := S')
    (fun A hA B hB f => DFunLike.congr_fun ((commute A hA B hB).map (sound s)).eq f)
    (fun A h => ⟨star A,adj A h,sound_adjoint A⟩)
    (Or.inr ⟨m+m,rfl⟩) pull
  choose t ht using fun i => w.sing i D (Or.inr ⟨1,(pow_one _).symm⟩)
  refine ⟨e,p,a,w.I,w.v,w.orth,t,ht, ?_,
    (fun i A h => w.sing i A (Or.inl h)),
    fun y z perp => kern z (w.full z perp) y⟩
  intro i zero
  apply w.live i
  rw [pull, sound_power (ht i), zero, zero_pow (by omega), zero_smul, map_zero]

namespace Ensemble

variable (e : Ensemble s D S m)

lemma power (i) :
    sound s (D ^ m) (e.v i) = (e.t i)^m • e.v i :=
  sound_power (e.tone i) _

lemma unit (i) : ⟪mic (e.v i),mic (e.v i)⟫_ℂ = 1 := by
  have h : ‖mic (e.v i)‖ = 1 := e.orth.1 i
  rw [inner_self_eq_norm_sq_to_K,h]
  simp

lemma resonant (i) : ⟪mic (e.v i),mic (e.v i)⟫_ℂ ≠ 0 := by rw [e.unit]; exact one_ne_zero

lemma live (i) : e.v i ≠ 0 := fun h => e.resonant i (by rw [h,map_zero,inner_zero_left])

lemma separate {i j : e.I} {c : ℂ} (h : (e.v i).val = c • (e.v j).val) :
    i = j := by
  have l : mic (e.v i) = c • mic (e.v j) := by
    rw [← map_smul]; exact congrArg mic (Subtype.ext h)
  by_contra ne
  apply e.resonant i
  nth_rw 2 [l]
  rw [inner_smul_right, show ⟪mic (e.v i),mic (e.v j)⟫_ℂ = 0 from e.orth.2 ne, mul_zero]

lemma adj_tone (i) : sound s (star D) (e.v i) = e.t i • e.v i := by
  rw [e.selfadj,e.tone]

lemma real (i) : star (e.t i) = e.t i :=
  (overlap (e.resonant i) (e.tone i) (e.adj_tone i)).symm

lemma knob (i) (h : A ∈ S) :
    ∃ b : ℂ, sound s A (e.v i) = b • e.v i ∧
      sound s (star A) (e.v i) = star b • e.v i := by
  obtain ⟨b,hb⟩ := e.common i A h
  obtain ⟨c,hc⟩ := e.common i _ (e.panel.stable A h)
  exact ⟨b,hb,by rw [overlap (e.resonant i) hb hc, star_star, hc]⟩


lemma hear {f : voices K s} {u : ℂ} (hn : f ≠ 0)
    (hf : sound s D f = u • f) (hu : u ≠ 0) :
    ¬ ∀ x, ⟪e.soft.tap x, mic f⟫_ℂ = 0 := by
  intro h
  simp_rw [Soft.tap_test, sound_power hf] at h
  have eqn : u^m • f = 0 := Subtype.ext (funext h)
  exact smul_ne_zero (pow_ne_zero _ hu) hn eqn

lemma countable : Countable e.I :=
  listen_countable e.orth e.soft.tap_cont
    (fun i => e.hear (e.live i) (e.tone i) (e.active i))

lemma covers {f : (GL2 (Ade K)) → ℂ} {u : ℂ} (a : Audible s f) (hn : f ≠ 0)
    (hf : D.act f = u • f) (hu : u ≠ 0) :
    ∃ i, e.t i = u ∧ ∀ A ∈ S, ∀ b : ℂ, A.act f = b • f →
      A.act (e.v i).val = b • (e.v i).val := by
  let g : voices K s := ⟨f,a⟩
  have ng : g ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have eg := (sound_eigen_iff D g u).mpr hf
  obtain ⟨i,hi⟩ : ∃ i, ⟪mic (e.v i),mic g⟫_ℂ ≠ 0 := by
    by_contra! h
    exact e.hear ng eg hu (fun x => e.full x _ h)
  refine ⟨i, ((overlap hi eg (e.adj_tone i)).trans (e.real i)).symm,
    fun A h b hb => ?_⟩
  obtain ⟨c,ec,sc⟩ := e.knob i h
  rw [overlap hi ((sound_eigen_iff A g b).mpr hb) sc, star_star]
  exact (sound_eigen_iff ..).mp ec

end Ensemble

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Performance -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped InnerProductSpace
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : IsFiniteMeasure (room K s) := room_light K s
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : (room K s).IsOpenPosMeasure := room_open K s
variable [Fact (0 < s)]
variable {A T D : Amp (GL2 (Ade K))}

private lemma series {I : Type} [Countable I] (f : I → (GL2 (Ade K)) → ℂ)
    {g : (GL2 (Ade K)) → ℂ} {a : I → ℂ} (c : ∀ i, Continuous (f i))
    (b : ∃ M : ℝ, ∀ L : Finset I, ∀ x, ‖∑ i ∈ L, f i x‖ ≤ M)
    (h : ∀ x, HasSum (fun i => f i x) (g x))
    (term : ∀ i, (∫ x, f i x ∂room K s) = a i) :
    HasSum a (∫ x, g x ∂room K s) := by
  obtain ⟨M,m⟩ := b
  have integrable i : Integrable (f i) (room K s) :=
    (integrable_const M).mono' (c i).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using m {i} x)
  have t : Tendsto (fun L : Finset I => ∫ x, ∑ i ∈ L, f i x ∂room K s)
      atTop (𝓝 (∫ x, g x ∂room K s)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun _ =>
        (continuous_finsetSum _ (fun i _ => c i)).aestronglyMeasurable)
      (Eventually.of_forall fun L => Eventually.of_forall (m L))
      (integrable_const M) (Eventually.of_forall h)
  simp_rw [integral_finsetSum _ (fun i _ => integrable i), term] at t
  exact t

namespace Ensemble

variable {S : Set (Amp (GL2 (Ade K)))} {m : ℕ} (e : Ensemble s D S m)

def factor (σ : (GL2 (Ade K)) → (GL2 (Ade K))) (i : e.I) : ℂ :=
  ∫ x, star ((e.v i).val (σ x)) * (e.v i).val x ∂room K s

variable {σ : GL2 (Ade K) → GL2 (Ade K)}

lemma fixed {i} (h : ∀ x, (e.v i).val (σ x) = (e.v i).val x) :
    e.factor σ i = 1 := by
  simp_rw [factor, h, ← mic_inner]
  exact e.unit i

include e in
lemma soft2 : Soft s (D^(2*m)) := by
  rw [two_mul,pow_add]
  exact e.soft.left _

lemma plays (t : Spin s σ) {b : e.I → ℂ}
    (h : ∀ i, A.act (e.v i).val = b i • (e.v i).val) :
    HasSum (fun i => e.factor σ i * e.t i ^ (2*m) * b i)
      (response s σ (D^(2*m)) A) := by
  have := e.countable
  let l := e.soft.left A
  rw [response_eq t e.soft2 A]
  apply series (fun i x =>
    ⟪l.tap x, mic (e.v i)⟫_ℂ * ⟪mic (e.v i), e.soft.tap (σ x)⟫_ℂ)
  · intro i
    exact (l.tap_cont.inner continuous_const).mul
      (continuous_const.inner (e.soft.tap_cont.comp t.cont))
  · obtain ⟨M,hM⟩ := l.tap_sq
    obtain ⟨N,hN⟩ := e.soft.tap_sq
    exact ⟨M+N,fun L x =>
      (listen_bound e.orth _ _ L).trans (add_le_add (hM _) (hN _))⟩
  · intro x
    have eqn := l.tap_pair e.soft x (σ x)
    rw [star_pow,e.selfadj,mul_assoc,← pow_add,← two_mul] at eqn
    rw [← eqn]
    exact listen_sum e.orth _ _ (e.full _)
  · intro i
    have eig := (sound_eigen_iff A (e.v i) (b i)).mpr (h i)
    rw [factor, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    have right :
        ⟪mic (e.v i), e.soft.tap (σ x)⟫_ℂ =
          star ((sound s (D^m) (e.v i)).val (σ x)) := by
      rw [← e.soft.tap_test, ← inner_conj_symm]
      rfl
    rw [right,l.tap_test,map_mul,mul_apply_eq_comp,e.power,map_smul,eig]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    rw [star_mul, star_pow,e.real,two_mul,pow_add]
    ring

end Ensemble

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Sway -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open Amp (point fluct fluct_nonneg)
open scoped Pointwise

section localfield

variable {F : Type} [NormedField F]

lemma continuous_fluct : Continuous (fluct (F := F)) :=
  (((GL2.continuous_a.sub continuous_const).norm.add GL2.continuous_b.norm).add GL2.continuous_c.norm).add (GL2.continuous_d.sub continuous_const).norm

lemma fluct_pos {g : GL2 F} (ne : g ≠ 1) : 0 < fluct g := by
  by_contra! le
  have z := le.antisymm (fluct_nonneg _)
  unfold fluct at z
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
/- -/ add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
/- -/ add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at z
  simp only [norm_eq_zero, sub_eq_zero] at z
  exact ne (GL2.ext z.1.1.1 z.1.1.2 z.1.2 z.2)

private lemma local_bound {D : Amp (GL2 (Ade K))} {p : GL2 F → (GL2 (Ade K))} (cp : Continuous p)
    (r : D.Rough p) {U : Set (GL2 F)} (hU : IsCompact U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L, IsCompact L ∧
      ∀ g ∈ U, (point (p g) * D - D).Bound (M * fluct g) L := by
  obtain ⟨A, A0, V, hV, h⟩ := r
  obtain ⟨W,hW,wopen,one⟩ := mem_nhds_iff.mp h
  obtain ⟨e, e0, gap⟩ :=
    (hU.diff wopen).exists_forall_le' continuous_fluct.continuousOn
      (fun _ hx => fluct_pos (fun eqn => hx.2 (eqn.symm ▸ one)))
  obtain ⟨b,B,hB,est⟩ := D.bounded
  let M := max A ((b+b)/e)
  have m : A ≤ M := le_max_left ..
  refine ⟨M,A0.trans m,_,hV.union (((hU.image cp).mul hB).union hB), fun g hg => ?_⟩
  by_cases gw : g ∈ W
  · have near : (point (p g) * D - D).Bound (A * fluct g) V := hW gw
    exact near.mono (mul_le_mul_of_nonneg_right m (fluct_nonneg _)) Set.subset_union_left
  have pe := (Amp.bound_point (p g)).mono le_rfl
    (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem p hg))
  have big := ((pe.mul est).mono le_rfl Set.subset_union_left).sub
    (est.mono le_rfl Set.subset_union_right)
  rw [one_mul] at big
  have high : b+b ≤ M*e := (div_le_iff₀ e0).mp (le_max_right ..)
  exact big.mono (high.trans (mul_le_mul_of_nonneg_left
    (gap g ⟨hg,gw⟩) (A0.trans m))) Set.subset_union_right

end localfield


def cold (g : (GL2 (Ade K))) := g * (Ade.postG none (Ade.getG none g))⁻¹

lemma cold_none (g : (GL2 (Ade K))) : Ade.getG none (cold g) = 1 := by
  rw [cold, map_mul, map_inv, Ade.getG_postG, mul_inv_cancel]

lemma cold_some (g : (GL2 (Ade K))) (p) : Ade.getG (some p) (cold g) = Ade.getG (some p) g := by
  rw [cold, map_mul, map_inv, Ade.getG_postG_of_ne (by simp), inv_one, mul_one]

lemma continuous_cold : Continuous (cold (K := K)) :=
  continuous_id.mul ((Ade.continuous_postG none).comp (Ade.continuous_getG none)).inv

lemma cold_congr {g h : (GL2 (Ade K))} (e : ∀ p, Ade.getG (some p) g = Ade.getG (some p) h) :
    cold g = cold h := by
  refine Ade.ext_getG ?_
  rintro (_|p)
  · rw [cold_none, cold_none]
  · rw [cold_some, cold_some, e]

def Quiet (D : Amp (GL2 (Ade K))) (g : (GL2 (Ade K))) : Prop := point (cold g) * D = D

variable {D : Amp (GL2 (Ade K))}

lemma quiet_near (l : Ade.leftLevel K D) :
    ∀ᶠ g in 𝓝 1, Quiet D g := by
  have t := continuous_cold.tendsto (1 : (GL2 (Ade K)))
  rw [show cold (1 : (GL2 (Ade K))) = 1 by simp [cold]] at t
  filter_upwards [t.eventually (Ade.level_iff.mp l)] with g h
  exact h (cold_none g)

private lemma peel (v : Spot K none) (S : Finset (Spot K none)) (hv : v ∉ S)
    (g : (GL2 (Ade K))) (q : Quiet D g)
    (supp : ∀ w : Spot K none, w ≠ v → w ∉ S → w.place.readG g = 1) :
    let h := g * (v.place.postG (v.place.readG g))⁻¹
    Quiet D h ∧ (∀ w : Spot K none, w ∉ S → w.place.readG h = 1) ∧
      ∀ w ∈ S, w.place.readG h = w.place.readG g := by
  intro h
  have off (w : Spot K none) (ne : w ≠ v) :
      w.place.readG h = w.place.readG g := by
    have ne' : w.place ≠ v.place := by simpa [Spot.place]
    unfold h
    rw [map_mul, map_inv, Place.readG_postG_of_ne ne', inv_one, mul_one]
  refine ⟨?_,fun w hw => ?_,fun w hw => off w (by rintro rfl; contradiction)⟩
  · have e : cold h = cold g := cold_congr (by
      intro p
      unfold h
      rw [map_mul, map_inv, Place.postG_def, Ade.getG_postG_of_ne (by simp),
        inv_one, mul_one])
    rwa [Quiet,e]
  · by_cases e : w = v
    · rw [e]
      unfold h
      rw [map_mul, map_inv, Place.readG_postG, mul_inv_cancel]
    · rw [off w e, supp w e hw]

private lemma envelope_aux
    (r : ∀ v : Spot K none, D.Rough v.place.postG)
    (S : Finset (Spot K none)) {U : Set (GL2 (Ade K))} (hU : IsCompact U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L, IsCompact L ∧
      ∀ g ∈ U, Quiet D g →
        (∀ w : Spot K none, w ∉ S → w.place.readG g = 1) →
        ∀ b, (∀ w ∈ S, fluct (w.place.readG g) ≤ b) →
        (point g * D - D).Bound (M*b) L := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨0, le_rfl, ∅, isCompact_empty, fun g _ q supp b _ => ?_⟩
    have arch : Ade.getG none g = 1 := B.ext_readG (by
      intro w
      rw [map_one]
      exact supp w (by simp))
    rw [Quiet,cold,arch,map_one,inv_one,mul_one] at q
    rw [q, sub_self, zero_mul]
    exact Amp.bound_zero _
  | @insert v S hv ih =>
    let p := v.place.postG
    let read := v.place.readG
    let rest (g : (GL2 (Ade K))) := g * (p (read g))⁻¹
    let V := rest '' U
    have cp := v.place.continuous_postG
    have cr := v.place.continuous_readG
    have hV : IsCompact V :=
      hU.image (continuous_id'.mul (cp.comp cr).inv)
    obtain ⟨M,m,L,hL,last⟩ := ih hV
    obtain ⟨N,n,R,hR,here⟩ := local_bound cp (r v) (hU.image cr)
    refine ⟨N+M, add_nonneg n m, _, (hV.mul hR).union hL,
      fun g hg q supp b small => ?_⟩
    have rv : rest g ∈ V := ⟨_,hg,rfl⟩
    obtain ⟨q',supp',same⟩ := peel v S hv g q
      (fun w ne hw => supp w (by simp [ne,hw]))
    have small' (w : Spot K none) (hw : w ∈ S) :
        fluct (w.place.readG (rest g)) ≤ b :=
      (congrArg fluct (same w hw)).trans_le (small w (Finset.mem_insert_of_mem hw))
    have back := last _ rv q' supp' b small'
    have here' : (point (p (read g)) * D - D).Bound (N*b) R :=
      (here (read g) ⟨_,hg,rfl⟩).mono
        (mul_le_mul_of_nonneg_left (small v (Finset.mem_insert_self ..)) n)
        (Set.Subset.refl _)
    have front := ((Amp.bound_point (rest g)).mono le_rfl
      (Set.singleton_subset_iff.mpr rv)).mul here'
    rw [one_mul] at front
    have combined := (front.mono le_rfl Set.subset_union_left).add
      (back.mono le_rfl Set.subset_union_right)
    rw [mul_sub, sub_add_sub_cancel, ← mul_assoc, ← Amp.point_mul,
      show rest g * p (read g) = g by exact inv_mul_cancel_right ..,
      ← add_mul] at combined
    exact combined



lemma sway (r : ∀ v : Spot K none, D.Rough v.place.postG)
    {U : Set (GL2 (Ade K))} (hU : IsCompact U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L, IsCompact L ∧
      ∀ g ∈ U, Quiet D g →
        ∀ b, (∀ w : Spot K none, fluct (w.place.readG g) ≤ b) →
        (point g * D - D).Bound (M*b) L := by
  obtain ⟨M,m,L,hL,h⟩ := envelope_aux r Finset.univ hU
  exact ⟨M,m,L,hL,fun g hg q b hb => h g hg q (by simp) b (fun w _ => hb w)⟩

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Volume -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped Pointwise


def rung (K : Type) [Field K] [NumberField K] (s : ℝ) (n : ℕ) :
    GL2 (Ade K) := diagA (Ade.dial K s ^ n)


structure Tempo (s : ℝ) (A : Amp (GL2 (Ade K))) (r : ℝ) : Prop where
  pos : 0 < r
  bound (C : Set (GL2 (Ade K))) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ C, ∀ y,
      ‖sheet s A (rung K s n * x) y‖ ≤ M * r ^ n


private def Thin (s : ℝ) (C : Set (GL2 (Ade K))) (N : ℕ) : Prop :=
  ∀ y, ∃ L : Finset (Latch K), L.card ≤ N ∧ ∀ γ, wall K s γ * y ∈ C → γ ∈ L


private lemma thicken (s : ℝ) {C U : Set (GL2 (Ade K))} (hU : U ∈ 𝓝 (1 : (GL2 (Ade K)))) (hC : IsCompact C) :
    ∃ m : ℕ, 0 < m ∧ ∀ (E : Set (GL2 (Ade K))) (N : ℕ),
      Thin s (E * U) N → Thin s (E * C) (m * N) := by
  classical
  obtain ⟨F,-,cover⟩ := hC.elim_nhds_subcover (fun x => (· * x⁻¹) ⁻¹' U)
    (fun x _ => (continuous_id'.mul continuous_const).continuousAt (by simpa))
  refine ⟨F.card+1,Nat.succ_pos _,fun E N h y => ?_⟩
  choose L hL hit using fun x => h (y * x⁻¹)
  refine ⟨F.biUnion L, (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hL x)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
  rintro γ ⟨e,he,c,hc,eq⟩
  obtain ⟨x,hx,hc'⟩ := Set.mem_iUnion₂.mp (cover hc)
  refine Finset.mem_biUnion.mpr ⟨x,hx,hit x γ ?_⟩
  beta_reduce at eq
  rw [← mul_assoc, ← eq, mul_assoc]
  exact Set.mul_mem_mul he hc'

variable (s) [Fact (0 < s)]

private lemma compact_thin {U : Set (GL2 (Ade K))} (hU : IsCompact U) :
    ∃ N, Thin s U N := by
  classical
  have h := (slab K s).discrete (hU.mul hU.inv)
  refine ⟨h.toFinset.card,fun y => ?_⟩
  by_cases e : ∃ γ, wall K s γ * y ∈ U
  · obtain ⟨γ,hγ⟩ := e
    refine ⟨h.toFinset.image (· * γ), Finset.card_image_le, fun δ hδ =>
      Finset.mem_image.mpr ⟨δ * γ⁻¹, h.mem_toFinset.mpr
        ⟨_, hδ, _, Set.inv_mem_inv.mpr hγ, ?_⟩, inv_mul_cancel_right ..⟩⟩
    beta_reduce
    rw [map_mul, map_inv]
    group
  · exact ⟨∅,by simp,fun γ hγ => (e ⟨γ,hγ⟩).elim⟩

lemma tempo (A : Amp (GL2 (Ade K))) : ∃ r, Tempo s A r := by
  obtain ⟨U,hU,near⟩ := exists_compact_mem_nhds (1 : (GL2 (Ade K)))
  obtain ⟨N,hN⟩ := compact_thin s hU
  let E (n : ℕ) : Set (GL2 (Ade K)) := {rung K s n}
  obtain ⟨m,hm,h⟩ := thicken s near
    (show IsCompact (E 1 * U) from isCompact_singleton.mul hU)
  have grow n : Thin s (E n * U) (m^n * N) := by
    induction n with
    | zero =>
      rw [show E 0 = 1 from by simp [E, rung]; rfl, pow_zero, one_mul, one_mul]
      exact hN
    | succ n ih =>
      have e : E (n+1) = E n * E 1 := by
        simp [E, rung, pow_succ]
      rw [e, mul_assoc, pow_succ', mul_assoc]
      exact h _ _ ih
  obtain ⟨b,hb⟩ := A.compact_kernel.exists_bound_of_continuous A.continuous_kernel
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 1)
  refine ⟨m, by exact_mod_cast hm, fun C hC => ?_⟩
  obtain ⟨d,-,k⟩ := thicken s near (hC.mul A.compact_kernel)
  refine ⟨b*d*N, by positivity, fun n x hx y => ?_⟩
  obtain ⟨L,hL,hit⟩ := k _ _ (grow n) y
  unfold sheet kernel
  rw [tsum_eq_sum (s := L)]
  · refine (norm_sum_le_of_le _ (n := fun _ => b) (fun _ _ => hb _)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) b0).trans ?_
    push_cast
    exact le_of_eq (by ring)
  · intro γ hγ
    by_contra ne
    refine hγ (hit γ ⟨_, rfl, _, Set.mul_mem_mul hx (subset_tsupport _ ne), ?_⟩)
    beta_reduce
    group

variable {s} {A : Amp (GL2 (Ade K))} {r : ℝ}

lemma Tempo.soft (p : Tempo s A r) (h : r ≤ 1) (a : A.Smooth) :
    Soft s A := by
  obtain ⟨C,hC,rep⟩ := (slab K s).siegel
  obtain ⟨M,hM,b⟩ := p.bound C hC
  refine ⟨a,M,fun x y => ?_⟩
  obtain ⟨γ,n,c,hc,rfl⟩ := rep x
  rw [mul_assoc, show sheet s A (wall K s γ * _) y = _ from sheet_col s A y γ _]
  exact (b n c hc y).trans (mul_le_of_le_one_right hM (pow_le_one₀ p.pos.le h))

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Slip -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open Amp (fluct fluct_nonneg point)
open scoped Pointwise

private lemma shear {F : Type} [NormedField F] (h : GL2 F) (a x : F) :
    fluct (h⁻¹ * upper (a*x) * h) = ‖a‖ * fluct (h⁻¹ * upper x * h) := by
  let q t := h⁻¹ * upper t * h
  have z : q 0 = 1 := by simp [q]
  have entry :
      (q (a*x)).a - 1 = a * ((q x).a - 1) ∧
      (q (a*x)).b = a * (q x).b ∧
      (q (a*x)).c = a * (q x).c ∧
      (q (a*x)).d - 1 = a * ((q x).d - 1) := by
    have e :
        (q (a*x)).a - (q 0).a = a * ((q x).a - (q 0).a) ∧
        (q (a*x)).b - (q 0).b = a * ((q x).b - (q 0).b) ∧
        (q (a*x)).c - (q 0).c = a * ((q x).c - (q 0).c) ∧
        (q (a*x)).d - (q 0).d = a * ((q x).d - (q 0).d) := by
      dsimp only [q]
      simp only [GL2.mul_a, GL2.mul_b, GL2.mul_c, GL2.mul_d, upper_a, upper_b,
        upper_c, upper_d, mul_one, mul_zero, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    simpa [z] using e
  change fluct (q _) = ‖a‖ * fluct (q _)
  simp only [fluct, entry.1, entry.2.1, entry.2.2.1, entry.2.2.2, norm_mul, mul_add]

variable {D : Amp (GL2 (Ade K))}


private def slip (b : Ade K) (c : (GL2 (Ade K))) (t : Ade K) := c⁻¹ * upper (b*t) * c

private lemma slip_scale (s : ℝ) (v : Spot K none) (c : (GL2 (Ade K))) (t : Ade K) (n : ℕ) :
    fluct (v.place.readG (slip (Ade.dial K s ^ n)⁻¹.val c t)) =
      (Real.exp s)⁻¹ ^ n * fluct (v.place.readG (slip 1 c t)) := by
  unfold slip
  rw [one_mul]
  
  simp only [map_mul, map_inv, Place.readG, map_upper]
  rw [shear, rear_dial]
  have eqn : ‖v.place.read (Ade.dial K (-(n*s))).val‖ = (Real.exp s)⁻¹ ^ n := by
    change ‖v.read ((Ade.dial K _).val none)‖ = _
    rw [dial_none]
    erw [v.read_algebraMap, norm_algebraMap, norm_one, mul_one]
    change ‖Real.exp _‖ = _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      Real.exp_nat_mul, inv_pow]
  rw [eqn]



private lemma adjust (l : Ade.leftLevel K D) {C : Set (GL2 (Ade K))} (hC : IsCompact C) :
    ∃ T : Set (Ade K), IsCompact T ∧
      ∀ t, ∃ a, Ade.diag a + t ∈ T ∧
        ∀ b ∈ Ade.box K, ∀ c ∈ C, Quiet D (slip b c (Ade.diag a + t)) := by
  have near : ∀ᶠ t in 𝓝 (0 : Ade K),
      ∀ bc ∈ Ade.box K ×ˢ C, Quiet D (slip bc.1 bc.2 t) := by
    apply (Ade.box_compact.prod hC).eventually_forall_of_forall_eventually
    intro bc _
    have h := (show Continuous (fun z : Ade K × Ade K × GL2 (Ade K) => slip z.2.1 z.2.2 z.1) from
      (continuous_snd.snd.inv.mul (GL2.continuous_upper.comp (continuous_snd.fst.mul continuous_fst))).mul continuous_snd.snd).tendsto (0,bc)
    rw [show slip bc.1 bc.2 0 = 1 by simp [slip]] at h
    exact h.eventually (quiet_near l)

  
  
  have around (t : Ade K) :
      ∃ a, ∀ᶠ y in 𝓝 t,
        ∀ b ∈ Ade.box K, ∀ c ∈ C, Quiet D (slip b c (Ade.diag a + y)) := by
    have h := (continuous_add.tendsto (-t,t))
    rw [neg_add_cancel, nhds_prod_eq] at h
    obtain ⟨⟨a,d⟩, ha⟩ := (Ade.strong K).mem_nhds (h.eventually near).curry
    refine ⟨a,ha.mono (fun y hy b hb c hc => ?_)⟩
    have e : cold (slip b c (Ade.diag a + y)) =
        cold (slip b c (Ade.diag a + Ade.send none d + y)) := cold_congr (by
      intro p
      simp [slip, Ade.send_apply_of_ne])
    rw [Quiet, e]
    exact hy (b,c) ⟨hb,hc⟩

  
  obtain ⟨B,hB,rep⟩ := Ade.cocompact K
  choose a ha using around
  obtain ⟨F,-,hF⟩ := hB.elim_nhds_subcover _ (fun t _ => ha t)
  let S := (fun t => Ade.diag (a t)) '' (F : Set (Ade K))
  refine ⟨S+B, (F.finite_toSet.image _).isCompact.add hB, fun t => ?_⟩
  obtain ⟨u,hu⟩ := rep t
  rw [add_comm] at hu
  obtain ⟨x,hx,q⟩ := Set.mem_iUnion₂.mp (hF hu)
  refine ⟨a x + u, ?_⟩
  rw [map_add, add_assoc]
  exact ⟨Set.add_mem_add ⟨x,hx,rfl⟩ hu,q⟩



lemma DeckReady.sliding (d : DeckReady s D) {C : Set (GL2 (Ade K))} (hC : IsCompact C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ L, IsCompact L ∧
      ∀ n, ∀ c ∈ C, ∀ t, ∃ g γ,
        rung K s n * c * g = wall K s γ * (upper t * (rung K s n * c)) ∧
        (point g * D - D).Bound (R * (Real.exp s)⁻¹ ^ n) L := by
  obtain ⟨T,hT,rep⟩ := adjust d.level hC
  let S := (fun z => slip z.1 z.2.1 z.2.2) ''
    (Ade.box K ×ˢ (C ×ˢ T))
  have hS : IsCompact S :=
    (Ade.box_compact.prod (hC.prod hT)).image (f := fun z => slip z.1 z.2.1 z.2.2)
      ((continuous_snd.fst.inv.mul (GL2.continuous_upper.comp (continuous_fst.mul continuous_snd.snd))).mul continuous_snd.fst)
  obtain ⟨M,m,L,hL,envelope⟩ := sway d.rough hS

  let f (v : Spot K none) (g : (GL2 (Ade K))) := fluct (v.place.readG g)
  have cf : Continuous (fun g => ∑ v, f v g) := continuous_finsetSum _
    (fun v _ => continuous_fluct.comp v.place.continuous_readG)
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn cf.continuousOn
  have one v g (hg : g ∈ S) : f v g ≤ max b 0 :=
    (Finset.single_le_sum (f := fun v => f v g) (fun _ _ => fluct_nonneg _)
      (Finset.mem_univ v)).trans ((le_abs_self _).trans ((hb _ hg).trans (le_max_left ..)))

  refine ⟨M * max b 0, by positivity, L,hL, fun n c hc t => ?_⟩
  obtain ⟨a,ha,q⟩ := rep t
  let u := Ade.diag a + t
  have mem z (hz : z ∈ Ade.box K) : slip z c u ∈ S :=
    ⟨(z,c,u), ⟨hz,hc,ha⟩, rfl⟩
  have hn := rear_box_one K d.pos n
  refine ⟨slip (Ade.dial K s ^ n)⁻¹.val c u, (upper a, 1), ?_, ?_⟩
  · rw [wall_main, map_upper, ← mul_assoc _ (upper t), ← upper_add,
      ← mul_assoc _ (rung K s n), rung, through]
    unfold slip u
    group
  · rw [mul_assoc, mul_comm (max _ _)]
    refine envelope _ (mem _ hn) (q _ hn c hc) _ (fun v => ?_)
    rw [slip_scale]
    have h1 : 1 ∈ Ade.box K := by simpa using rear_box_one K d.pos 0
    exact mul_le_mul_of_nonneg_left (one v _ (mem _ h1)) (by positivity)

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Holo.Laws -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma holoMean_spec (K : Type) [Field K] [NumberField K] :
    (holoMean K).Holo HoloPeriodic :=
  holoMean_of_compact (Ade.cocompact K)

lemma holoMean_const (K : Type) [Field K] [NumberField K] (c : ℂ) :
    holoMean K (fun _ => c) = c := by
  simpa only [(holoMean_spec K).mass, mul_one] using
    (holoMean K).eval_left c (continuous_const (y := 1))

variable {f g : Ade K → ℂ}

lemma holoMean_shift (hf : Continuous f) (pf : HoloPeriodic f) (x) :
    holoMean K (fun y => f (x+y)) = holoMean K f :=
  (holoMean_spec K).shift hf pf x

lemma holoMean_unique (hf : Continuous f) (pf : HoloPeriodic f)
    {A : Amp (Ade K)} (mass : ∀ c, A (fun _ => c) = c)
    (shift : ∀ y, A (fun x => f (y+x)) = A f) :
    A f = holoMean K f := by
  have r (x) : holoMean K (fun y => f (y+x)) = holoMean K f :=
    by simpa only [add_comm x] using holoMean_shift hf pf x
  simpa only [shift, r, mass, holoMean_const] using
    (holoMean K).swap A (F := fun y x => f (y+x)) (by fun_prop)

lemma holoMean_transport (hf : Continuous f) (pf : HoloPeriodic f)
    (p : Ade L → Ade K) (add : ∀ x y, p (x+y)=p x+p y)
    (hp : Continuous p)
    (pp : ∀ a : L, ∃ b : K, p (Ade.diag a) = Ade.diag b)
    (onto : Function.Surjective p) :
    holoMean L (fun y => f (p y)) = holoMean K f := by
  rw [← push_apply (p := p) _ hp hf]
  refine holoMean_unique hf pf (fun c => ?_) ?_
  · rw [push_apply _ hp continuous_const, holoMean_const]
  intro y
  obtain ⟨x, rfl⟩ := onto y
  rw [push_apply _ hp hf, push_apply _ hp (by fun_prop)]
  simp only [← add]
  refine holoMean_shift (f := f ∘ p) (by fun_prop) ?_ _
  intro a x
  obtain ⟨b, h⟩ := pp a
  change f _ = f _
  rw [add, h, pf]

lemma holoMean_scale (hf : Continuous f) (pf : HoloPeriodic f)
    {a : K} (ha : a ≠ 0) :
    holoMean K (fun y => f (Ade.diag a * y)) = holoMean K f := by
  refine holoMean_transport hf pf (Ade.diag a * ·) (mul_add _) (by fun_prop)
    (fun b => ⟨a*b, (map_mul ..).symm⟩) ?_
  intro x; exact ⟨Ade.diag a⁻¹ * x, by dsimp only; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]⟩

lemma holoMean_map (hf : Continuous f) (pf : HoloPeriodic f)
    (e : L ≃+* K) :
    holoMean L (fun y => f (Ade.map e.toRingHom y)) = holoMean K f := by
  refine holoMean_transport hf pf (Ade.map _) (map_add _) (Ade.continuous_map _)
    (fun b => ⟨_, Ade.map_diag ..⟩) ?_
  intro x; exact ⟨Ade.map e.symm.toRingHom x, by apply Ade.ext; intro r; apply B.ext; intro a; simp; congr 1; apply XL.Seed.Emb.ext; intro y; simp⟩

def tube (f : Ade K → ℂ) : Prop :=
  ∃ a, f = fun x => Ade.ψ (Ade.diag a * x)

lemma tube_tests : Tests (tube (K := K)) where
  cont := by rintro _ ⟨a, rfl⟩; exact Ade.continuous_ψ.comp (continuous_const.mul continuous_id)
  one := ⟨0, by simp⟩
  mul := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, by simp [add_mul, AddChar.map_add_eq_mul]⟩
  conj := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by
        funext; rw [map_neg, neg_mul, AddChar.map_neg_eq_inv]
        exact (Complex.inv_eq_conj (Ade.norm_ψ _)).symm⟩

lemma tube_sep (pf : HoloPeriodic f) (x y : Ade K)
    (he : ∀ h, tube h → h x = h y) : f x = f y := by
  obtain ⟨a, h⟩ := Ade.ψ_principal_aux (Ade.cocompact K) (x-y) (by
    intro a
    have : Ade.ψ (Ade.diag a * x) = Ade.ψ (Ade.diag a * y) := he _ ⟨a, rfl⟩
    rw [mul_comm, mul_sub, AddChar.map_sub_eq_div, this, div_self]
    exact norm_pos_iff.mp (by rw [Ade.norm_ψ]; exact zero_lt_one))
  rw [sub_eq_iff_eq_add.mp h, pf]

lemma holo_zero_of_coeff (hf : Continuous f) (pf : HoloPeriodic f)
    (he : ∀ a, holoMean K (fun x => Ade.ψ (Ade.diag a*x) * f x) = 0) :
    ∀ x, f x = 0 := by
  have hfs : Continuous (fun x => star (f x)) := hf.star
  have : (holoMean K).weigh f (fun x => star (f x)) =
      (0 : Amp (Ade K)) (fun x => star (f x)) := by
    apply tube_tests.eval_eq _ hfs
    · intro x y h
      rw [tube_sep pf x y h]
    rintro _ ⟨a, rfl⟩
    rw [weigh_apply _ hf (show Continuous (fun x => Ade.ψ (Ade.diag a * x)) from Ade.continuous_ψ.comp (continuous_const.mul continuous_id)), Amp.zero_apply]
    simpa only [mul_comm (f _)] using he a
  rw [Amp.zero_apply, weigh_apply _ hf hfs] at this
  intro x
  by_contra h
  have k (y) : (f y * star (f y)).re = ‖f y‖^2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hp := (holoMean_spec K).pos (f := fun y => f y * star (f y)) (hf.mul hf.star)
    (fun a x => by simp only [pf a x]) (fun x => by rw [k]; positivity)
    ⟨x, by rw [k]; positivity⟩
  rw [this] at hp; exact lt_irrefl _ hp

lemma holo_eq_of_coeff (hf : Continuous f) (pf : HoloPeriodic f)
    (hg : Continuous g) (pg : HoloPeriodic g)
    (he : ∀ a, holoMean K (fun x => Ade.ψ (Ade.diag a*x) * f x) =
      holoMean K (fun x => Ade.ψ (Ade.diag a*x) * g x)) :
    f = g := by
  have h : ∀ x, f x - g x = 0 := by
    refine holo_zero_of_coeff (hf.sub hg) (fun a x => by rw [pf, pg]) ?_
    intro a
    simp only [mul_sub]
    rw [eval_sub _ (show Continuous (fun x => Ade.ψ (Ade.diag a * x) * f x) from (Ade.continuous_ψ.comp (continuous_const.mul continuous_id)).mul hf)
      (show Continuous (fun x => Ade.ψ (Ade.diag a * x) * g x) from (Ade.continuous_ψ.comp (continuous_const.mul continuous_id)).mul hg), he, sub_self]
  exact funext fun x => sub_eq_zero.mp (h x)
end OAI.NumberTheory.RankCircuits.LT
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Gain -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped Pointwise

variable {D A : Amp (GL2 (Ade K))}


lemma Kills.cusp (h : Kills s D) {f : (GL2 (Ade K)) → ℂ} (hc : Continuous f) (p : Periodic s f) :
    Cuspidal (D.act f) := by
  let F x t := f (upper t * x)
  let H := holoMean K
  let f₀ x := H (F x)
  have c x : Continuous (F x) := hc.comp (GL2.continuous_upper.mul continuous_const)
  have per x : HoloPeriodic (F x) := by
    intro a t
    unfold F
    rw [upper_add, mul_assoc, ← map_upper, p.main]
  have center z (h : ∀ x, f (scalar z * x) = f x) x :
      f₀ (scalar z * x) = f₀ x := by
    refine congrArg H (funext fun t => ?_)
    unfold F
    rw [← mul_assoc, ← (scalar_commute _ _).eq, mul_assoc, h]
  have kill : D.act f₀ = 0 := by
    apply h f₀ (H.continuous (show Continuous (fun z : GL2 (Ade K) × Ade K => f (upper z.2 * z.1)) from hc.comp ((GL2.continuous_upper.comp continuous_snd).mul continuous_fst)))
    · intro u x
      calc
        _ = H (fun t => F x (u+t)) := by
          refine congrArg H (funext fun t => ?_)
          unfold F; rw [add_comm, upper_add, mul_assoc]
        _ = _ := holoMean_shift (c x) (per x) u
    · intro u x
      have main g : f (diagA (Ade.diagU u) * g) = f g := by
        have e := p.main (diagA u) g
        rw [map_diagA] at e
        exact e
      calc
        _ = H (fun t => F x (Ade.diag u⁻¹.val * t)) := by
          refine congrArg H (funext fun t => ?_)
          unfold F
          rw [← mul_assoc, through, mul_assoc, main, ← map_inv]
          rfl
        _ = _ := holoMean_scale (c x) (per x) u⁻¹.ne_zero
    · intro u
      refine center _ (fun x => ?_)
      have e := p.main (scalar u) x
      rw [map_scalar] at e
      exact e
    · exact center _ p.center
  intro x
  calc
    _ = H (fun t => D (fun g => F (x*g) t)) := by
      simp only [H, Amp.act_eq, F, mul_assoc]
    _ = D.act f₀ x := H.swap D (show Continuous (fun z : Ade K × GL2 (Ade K) => f (upper z.1 * (x * z.2))) from hc.comp ((GL2.continuous_upper.comp continuous_fst).mul (continuous_const.mul continuous_snd)))
    _ = 0 := by rw [kill]; rfl

lemma Kills.cusp_eigen (h : Kills s D) {f : (GL2 (Ade K)) → ℂ} (hc : Continuous f) (p : Periodic s f)
    {t : ℂ} (ne : t ≠ 0) (e : D.act f = t • f) :
    Cuspidal f := by
  intro x
  have q := h.cusp hc p x
  simp only [e, Pi.smul_apply, smul_eq_mul] at q
  rw [Amp.eval_left _ _ (show Continuous (fun t => f (upper t * x)) from hc.comp (GL2.continuous_upper.mul continuous_const))] at q
  exact (mul_eq_zero.mp q).resolve_left ne

lemma DeckReady.gain (d : DeckReady s D) (a : A.Smooth) {r : ℝ} (p : Tempo s A r) :
    Tempo s (D*A) ((Real.exp s)⁻¹ * r) := by
  have : Fact (0 < s) := ⟨d.pos⟩
  let q := (Real.exp s)⁻¹
  have q0 : 0 < q := by unfold q; positivity
  have r0 := p.pos
  refine ⟨mul_pos q0 r0, fun C hC => ?_⟩
  obtain ⟨b,B,-,hb⟩ := (holoMean K).bounded
  obtain ⟨R,rPrice,L,hL,slide⟩ := d.sliding hC
  obtain ⟨M,m,before⟩ := p.bound _ (hC.mul hL)
  have b0 := hb.nonneg
  refine ⟨b*R*M, by positivity, fun n c hc y => ?_⟩

  
  let x := rung K s n * c
  let f z := sheet s A z y
  have cf : Continuous f := continuous_sheet s A continuous_id continuous_const
  let f' := D.act f
  have cf' : Continuous f' := D.continuous_act cf
  have eqz z : sheet s (D*A) z y = f' z := sheet_left s a D z y
  have period : Periodic s f' := by
    intro γ z
    rw [← eqz, ← eqz]
    exact sheet_col s _ y γ z

  
  have diff t : ‖f' x - f' (upper t * x)‖ ≤ R*q^n * (M*r^n) := by
    obtain ⟨g,γ,e,cost⟩ := slide n c hc t
    change x*g = _ at e
    rw [norm_sub_rev, ← period γ, ← e]
    have val : (Amp.point g * D - D).act f x = f' (x*g) - f' x := by
      rw [Amp.sub_act, Pi.sub_apply, Amp.mul_act _ _ cf,
        Amp.point_act _ (D.continuous_act cf)]
    rw [← val, Amp.act_eq]
    apply cost.le (cf.comp (continuous_const.mul continuous_id)) (by positivity)
    intro u hu
    change ‖f (rung K s n * c * u)‖ ≤ _
    rw [mul_assoc]
    exact before n _ (Set.mul_mem_mul hc hu) y

  
  have quiet : holoMean K (fun t => f' (upper t * x)) = 0 :=
    d.kills.cusp cf (sheet_col s A y) x
  have cshift : Continuous (fun t => f' (upper t * x)) :=
    cf'.comp (continuous_upper.mul continuous_const)
  have e : holoMean K (fun t => f' x - f' (upper t * x)) = f' x := by
    rw [Amp.eval_sub _ continuous_const cshift, holoMean_const, quiet, sub_zero]
  rw [eqz, ← e,
    show b*R*M*((Real.exp s)⁻¹*r)^n = b * (R*q^n*(M*r^n)) by unfold q; ring]
  exact hb.le (continuous_const.sub cshift) (by positivity)
    (fun t _ => diff t)


lemma DeckReady.eventually_soft (d : DeckReady s D) :
    ∀ᶠ m : ℕ in atTop, Soft s (D ^ m) := by
  have : Fact (0 < s) := ⟨d.pos⟩
  obtain ⟨r,p⟩ := tempo s D
  let q := (Real.exp s)⁻¹
  have rate (n : ℕ) :
      (D ^ (n+1)).Smooth ∧ Tempo s (D ^ (n+1)) (q^n * r) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, zero_add, pow_one]
      exact ⟨d.smooth,p⟩
    | succ n ih =>
      rw [pow_succ' D, pow_succ' q, mul_assoc]
      exact ⟨ih.1.mul_left _, d.gain ih.1 ih.2⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (Real.one_lt_exp_iff.mpr d.pos)
  have small : q^n * r ≤ 1 := by
    unfold q
    rw [inv_pow]
    exact (inv_mul_le_one₀ (by positivity)).mpr hn.le
  have a := (rate n).2.soft small (rate n).1
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  rw [← Nat.sub_add_cancel hm, pow_add]
  exact a.left _

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Done -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

theorem playback : Playback where
  records := by
    intro K _ _ s σ D S d p hs
    have : Fact (0 < s) := ⟨d.pos⟩
    have t := spin_of s hs
    filter_upwards [d.eventually_soft, eventually_gt_atTop 0] with m soft hm
    obtain ⟨e⟩ := ensemble d.selfadj p hm soft
    have tone i : D.act (e.v i).val = e.t i • (e.v i).val :=
      (sound_eigen_iff ..).mp (e.tone i)
    exact ⟨{
      τ := response s σ (D^(2*m))
      read := response_read t e.soft2
      cyclic := fun hc h => response_cyclic t e.soft2 (hc.pow_right _) h

      I := e.I
      v := fun i => (e.v i).val
      t := e.t
      ξ := e.factor σ

      cont := fun i => (audible (e.v i)).cont
      bounded := fun i => (audible (e.v i)).bound
      periodic := fun i => (audible (e.v i)).periodic
      cusp := fun i => d.kills.cusp_eigen (audible (e.v i)).cont
        (audible (e.v i)).periodic (e.active i) (tone i)
      nonzero := fun i h => e.live i (Subtype.ext h)
      separate := e.separate
      tone := tone
      tone_ne := e.active
      eigen := fun h i => by
        obtain ⟨b,h₁,h₂⟩ := e.knob i h
        exact ⟨b,(sound_eigen_iff ..).mp h₁,(sound_eigen_iff ..).mp h₂⟩
      fixed := e.fixed
      covers := fun hc hb hp => e.covers ⟨hc,hp,hb⟩
      plays := e.plays t }⟩

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Post -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open XL.Auto

variable {K : Type} [Field K] [NumberField K]

lemma Rooted.postG (v : Place K) (g : GL2 v.F) :
    Rooted {v} (v.postG g) :=
  fun _ hw => Place.readG_postG_of_ne hw g

lemma Amp.Local.postG (v : Place K) (A : Amp (GL2 v.F)) :
    (A.push v.postG).Local {v} :=
  (A.within_univ.push _).mono (by rintro _ ⟨_,_,rfl⟩; exact Rooted.postG _ _)

lemma Rooted.postRow (r : Row) (g : GL2 (B K r)) :
    Rooted {v | v.row = r} (Ade.postG r g) := by
  intro w hw
  change w.readG _ = _
  rw [w.readG_def, Ade.getG_postG_of_ne hw, map_one]

lemma Amp.Local.postRow (r : Row) (A : Amp (GL2 (B K r))) :
    (A.push (Ade.postG r)).Local {v | v.row = r} :=
  (A.within_univ.push _).mono (by rintro _ ⟨_,_,rfl⟩; exact Rooted.postRow _ _)

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Key -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

structure Key (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) where
  p : Nat.Primes
  mem : p ∈ S
  v : Spot K (some p)

namespace Key

abbrev loc (j : Key K S) := j.v.place

variable (j : Key K S)

lemma loc_inj : Function.Injective (loc : Key K S → Place K) := by
  rintro ⟨p,h,v⟩ ⟨q,h',w⟩ e
  cases e
  rfl

lemma sep {j k : Key K S} (h : j ≠ k) :
    Disjoint ({j.loc} : Set _) {k.loc} :=
  Set.disjoint_singleton.mpr (loc_inj.ne h)

lemma arch (v : Spot K none) : Disjoint ({v.place} : Set _) {j.loc} :=
  Set.disjoint_singleton.mpr (fun h => by cases h)

lemma bad : Disjoint (badPlaces K S) {j.loc} :=
  Set.disjoint_right.mpr (by
    rintro _ rfl ⟨p,hp,e⟩
    exact hp ((Option.some.inj e) ▸ j.mem))

def away (j : Key K S) : Set (Place K) := {j.loc}ᶜ

lemma sub_away {s : Set (Place K)} (h : Disjoint s {j.loc}) : s ⊆ j.away :=
  Set.subset_compl_iff_disjoint_right.mpr h

lemma disjoint_away : Disjoint ({j.loc} : Set _) j.away := disjoint_compl_right

def under (f : K →+* E) (j : Key E S) : Key K S := ⟨j.p,j.mem,j.v.under f⟩

lemma under_surj (f : K →+* E) : Function.Surjective (under f (S:=S)) := by
  rintro ⟨p,h,v⟩
  obtain ⟨w,rfl⟩ := Spot.under_surjective f v
  exact ⟨⟨p,h,w⟩, rfl⟩

end Key

def finPlaces (K : Type) [Field K] [NumberField K] : Set (Place K) :=
  {v | v.row ≠ none}

lemma fin_arch (v : Spot K none) : Disjoint (finPlaces K) {v.place} :=
  Set.disjoint_right.mpr (by rintro _ rfl h; exact h rfl)

lemma fin_key (j : Key K S) : {j.loc} ⊆ finPlaces K :=
  Set.singleton_subset_iff.mpr (fun e => by cases e)

lemma fin_bad : badPlaces K S ⊆ finPlaces K := by
  rintro v ⟨_,_,e⟩ h
  rw [h] at e
  cases e

lemma fin_cases (S : Set Nat.Primes) {u : Place K} (h : u ∈ finPlaces K) :
    u ∈ badPlaces K S ∨ ∃ j : Key K S, j.loc = u := by
  rcases u with ⟨_|p,v⟩
  · exact (h rfl).elim
  by_cases hp : p ∈ S
  · exact .inr ⟨⟨p,hp,v⟩,rfl⟩
  · exact .inl ⟨p,hp,rfl⟩

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Ledger -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match



structure Ledger (I α R : Type*) [Mul R] where
  allows : I → Set α → R → Prop
  mul {i c c' r s} : allows i c r → allows i c' s → Disjoint c c' →
    allows i (c ∪ c') (r*s)
  commute {i j c c' r s} : allows i c r → allows j c' s → i ≠ j → Commute r s

namespace Ledger

variable {I α R : Type*}

section Monoid
variable [Monoid R] (L : Ledger I α R)


inductive Batch : Set I → Set α → R → Prop
  | one : Batch ∅ ∅ 1
  | cons {i c r M c' s} (hr : L.allows i c r) (hs : Batch M c' s)
      (hi : i ∉ M) (hd : Disjoint c c') :
      Batch (insert i M) (c ∪ c') (r*s)

variable {L}

theorem Batch.pre {i c r} (hr : L.allows i c r)
    {M c' s} (hs : L.Batch M c' s) (hd : Disjoint c c') :
    L.Batch (insert i M) (c ∪ c') (r*s) := by
  induction hs with
  | one => exact .cons hr .one (by simp) hd
  | @cons j b x M d y hx hy hj dd ih =>
    obtain ⟨hcb,hcd⟩ := Set.disjoint_union_right.mp hd
    rcases eq_or_ne i j with rfl | h
    · rw [Set.insert_idem, ← Set.union_assoc, ← mul_assoc]
      exact .cons (L.mul hr hx hcb) hy hj (Set.disjoint_union_left.mpr ⟨hcd,dd⟩)
    · rw [(L.commute hr hx h).left_comm, Set.union_left_comm, Set.insert_comm]
      exact .cons hx (ih hcd) (by simp [Ne.symm h,hj])
        (Set.disjoint_union_right.mpr ⟨hcb.symm,dd⟩)

theorem Batch.mul {M c r N c' s} (hr : L.Batch M c r) (hs : L.Batch N c' s)
    (hd : Disjoint c c') : L.Batch (M ∪ N) (c ∪ c') (r*s) := by
  induction hr with
  | one => simpa
  | cons hx _ _ dd ih =>
    obtain ⟨dx,dy⟩ := Set.disjoint_union_left.mp hd
    rw [mul_assoc, Set.union_assoc, Set.insert_union]
    exact (ih dy).pre hx (Set.disjoint_union_right.mpr ⟨dd,dx⟩)


def Safe (L : Ledger I α R) (P : R → Prop) (e : Set α) (x : R) : Prop :=
  ∀ r s, (∀ ⦃M c y⦄, L.Batch M c y → c ⊆ e → P (r*y*s)) → P (r*x*s)

variable {P : R → Prop} {e e' : Set α} {x y : R}

theorem Safe.mono (hx : L.Safe P e x) (h : e ⊆ e') : L.Safe P e' x :=
  fun r s t ↦ hx r s fun _ _ _ hm hc ↦ t hm (hc.trans h)

theorem safe_one : L.Safe P e 1 := fun _ _ t ↦ t .one (Set.empty_subset _)

theorem safe_of {i : I} (h : L.allows i e x) : L.Safe P e x :=
  fun _ _ t ↦ t (M := insert i ∅) (c := e)
    (by simpa using Batch.cons h .one (by simp) (by simp)) (Set.Subset.refl _)

theorem Safe.mul (hx : L.Safe P e x) (hy : L.Safe P e' y) (hd : Disjoint e e') :
    L.Safe P (e ∪ e') (x*y) := by
  intro r s t
  rw [← mul_assoc r, mul_assoc]
  apply hx
  intro M c x hx' hc
  rw [← mul_assoc]
  apply hy
  intro N d y hy' hd'
  rw [mul_assoc r x y]
  exact t (hx'.mul hy' (hd.mono hc hd')) (Set.union_subset_union hc hd')

theorem Safe.check (hx : L.Safe P e x) (h : ∀ ⦃M c y⦄, L.Batch M c y → P y) :
    P x := by
  simpa using hx 1 1 (fun _ _ _ b _ ↦ by simpa using h b)

end Monoid
end Ledger
end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Disjoint -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open XL.Auto Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

namespace Match

lemma view_map {r : Row} {v : Spot F r} {w : Spot E r} (f : F →+* E) (h : w.under f = v)
    (g : GL2 (Ade F)) :
    GL2.map w.place.read (GL2.map (Ade.map f) g) =
      GL2.map (Spot.map f h) (GL2.map v.place.read g) := by
  apply GL2.ext <;> simp [Place.read_def]

end Match

namespace Rooted

lemma map {S : Set (Place F)} {g} (h : Rooted S g) (f : F →+* E) :
    Rooted (Place.under f ⁻¹' S) (GL2.map (Ade.map f) g) := by
  rintro ⟨r,w⟩ hw
  rw [Match.view_map (w:=w) f rfl g, h (w.under f).place hw, map_one]

lemma traceDet_joint {S T : Set (Place E)} {x y} (hx : Rooted S x) (hy : Rooted T y)
    (d : Disjoint S T) :
    traceDet (x*y) = traceDet x + traceDet y - traceDet 1 := by
  have e (w : Place E) :
      Prod.map w.read w.read (traceDet (x*y)) = Prod.map w.read w.read (traceDet x)
        + Prod.map w.read w.read (traceDet y) - Prod.map w.read w.read (traceDet 1) := by
    rw [← traceDet_map, ← traceDet_map, ← traceDet_map, ← traceDet_map, map_mul, map_one]
    by_cases hw : w ∈ S
    · rw [hy w (Set.disjoint_left.mp d hw), mul_one, add_sub_cancel_right]
    · rw [hx w hw, one_mul, add_sub_cancel_left]
  apply Prod.ext <;> apply Ade.ext_place <;> intro w
  · rw [Prod.fst_sub, Prod.fst_add, map_sub, map_add]
    exact congrArg Prod.fst (e w)
  · rw [Prod.snd_sub, Prod.snd_add, map_sub, map_add]
    exact congrArg Prod.snd (e w)

variable {t : Flight F E} {S T : Set (Place F)}

lemma flight_iter {x} (h : Rooted ((Set.preimage (Place.under t.i)) S) x) (n : ℕ) :
    Rooted ((Set.preimage (Place.under t.i)) S) ((GL2.map (Ade.map t.job))^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (ih.map _).mono ?_
    have e : t.job.comp t.i = t.i := RingHom.ext fun x => (t.fixed _).mpr ⟨x,rfl⟩
    intro w
    change ((w.spot.under t.job).under t.i).place ∈ S → (w.spot.under t.i).place ∈ S
    rw [← Spot.under_comp, e]
    exact id

lemma flight_fold {x} (h : Rooted ((Set.preimage (Place.under t.i)) S) x) (n : ℕ) :
    Rooted ((Set.preimage (Place.under t.i)) S) (bfold (GL2.map (Ade.map t.job)) n x) := by
  induction n with
  | zero => rw [bfold_zero]; exact one _
  | succ n ih => rw [bfold_succ]; exact ih.mul (h.flight_iter n)

lemma flight_fold_mul {x y} (hx : Rooted ((Set.preimage (Place.under t.i)) S) x) (hy : Rooted ((Set.preimage (Place.under t.i)) T) y)
    (d : Disjoint S T) (n : ℕ) :
    bfold (GL2.map (Ade.map t.job)) n (x*y) = bfold (GL2.map (Ade.map t.job)) n x * bfold (GL2.map (Ade.map t.job)) n y :=
  bfold_mul (GL2.map (Ade.map t.job)) x y (fun i j =>
    (hy.flight_iter i).commute (hx.flight_iter j) (d.symm.preimage _)) _

lemma joint_up {x y} (hx : Rooted ((Set.preimage (Place.under t.i)) S) x) (hy : Rooted ((Set.preimage (Place.under t.i)) T) y)
    (d : Disjoint S T) :
    t.castUp (x*y) = t.castUp x + t.castUp y - traceDet 1 := by
  unfold Flight.castUp
  rw [hx.flight_fold_mul hy d]
  exact (hx.flight_fold _).traceDet_joint (hy.flight_fold _) (d.preimage _)

lemma joint_down (t : Flight F E) {x y} (hx : Rooted S x) (hy : Rooted T y)
    (d : Disjoint S T) :
    t.castDown (x*y) = t.castDown x + t.castDown y - traceDet 1 := by
  unfold Flight.castDown
  rw [map_mul]
  exact (hx.map _).traceDet_joint (hy.map _) (d.preimage _)

end Rooted

private lemma joint {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] {A B : Amp G} {S T : Set G} (a : A.Within S) (b : B.Within T)
    {p : G → X} {j : X × X → X} (hp : Continuous p) (hj : Continuous j)
    (e : ∀ x ∈ S, ∀ y ∈ T, p (x*y) = j (p x,p y)) :
    (A*B).push p = ((A.push p).prod (B.push p)).push j := by
  rw [mul_def, push_push _ (by fun_prop) hp,
      prod_push _ _ hp hp, push_push _ (by fun_prop) hj]
  exact (a.prod b).push_eq (by fun_prop) (by fun_prop) fun _ h => e _ h.1 _ h.2

lemma Flight.Matches.mul {t : Flight F E} {S T : Set (Place F)}
    {A B : Amp (GL2 (Ade E))} {C D : Amp (GL2 (Ade F))}
    (a : t.Matches A C) (b : t.Matches B D)
    (ha : A.Local (Place.under t.i ⁻¹' S)) (hc : C.Local S)
    (hb : B.Local (Place.under t.i ⁻¹' T)) (hd : D.Local T) (d : Disjoint S T) :
    t.Matches (A*B) (C*D) := by
  let X := Ade E × Ade E
  have hj : Continuous (fun z : X × X => z.1 + z.2 - traceDet 1) := by unfold X; fun_prop
  unfold Flight.Matches at *
  rw [joint ha hb t.continuous_castUp hj (fun _ hx _ hy => Rooted.joint_up hx hy d),
      joint hc hd t.continuous_castDown hj (fun _ hx _ hy => Rooted.joint_down t hx hy d), a, b]

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Desk -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

abbrev Parcel (K : Type) [Field K] [NumberField K] := Amp (GL2 (Ade K))

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


structure Stamp (t : Flight F E) (s : Set (Place F)) (A : Parcel E) (B : Parcel F) : Prop where
  hi : A.Local (Place.under t.i ⁻¹' s)
  lo : B.Local s
  ok : t.Matches A B


structure Rule (t : Flight F E) (α : Type) (s : Set (Place F)) where
  takes : Set α → Parcel E → Parcel F → Prop
  mul {c d A B C D} : takes c A B → takes d C D → Disjoint c d → takes (c ∪ d) (A*C) (B*D)
  check {c A B} : takes c A B → Stamp t s A B


structure Desk (t : Flight F E) (α ι : Type) where
  zone : ι → Set (Place F)
  sep : Pairwise fun i j => Disjoint (zone i) (zone j)
  rule (i : ι) : Rule t α (zone i)

variable {t : Flight F E} {α ι : Type} {s : Set (Place F)}

namespace Desk
variable (D : Desk t α ι)

def ledger : Ledger ι α (Parcel E × Parcel F) where
  allows i c p := (D.rule i).takes c p.1 p.2
  mul {_} := fun a b hd => (D.rule _).mul a b hd
  commute {i j _ _ _ _} a b e := by
    have x := (D.rule i).check a
    have y := (D.rule j).check b
    exact Prod.ext (x.hi.commute y.hi ((D.sep e).preimage _)) (x.lo.commute y.lo (D.sep e))

private lemma batch_ok {M c p} (h : D.ledger.Batch M c p) :
    Stamp t (⋃ i ∈ M, D.zone i) p.1 p.2 := by
  induction h with
  | one => exact ⟨.one _, .one _, .one t⟩
  | @cons i _ _ M _ _ hr _ hi _ ih =>
    have x := (D.rule i).check hr
    have d : Disjoint (D.zone i) (⋃ j ∈ M, D.zone j) :=
      Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj =>
        D.sep (ne_of_mem_of_not_mem hj hi).symm
    rw [Set.biUnion_insert]
    refine ⟨?_, (x.lo.mono Set.subset_union_left).mul (ih.lo.mono Set.subset_union_right),
      x.ok.mul ih.ok x.hi x.lo ih.hi ih.lo d⟩
    rw [Set.preimage_union]
    exact (x.hi.mono Set.subset_union_left).mul (ih.hi.mono Set.subset_union_right)


def Safe (c : Set α) (A : Parcel E) (B : Parcel F) : Prop :=
  D.ledger.Safe (fun p => t.Matches p.1 p.2) c (A,B)

namespace Safe
variable {D} {c d : Set α} {A A' : Parcel E} {B B' : Parcel F}

lemma check (h : D.Safe c A B) : t.Matches A B :=
  Ledger.Safe.check (L:=D.ledger) (P:=fun p => t.Matches p.1 p.2) (x:=(A,B)) h fun _ _ _ b => (D.batch_ok b).ok

lemma one : D.Safe c 1 1 := Ledger.safe_one

lemma of_rule (i : ι) (h : (D.rule i).takes c A B) : D.Safe c A B :=
  Ledger.safe_of (i:=i) h

lemma mono (h : D.Safe c A B) (e : c ⊆ d) : D.Safe d A B :=
  Ledger.Safe.mono h e

lemma join (h : D.Safe c A B) (h' : D.Safe d A' B') (hd : Disjoint c d) :
    D.Safe (c ∪ d) (A*A') (B*B') :=
  Ledger.Safe.mul (x:=(A,B)) (y:=(A',B')) h h' hd

lemma mul (h : D.Safe c A B) (h' : D.Safe ∅ A' B') :
    D.Safe c (A*A') (B*B') :=
  (h.join h' (by simp)).mono (by simp)

lemma pow (h : D.Safe ∅ A B) (n : ℕ) : D.Safe ∅ (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma zero : D.Safe c 0 0 := by
  intro r s _
  simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, zero_mul]
  exact .zero t

lemma add (h : D.Safe c A B) (h' : D.Safe c A' B') : D.Safe c (A+A') (B+B') := by
  intro r s b
  simp only [Prod.fst_mul, Prod.snd_mul, mul_add, add_mul]
  exact (h r s b).add (h' r s b)

lemma smul (h : D.Safe c A B) (z : ℂ) : D.Safe c (z • A) (z • B) := by
  intro r s b
  simp only [Prod.fst_mul, Prod.snd_mul, mul_smul_comm, smul_mul_assoc]
  exact (h r s b).smul z

lemma sum {τ : Type*} {u : Finset τ} {a : τ → Parcel E} {b : τ → Parcel F}
    (h : ∀ i ∈ u, D.Safe c (a i) (b i)) :
    D.Safe c (∑ i ∈ u, a i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma list {τ : Type*} {l : List τ} {a : τ → Parcel E} {b : τ → Parcel F}
    (h : ∀ i ∈ l, D.Safe ∅ (a i) (b i)) :
    D.Safe ∅ (l.map a).prod (l.map b).prod := by
  induction l with
  | nil => exact one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact hi.mul (ih hl)

private lemma through {G τ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {l : Filter τ} {a : τ → Amp G} {u : Amp G}
    (ha : ∀ f, Continuous f → Tendsto (fun i => a i f) l (𝓝 (u f)))
    (r s : Amp G) {f} (hf : Continuous f) :
    Tendsto (fun i => (r*a i*s) f) l (𝓝 ((r*u*s) f)) := by
  have e (v : Amp G) :
      (r*v*s) f = v (fun y => r (fun x => s (fun z => f (x*y*z)))) := by
    rw [Amp.mul_apply _ _ hf, Amp.mul_apply _ _ (s.continuous (hf.comp continuous_mul))]
    exact swap r v (s.continuous (hf.comp ((continuous_fst.fst.mul continuous_fst.snd).mul continuous_snd)))
  simp only [e]
  exact ha _ (r.continuous (s.continuous (hf.comp ((continuous_fst.snd.mul continuous_fst.fst).mul continuous_snd))))

lemma lim {τ : Type*} {l : Filter τ} [l.NeBot] {a : τ → Parcel E} {b : τ → Parcel F}
    (ha : ∀ f, Continuous f → Tendsto (fun i => a i f) l (𝓝 (A f)))
    (hb : ∀ g, Continuous g → Tendsto (fun i => b i g) l (𝓝 (B g)))
    (h : ∀ᶠ i in l, D.Safe c (a i) (b i)) : D.Safe c A B := by
  intro r s m
  simp only [Prod.fst_mul, Prod.snd_mul]
  apply Flight.Matches.iff.mpr
  intro f hf
  refine tendsto_nhds_unique_of_eventuallyEq
    (through ha r.1 s.1 (hf.comp t.continuous_castUp)) (through hb r.2 s.2 (hf.comp t.continuous_castDown)) ?_
  exact h.mono fun _ hi => (hi r s m).eval hf

end Safe
end Desk

namespace Rule
variable {A : Parcel E} {B : Parcel F}


def fixed (h : Stamp t s A B) (a : A*A=A) (b : B*B=B) : Rule t α s where
  takes _ X Y := X = A ∧ Y = B
  mul := by rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ _; exact ⟨a,b⟩
  check := by rintro _ _ _ ⟨rfl,rfl⟩; exact h


def once (h : Stamp t s A B) (a : A*A=A) (b : B*B=B) (i : α) : Rule t α s where
  takes c X Y := (X = A ∧ Y = B) ∨
    (i ∈ c ∧ Stamp t s X Y ∧ A*X=X ∧ X*A=X ∧ B*Y=Y ∧ Y*B=Y)
  mul := by
    rintro c d X Y X' Y' (⟨rfl,rfl⟩|⟨m,hx,p,q,r,u⟩) (⟨rfl,rfl⟩|⟨n,hy,p',q',r',u'⟩) hd
    · exact .inl ⟨a,b⟩
    · rw [p',r']
      exact .inr ⟨Or.inr n,hy,p',q',r',u'⟩
    · rw [q,u]
      exact .inr ⟨Or.inl m,hx,p,q,r,u⟩
    · exact (Set.disjoint_left.mp hd m n).elim
  check := by
    rintro _ _ _ (⟨rfl,rfl⟩|k)
    · exact h
    · exact k.2.1


def word {τ : Type*} (x : τ → Parcel E) (y : τ → Parcel F)
    (h : ∀ l : List τ, Stamp t s (l.map x).prod (l.map y).prod) : Rule t α s where
  takes _ X Y := ∃ l : List τ, X = (l.map x).prod ∧ Y = (l.map y).prod
  mul := by
    rintro _ _ _ _ _ _ ⟨l,rfl,rfl⟩ ⟨m,rfl,rfl⟩ _
    exact ⟨l ++ m, by simp⟩
  check := by rintro _ _ _ ⟨l,rfl,rfl⟩; exact h l

lemma word_take {τ : Type*} {x : τ → Parcel E} {y : τ → Parcel F}
    {h : ∀ l : List τ, Stamp t s (l.map x).prod (l.map y).prod} {c : Set α} (i : τ) :
    (word x y h).takes c (x i) (y i) :=
  ⟨[i], by simp⟩

end Rule

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Center -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def bell : Amp (Ade E)ˣ →⋆ₐ[ℂ] Amp (GL2 (Ade E)) :=
  pushHom GL2.scalar GL2.continuous_scalar

lemma scalar_commute (z : (Ade E)ˣ) (A : Amp (GL2 (Ade E))) :
    Commute (point (GL2.scalar z)) A :=
  (within_point _).commute A.within_univ (by rintro _ rfl y _; exact GL2.scalar_commute ..)

lemma bell_commute (C : Amp (Ade E)ˣ) (A : Amp (GL2 (Ade E))) : Commute (bell C) A :=
  (C.within_univ.push GL2.scalar).commute_of_point
    (by rintro _ ⟨_,_,rfl⟩; exact scalar_commute ..)

variable (t : Flight F E)

lemma continuous_send : Continuous t.NAU :=
  Units.continuous_map (by exact Ade.continuous_normMap _)

def carry : Amp (Ade E)ˣ →⋆ₐ[ℂ] Amp (Ade F)ˣ :=
  pushHom t.NAU (continuous_send t)

lemma norm_fold (z : (Ade E)ˣ) :
    ↑(bfold (Ade.mapU t.job) t.d z : (Ade E)ˣ) = Ade.map t.i (t.NAU z) := by
  change _ = Ade.map t.i (t.NA z)
  rw [t.i_NA, ← bfold_comm]
  exact map_bfold (Units.coeHom (Ade E)) (σ := Ade.mapU t.job) (τ := Ade.map t.job) (fun _ => rfl) t.d z

lemma ring_both {A : Amp (GL2 (Ade E))} {B : Amp (GL2 (Ade F))}
    (h : t.Matches A B) (Z : Amp (Ade E)ˣ) :
    t.Matches (A * bell Z) (B * bell (carry t Z)) := by
  rw [← (bell_commute _ A).eq, ← (bell_commute _ B).eq]
  apply Flight.Matches.iff.mpr
  intro f hf
  simp only [bell, carry, pushHom_apply]
  have hfup : Continuous (fun x => f (t.castUp x)) := hf.comp t.continuous_castUp
  have hfdn : Continuous (fun x => f (t.castDown x)) := hf.comp t.continuous_castDown
  rw [Amp.mul_apply _ _ hfup, Amp.mul_apply _ _ hfdn,
      push_apply _ GL2.continuous_scalar (A.continuous (hfup.comp continuous_mul)),
      push_apply _ GL2.continuous_scalar (B.continuous (hfdn.comp continuous_mul)),
      push_apply _ (continuous_send t) (B.continuous (hfdn.comp ((GL2.continuous_scalar.comp continuous_fst).mul continuous_snd)))]
  refine congrArg _ (funext fun z => ?_)
  simp only [t.castUp_scalar_mul, norm_fold, t.castDown_scalar_mul]
  let b := Ade.map t.i (t.NAU z)
  exact h.eval (f := fun p => f (b * p.1, b^2 * p.2)) (hf.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)))

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Cap -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]


structure Pith (s : ℝ) (f : (Ade K)ˣ → ℂ) : Prop where
  rat (a : Kˣ) (x) : f (Ade.diagU a * x) = f x
  dial (x) : f (Ade.dial K s * x) = f x

structure Cap (s : ℝ) (S : Set (Ade K)ˣ) (C : Amp (Ade K)ˣ) : Prop where
  has : Ade.dial K s ∈ S
  self : star C = C
  around : C.Within S
  mass : C.mass = 1
  shift {f} : Continuous f → Pith s f →
    ∀ z ∈ S, C (fun x => f (z*x)) = C f

def Dome (K : Type) [Field K] [NumberField K] (s : ℝ) : Prop :=
  ∃ B : Set (Ade K)ˣ, IsCompact B ∧ ∀ x, ∃ a j, Ade.diagU a * Ade.dial K s ^ (j : ℤ) * x ∈ B

namespace Cap

variable {s : ℝ} {S : Set (Ade K)ˣ} {C : Amp (Ade K)ˣ}


private lemma iter {f : (Ade K)ˣ → ℂ} (h : Pith s f) (x) (j : ℤ) :
    f (Ade.dial K s ^ j * x) = f x := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, mul_assoc, h.dial, ih]
  | pred j ih =>
    rw [← h.dial, ← mul_assoc, ← zpow_one_add, ← add_sub_assoc, add_sub_cancel_left, ih]

lemma exists_cap (hd : Dome K s) : ∃ C : Amp (Ade K)ˣ, Cap s Set.univ C := by
  obtain ⟨B,hB,e⟩ := hd
  obtain ⟨A,hA⟩ := exists_halo (P:=Pith s) B hB (by
    intro x
    obtain ⟨a,j,m⟩ := e x
    exact ⟨_,m,fun f hf z => by rw [mul_left_comm z _ x, mul_assoc, hf.rat, iter hf]⟩)
  have mass : A.mass = 1 := hA.mass
  refine ⟨A*star A,trivial,by rw [star_mul, star_star], within_univ _,
    by rw [mass_mul, mass_star, mass, star_one, mul_one], ?_⟩
  intro f hf h z _
  rw [Amp.mul_apply _ _ (show Continuous (fun x => f (z * x)) from hf.comp (continuous_const.mul continuous_id)), Amp.mul_apply _ _ hf]
  simp only [← mul_assoc]
  apply hA.shift (f:=fun x => star A (fun y => f (x*y))) ((star A).continuous (hf.comp continuous_mul))
  exact ⟨fun a x => by simp only [mul_assoc, h.rat], fun x => by simp only [mul_assoc, h.dial]⟩

lemma down {t : Flight K E} {u : ℝ} {A : Amp (Ade E)ˣ} (a : Cap s Set.univ A)
    (e : t.NAU (Ade.dial E s) = Ade.dial K u) :
    Cap u (Set.range t.NAU) (carry t A) where
  has := ⟨_, e⟩
  self := by rw [← map_star, a.self]
  around := (a.around.push t.NAU).mono (Set.image_subset_range ..)
  mass := (mass_push _ (continuous_send t)).trans a.mass
  shift := by
    rintro f hf h _ ⟨z,rfl⟩
    simp only [carry, pushHom_apply]
    rw [push_apply _ (continuous_send t) (by fun_prop), push_apply _ (continuous_send t) hf]
    simp only [← map_mul]
    refine a.shift (hf.comp (continuous_send t)) ⟨?_,?_⟩ z trivial
    · intro y x
      have n : t.NAU (Ade.diagU y) = Ade.diagU (Units.map t.N y) :=
        Units.ext (Ade.normMap_diag t.i y)
      simp only [Function.comp_apply, map_mul, n, h.rat]
    · intro x
      simp only [Function.comp_apply, map_mul, e, h.dial]

lemma self_bell (c : Cap s S C) : star (bell C) = bell C := by rw [← map_star, c.self]

lemma bell_act {f : GL2 (Ade K) → ℂ} (C : Amp (Ade K)ˣ) (hf : Continuous f) (g) :
    (bell C).act f g = C (fun z => f (GL2.scalar z * g)) := by
  rw [act_eq, bell, pushHom_apply, push_apply _ GL2.continuous_scalar (by fun_prop)]
  exact congrArg _ (funext fun z => congrArg f (GL2.scalar_commute g z).symm.eq)

end Cap

def Core (S : Set (Ade K)ˣ) (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ z ∈ S, ∀ g, f (GL2.scalar z * g) = f g

namespace Cap

variable {s : ℝ} {S : Set (Ade K)ˣ} {C : Amp (Ade K)ˣ}
  {f : GL2 (Ade K) → ℂ}

lemma preserve (c : Cap s S C) (hf : Continuous f) (h : Core S f) :
    (bell C).act f = f := by
  funext g
  rw [bell_act C hf]
  exact (c.around (hf.comp (GL2.continuous_scalar.mul continuous_const)) continuous_const (fun z hz => h z hz g)).trans
    (by rw [eval_const, c.mass, one_mul])

lemma enforce (c : Cap s S C) (hf : Continuous f)
    (hr : ∀ (x : Kˣ) g, f (GL2.scalar (Ade.diagU x) * g) = f g)
    (hd : ∀ g, f (GL2.scalar (Ade.dial K s) * g) = f g) :
    Core S ((bell C).act f) := by
  intro z hz g
  rw [bell_act C hf, bell_act C hf]
  simp only [← mul_assoc, ← map_mul, mul_comm _ z]
  refine c.shift (f:=fun x => f (GL2.scalar x * g)) (hf.comp (GL2.continuous_scalar.mul continuous_const)) ⟨?_,?_⟩ _ hz
  · intro x y; rw [map_mul, mul_assoc, hr]
  · intro y; rw [map_mul, mul_assoc, hd]

end Cap

lemma Core.after {S : Set (Ade K)ˣ} {f : GL2 (Ade K) → ℂ} (h : Core S f)
    (A : Amp (GL2 (Ade K))) : Core S (A.act f) :=
  fun z hz g => by simp only [act_eq, mul_assoc, h z hz]

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Atom -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Filter Topology Polynomial MeasureTheory
open Polynomial.Chebyshev

private lemma ae_small : ∀ᵐ x ∂measureT, |x| ≤ 1 :=
  (ae_restrict_mem (μ := volume.withDensity _) measurableSet_Ioc).mono fun _ hx ↦
    abs_le.mpr ⟨hx.1.le, hx.2⟩

private theorem controlled (L : Polynomial ℝ →ₗ[ℝ] ℂ)
    (hL : Summable (fun n : ℕ ↦ L (T ℝ n))) (P : Polynomial ℝ) :
    ‖L P‖ ≤ (∫ x, |P.eval x| ∂measureT) * ∑' n : ℕ, ‖L (T ℝ n)‖ := by
  obtain ⟨a,s,ha⟩ : ∃ (a : ℕ → ℝ) (s : Finset ℕ), (∑ n ∈ s, a n • T ℝ n) = P := by
    let B := (chebyshevTsequence ℝ).basis fun i ↦
      isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (Sequence.ne_zero _ _))
    use B.repr P, (B.repr P).support
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, B, Sequence.basis_eq_self]
      using! B.linearCombination_repr P
  let Z := ∫ x, |P.eval x| ∂measureT
  have ha' : ∀ n ∈ s, |a n| ≤ Z := by
    intro n hn
    let I (q : Polynomial ℝ) := ∫ x, q.eval x * (T ℝ n).eval x ∂measureT
    have hnn : 1 ≤ I (T ℝ n) := by
      unfold I
      rcases eq_or_ne n 0 with rfl | h
      · rw [Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
        linarith [Real.two_le_pi]
      rw [integral_T_real_mul_self_measureT_of_ne_zero h]
      linarith [Real.two_le_pi]

    have hI : I P = a n * I (T ℝ n) := by
      calc
        _ = ∑ m ∈ s, a m * I (T ℝ m) := by
          unfold I
          rw [← ha]
          simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul, mul_assoc,
            ← integral_const_mul]
          rw [integral_finsetSum]
          exact fun _ _ ↦ integrable_measureT (by fun_prop)
        _ = _ := by
          rw [Finset.sum_eq_single_of_mem n hn]
          intro m _ h
          unfold I
          rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne h, mul_zero]
    calc
      _ ≤ |I P| := by
        rw [hI, abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) (hnn.trans (le_abs_self _))
      _ ≤ Z := by
        unfold Z I
        apply abs_integral_le_integral_abs.trans
        refine integral_mono_ae (integrable_measureT (by fun_prop))
          (integrable_measureT (by fun_prop)) ?_
        filter_upwards [ae_small] with x hx
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_T_real_le_one _ hx)
  calc
    ‖L P‖ ≤ ∑ n ∈ s, Z * ‖L (T ℝ n)‖ := by
      rw [← ha, map_sum]
      refine norm_sum_le_of_le _ ?_
      intro n hn
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha' n hn) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hL.norm.sum_le_tsum s (fun _ _ ↦ norm_nonneg _))
        (integral_nonneg (fun _ ↦ abs_nonneg _))



variable {ι : Type*}

def Bdd {E : Type*} [Norm E] (f : ι → E) : Prop := ∃ M, ∀ i, ‖f i‖ ≤ M

lemma Bdd.comp {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : ι → E} (hf : Bdd f) {g : E → F} (hg : Continuous g) :
    Bdd (fun i ↦ g (f i)) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨L, fun i ↦ hL _ (by simpa using h i)⟩

lemma Bdd.const {E : Type*} [Norm E] (x : E) : Bdd (fun _ : ι ↦ x) := ⟨_, fun _ ↦ le_rfl⟩

lemma Bdd.mul {f g : ι → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun i ↦ f i * g i) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,t⟩ := hg
  exact ⟨M*N, fun i ↦ (norm_mul_le ..).trans (mul_le_mul (h i) (t i) (norm_nonneg _)
    ((norm_nonneg _).trans (h i)))⟩

lemma Bdd.summable {f g : ι → ℂ} (hf : Summable f) (hg : Bdd g) :
    Summable (fun i ↦ f i * g i) := by
  obtain ⟨M,h⟩ := hg
  exact (hf.norm.mul_right M).of_norm_bounded fun i ↦ (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

section
variable {w : ι → ℂ} {x : ι → ℝ} (hw : Summable w) (hx : Bdd x)

private def moment : ℝ[X] →ₗ[ℝ] ℂ where
  toFun p := ∑' i, w i * (p.eval (x i))
  map_add' p q := by
    simp only [eval_add, Complex.ofReal_add, mul_add]
    have h (p : ℝ[X]) := hx.comp (g := fun x ↦ Complex.ofReal (p.eval x)) (by fun_prop)
    exact (Bdd.summable hw (h p)).tsum_add (Bdd.summable hw (h q))
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul, ← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring

open scoped Classical in
private theorem peel (h : Summable (fun n : ℕ ↦ moment hw hx (T ℝ n))) (a : ℝ) :
    (∑' i, if x i = a then w i else 0) = 0 := by
  
  obtain ⟨M,hM⟩ := (show Bdd x from hx)

  let b := max 1 M
  let r := b + |a|
  have hb : 1 ≤ b := le_max_left ..
  have hr : 0 < r := by unfold r; positivity
  let p : ℝ[X] := 1 - ((X - C a) * C (r⁻¹))^2
  have hp (y : ℝ) (hy : |y| ≤ b) : 0 ≤ p.eval y ∧ p.eval y ≤ 1 := by
    have d : |(y-a)/r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact (abs_sub ..).trans (add_le_add_left hy _)
    simpa [p, ← div_eq_mul_inv] using And.intro (sub_nonneg.mpr
      (show ((y-a)/r)^2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) d))
      (sub_le_self 1 (sq_nonneg ((y-a)/r)))
  have hone : p.eval a = 1 := by simp [p]
  have hlow (y : ℝ) (hy : |y| ≤ b) (hya : y ≠ a) :
      Tendsto (fun n : ℕ ↦ p.eval y ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (hp y hy).1
    simp [p, sq_pos_iff, sub_ne_zero.mpr hya, hr.ne']
  have hx' (i) : |x i| ≤ b := (hM i).trans (le_max_right ..)

  have hsmall : Tendsto (fun n : ℕ ↦ ∫ x, |(p^n).eval x| ∂measureT) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := measureT)
      (F := fun n x ↦ |(p^n).eval x|) (f := fun _ ↦ 0)
      (fun _ ↦ 1) (fun n ↦ (show Continuous _ from by fun_prop).aestronglyMeasurable)
      (integrable_measureT continuousOn_const)
      (fun n ↦ by
        filter_upwards [ae_small] with x hx
        rw [Real.norm_eq_abs, abs_abs, eval_pow, abs_pow, abs_of_nonneg (hp x (hx.trans hb)).1]
        exact pow_le_one₀ (hp _ (hx.trans hb)).1 (hp _ (hx.trans hb)).2)
      (by
        have h' : ∀ᵐ y ∂measureT, y ≠ a := by
          unfold measureT
          rw [ae_iff]
          simp only [not_not, ne_eq, Set.ofPred_eq_eq_singleton, measure_singleton]
        filter_upwards [ae_small, h'] with y hy hya
        simpa using (hlow y (hy.trans hb) hya).abs)
  have hlim : Tendsto (fun n : ℕ ↦ moment hw hx (p^n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ controlled _ h _)
    simpa using hsmall.mul_const (∑' n : ℕ, ‖moment hw hx (T ℝ n)‖)

  refine tendsto_nhds_unique ?_ hlim
  exact tendsto_tsum_of_dominated_convergence
    (f := fun n i ↦ w i * (p^n).eval (x i)) hw.norm
    (fun i ↦ by
      by_cases e : x i = a
      · simp [e, hone]
      · simpa [e] using ((hlow _ (hx' i) e).ofReal.const_mul (w i)))
    (.of_forall fun n i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eval_pow, abs_pow,
        abs_of_nonneg (hp _ (hx' i)).1]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (hp _ (hx' i)).1 (hp _ (hx' i)).2))
end

private lemma geometric {f : ℕ → ℂ} {r : ℂ} (hr : ‖r‖ < 1)
    (h : ∀ᶠ n in atTop, f (n+2) = r * f n) : Summable f := by
  have H (i : ℕ) : Summable (fun n ↦ f (2*n+i)) := by
    apply summable_of_ratio_norm_eventually_le hr
    have h' : Tendsto (fun n ↦ 2*n+i) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by simp only [id]; omega)
      tendsto_id
    filter_upwards [h'.eventually h] with n hn
    rw [show 2*(n+1)+i=2*n+i+2 by omega, hn, norm_mul]
  exact Summable.even_add_odd (by simpa using H 0) (H 1)


inductive Shape
  | plain
  | diff (r : ℂ) (hr : ‖r‖ < 1)

def Shape.sample : Shape → ℕ → ℂ → ℂ
  | .plain, n, x => x^n
  | .diff r _, n, x => adams (n+2) x 1 - r * adams n x 1


def Shape.family : Shape → (ℕ → Prop) → Prop
  | .plain, p => ∀ n, p n
  | .diff _ _, p => ∀ᶠ n in atTop, p n

theorem continuous_adamsOne (n : ℕ) :
    Continuous (fun x : ℂ ↦ adams n x 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp; fun_prop
  | one => simp; fun_prop
  | more n h h' => simp only [adams_add_two]; fun_prop

theorem Shape.continuous_sample (s : Shape) (n : ℕ) : Continuous (s.sample n) := by
  cases s with
  | plain => unfold Shape.sample; fun_prop
  | diff r hr => exact (continuous_adamsOne (n + 2)).sub (continuous_const.mul (continuous_adamsOne n))

private theorem adams_eq (n : ℕ) (x : ℝ) :
    adams n (2*(x:ℂ)) 1 = 2 * Complex.ofReal ((T ℝ n).eval x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' =>
    rw [adams_add_two, h, h']
    push_cast
    rw [T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    ring

open scoped Classical in
theorem Shape.atom {s : Shape} {w x : ι → ℂ} (hw : Summable w)
    (hx : Bdd x) (hr : ∀ i, star (x i) = x i)
    (h : s.family fun n ↦ ∑' i, w i * s.sample n (x i) = 0) (a : ℂ) :
    (∑' i, if x i = a then w i else 0) = 0 := by
  by_cases ha : ∃ i, x i = a
  swap
  · simp [not_exists.mp ha]
  obtain ⟨j,rfl⟩ := ha
  let y i := (x i).re / 2
  have hy : Bdd y := hx.comp (g := fun z ↦ z.re/2) (by fun_prop)
  have hy' (i) : 2*(y i : ℂ) = x i := by
    simp [y, Complex.conj_eq_iff_re.mp (hr i)]
    ring
  have he (i) : x i = x j ↔ y i = y j := by rw [← hy', ← hy']; simp
  simp only [he]
  apply peel hw hy
  cases s with
  | plain =>
    have h' (P : ℝ[X]) : moment hw hy P = 0 := by
      induction P using Polynomial.induction_on' with
      | add P Q hp hq => rw [map_add, hp, hq, add_zero]
      | monomial n c =>
        change ∑' i, w i * Complex.ofReal ((monomial n c).eval (y i)) = 0
        have hn : ∑' i, w i * x i^n = 0 := h n
        rw [← mul_zero (Complex.ofReal c / 2^n), ← hn, ← tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [eval_monomial, ← hy', mul_pow]
        push_cast
        field_simp
    simp [h']
  | diff r hr =>
    apply geometric hr
    filter_upwards [show ∀ᶠ n in atTop, _ from h] with n hn
    let f k i := w i * Complex.ofReal ((T ℝ (k : ℕ)).eval (y i))
    have hf (k) : Summable (f k) := Bdd.summable hw
      (hy.comp (g := fun y ↦ Complex.ofReal ((T ℝ k).eval y)) (by fun_prop))
    change ∑' i, f (n+2) i = r * ∑' i, f n i
    apply sub_eq_zero.mp
    apply (mul_eq_zero_iff_left (by norm_num : (2 : ℂ) ≠ 0)).mp
    rw [← tsum_mul_left, ← (hf _).tsum_sub ((hf _).mul_left _), ← tsum_mul_left, ← hn]
    refine tsum_congr fun i ↦ ?_
    rw [Shape.sample, ← hy', adams_eq, adams_eq]
    dsimp [f]
    ring
end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Spectrum -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.LT.Match

open Filter Topology
open scoped Classical

def Shape.valid (s : Shape) (n : ℕ) : Prop := s = .plain ∨ 0 < n

theorem Shape.family_valid (s : Shape) {p : ℕ → Prop} (h : ∀ n, s.valid n → p n) :
    s.family p := by
  cases s with
  | plain => exact fun n ↦ h n (.inl rfl)
  | diff => exact (eventually_gt_atTop 0).mono fun n hn ↦ h n (.inr hn)

theorem Shape.family_mono {s : Shape} {p q : ℕ → Prop} (hp : s.family p) (h : ∀ n, p n → q n) :
    s.family q := by
  cases s with
  | plain => exact fun n ↦ h n (hp n)
  | diff => exact Eventually.mono hp h


structure Tape (A ι : Type*) where
  w : ι → ℂ
  summable : Summable w
  read : ι → A → ℂ
  bdd : ∀ c, Bdd (fun i ↦ read i c)
  real : ∀ i c, star (read i c) = read i c

variable {A ι ι' : Type*}

def scan (s : A → Shape) (x : A → ℂ) (l : List (A × ℕ)) : ℂ :=
  (l.map fun p ↦ (s p.1).sample p.2 (x p.1)).prod

@[simp] theorem scan_nil (s : A → Shape) (x : A → ℂ) : scan s x [] = 1 := rfl

@[simp] theorem scan_cons (s : A → Shape) (x : A → ℂ) (p : A × ℕ) (l : List (A × ℕ)) :
    scan s x (p :: l) = (s p.1).sample p.2 (x p.1) * scan s x l := rfl

namespace Tape
variable (t : Tape A ι) (s : A → Shape)

def sample (l : List (A × ℕ)) : ℂ := ∑' i, t.w i * scan s (t.read i) l

def atom (x : A → ℂ) : ℂ := ∑' i, if t.read i = x then t.w i else 0

private theorem summable_sample (l : List (A × ℕ)) :
    Summable (fun i ↦ t.w i * scan s (t.read i) l) := by
  apply Bdd.summable t.summable
  induction l with
  | nil => exact .const 1
  | cons p l ih => exact ((t.bdd p.1).comp ((s _).continuous_sample p.2)).mul ih

private def cut (c : A) (a : ℂ) : Tape A ι := { t with
  w := fun i ↦ if t.read i c = a then t.w i else 0
  summable := by refine (t.summable.indicator {i | t.read i c = a}).congr fun i => ?_; simp [Set.indicator_apply] }

private theorem cut_zero (c : A) (l : List (A × ℕ))
    (h : (s c).family fun n ↦ t.sample s ((c,n)::l) = 0)
    (a : ℂ) : (t.cut c a).sample s l = 0 := by
  simpa [sample, cut, ite_mul] using
    (s c).atom (t.summable_sample s l) (t.bdd c) (fun i ↦ t.real i c)
      (Shape.family_mono h (fun n hn ↦ by
        simpa only [sample, scan_cons, mul_assoc, mul_comm (scan ..)] using hn)) a

private theorem finite_zero (x : A → ℂ) (cs : List A)
    (h : ∀ l : List (A × ℕ), l.map Prod.fst = cs →
      (∀ p ∈ l, (s p.1).valid p.2) → t.sample s l = 0) :
    (∑' i, if ∀ c ∈ cs, t.read i c = x c then t.w i else 0) = 0 := by
  induction cs generalizing t with
  | nil => simpa [sample] using h [] rfl (by simp)
  | cons c cs ih =>
    have hi := ih (t.cut c (x c)) fun l hl hv ↦ cut_zero t s c l ((s c).family_valid
      (fun n hn ↦ h ((c,n)::l) (by simp [hl]) (by simpa using And.intro hn hv))) (x c)
    refine (tsum_congr fun i ↦ ?_).trans hi
    by_cases h1 : t.read i c = x c <;> by_cases h2 : ∀ a ∈ cs, t.read i a = x a <;> simp [cut, h1, h2]



private theorem zero (esc : A)
    (h : ∀ l : List (A × ℕ), (esc :: l.map Prod.fst).Nodup →
      (∀ p ∈ l, (s p.1).valid p.2) →
      (s esc).family fun n ↦ t.sample s ((esc,n)::l) = 0)
    (x : A → ℂ) : t.atom x = 0 := by
  let f (C : Finset A) i := if ∀ c ∈ C, t.read i c = x c then t.w i else 0
  have H (a : A) : ∀ᶠ C : Finset A in atTop, a ∈ C :=
    (eventually_ge_atTop {a}).mono fun _ h ↦ h (by simp)
  have ht : Tendsto (fun C ↦ ∑' i, f C i) atTop (𝓝 (t.atom x)) := by
    apply tendsto_tsum_of_dominated_convergence t.summable.norm
    · intro i
      split
      next e => simp [f, e]
      next e =>
        obtain ⟨c,hc⟩ := Function.ne_iff.mp e
        apply tendsto_const_nhds.congr'
        filter_upwards [H c] with C h
        exact (ite_eq_right (fun h' ↦ hc (h' c h))).symm
    · exact .of_forall fun _ _ ↦ by unfold f; split <;> simp
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [H esc] with C hC
  symm
  have hi := finite_zero (t.cut esc (x esc)) s x (C.erase esc).toList fun l hl hv ↦
    cut_zero t s esc l (h l (by simp [hl, Finset.nodup_toList]) hv) _
  refine (tsum_congr (fun i ↦ ?_)).trans hi
  have he : ((∀ c ∈ C, t.read i c = x c)) ↔ ((∀ c ∈ C.erase esc, t.read i c = x c) ∧
      t.read i esc = x esc) := by
    rw [and_comm]
    nth_rewrite 1 [← Finset.insert_erase hC]
    simp only [Finset.forall_mem_insert]
  simp only [f, cut, he, Finset.mem_toList, ← ite_and]


theorem compare (esc : A) (u : Tape A ι') (d : ℂ)
    (h : ∀ l : List (A × ℕ), (esc :: l.map Prod.fst).Nodup →
      (∀ p ∈ l, (s p.1).valid p.2) →
      (s esc).family fun n ↦ t.sample s ((esc,n)::l) = d * u.sample s ((esc,n)::l))
    (x : A → ℂ) : t.atom x = d * u.atom x := by
  let v : Tape A (ι ⊕ ι') := {
    read := Sum.elim t.read u.read
    w := Sum.elim t.w fun i ↦ -(d * u.w i)
    summable := Summable.sum _ t.summable (u.summable.mul_left d).neg
    real := by rintro (i|i); exact t.real i; exact u.real i
    bdd := fun c ↦ by
      obtain ⟨M,h⟩ := t.bdd c
      obtain ⟨N,h'⟩ := u.bdd c
      refine ⟨max M N, ?_⟩
      rintro (i|i)
      · exact (h i).trans (le_max_left ..)
      · exact (h' i).trans (le_max_right ..)
  }
  have hv (l : List (A × ℕ)) : v.sample s l = t.sample s l - d * u.sample s l := by
    unfold sample
    rw [Summable.tsum_sum]
    · simp [v, sub_eq_add_neg, mul_assoc, tsum_neg, tsum_mul_left]
    · exact t.summable_sample ..
    · simpa [Function.comp_def, v, mul_assoc] using ((u.summable_sample s l).mul_left d).neg

  have ha : v.atom x = t.atom x - d * u.atom x := by
    unfold atom
    rw [Summable.tsum_sum]
    · rw [← tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
      simp only [v, Sum.elim_inl, Sum.elim_inr]
      congr 1
      exact tsum_congr fun i ↦ by by_cases hi : u.read i = x <;> simp [hi]
    · refine (t.summable.indicator {i | t.read i = x}).congr fun i => ?_; by_cases hi : t.read i = x <;> simp [Function.comp_def, v, Set.indicator_apply, hi]
    · refine ((u.summable.mul_left d).neg.indicator {i | u.read i = x}).congr fun i => ?_; by_cases hi : u.read i = x <;> simp [Function.comp_def, v, Set.indicator_apply, hi]
  rw [← sub_eq_zero, ← ha]
  exact zero v s esc (fun l hl hv' ↦ Shape.family_mono (h l hl hv')
    (fun _ e ↦ by rw [hv, e, sub_self])) _



theorem atom_eq (x : A → ℂ) {z : ℂ} (h : ∀ i, t.read i = x → t.w i = z) :
    t.atom x = Nat.card {i // t.read i = x} * z := by
  refine (tsum_subtype {i | t.read i = x} t.w).symm.trans ?_
  simp_rw [show (fun i : {i | t.read i = x} ↦ t.w i) = fun _ ↦ z from
    funext fun i ↦ h _ i.2]
  rw [tsum_const, nsmul_eq_mul]
  rfl
end Tape
end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Score -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

inductive Chan (E : Type) [Field E] [NumberField E] (S : Set Nat.Primes)
  | sky (v : Spot E none) (h : Knob)
  | land (j : Key E S)

structure Score (E : Type) [Field E] [NumberField E] (S : Set Nat.Primes) where
  freq : Key E S → ℂ
  plain : Key E S → Prop
  esc : Key E S
  dark : ¬ plain esc

def diff (j : Key E S) : Shape :=
  .diff (j.v.size : ℂ)⁻¹ (by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast j.v.one_lt_size))

namespace Score

variable (m : Score E S)

def shape : Chan E S → Shape
  | .sky .. => .plain
  | .land j => if m.plain j then .plain else diff j

def target : Chan E S → ℂ
  | .sky .. => 1
  | .land j => m.freq j

abbrev out : Chan E S := .land m.esc

lemma shape_out : m.shape m.out = diff m.esc := ite_eq_right m.dark

lemma pos {j : Key E S} (hj : ¬ m.plain j) {n : ℕ}
    (h : (m.shape (.land j)).valid n) : 0 < n := by
  rw [shape, ite_eq_right hj] at h
  exact h.resolve_left (by intro e; cases e)

def Valid (l : List (Chan E S × ℕ)) : Prop :=
  (m.out :: l.map Prod.fst).Nodup ∧ ∀ p ∈ l, (m.shape p.1).valid p.2

end Score

structure Side (m : Score E S) (K : Type) [Field K] [NumberField K] where
  dest : Key E S → Key K S
  arch : Spot E none → Spot K none
  arch_onto : Function.Surjective arch
  only {j} : dest j = dest m.esc → j = m.esc
  k : Key E S → ℕ
  kpos (j) : 0 < k j
  short {j} : m.plain j → k j = 1
  size (j : Key E S) : j.v.size = (dest j).v.size ^ k j
  σ : K →+* K
  stable : (dest m.esc).v.under σ = (dest m.esc).v
  s : ℝ
  pos : 0 < s
  H : Set (Ade K)ˣ
  C : Amp (Ade K)ˣ
  cap : Cap s H C
  reach (j) : (dest j).v.P ^ k j ∈ H
  W : Parcel K
  pad : Pad S W
  good (j : Key K S) : Good K j.p

namespace Side

variable {m : Score E S} (P : Side m K)

abbrev e := P.dest m.esc
abbrev spin := Ade.mapG P.σ

lemma apart {j} (h : j ≠ m.esc) : Disjoint ({(P.dest j).loc} : Set _) {P.e.loc} :=
  Key.sep (mt P.only h)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Note -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]


structure Note (f : G → ℂ) (A : Amp G) (x : ℂ) : Prop where
  cont : Continuous f
  eqn : A.act f = x • f

namespace Note

variable {f : G → ℂ} {A B : Amp G} {x y : ℂ}

lemma unique (a : Note f A x) (b : Note f A y) (hf : f ≠ 0) : x = y :=
  smul_left_injective ℂ hf (a.eqn.symm.trans b.eqn)

lemma play (a : Note f A 1) : A.act f = f := a.eqn.trans (one_smul _ _)

lemma played (hf : Continuous f) (h : A.act f = f) : Note f A 1 :=
  ⟨hf,by rw [h, one_smul]⟩

lemma mute (a : Note f A 0) : A.act f = 0 := a.eqn.trans (zero_smul _ _)

lemma one (hf : Continuous f) : Note f 1 1 := played hf (one_act hf)

lemma mul (a : Note f A x) (b : Note f B y) : Note f (A*B) (x*y) :=
  ⟨a.cont,by rw [mul_act _ _ a.cont, b.eqn, act_smul _ _ a.cont, a.eqn, smul_smul, mul_comm y]⟩

lemma prepend (b : Note f B 0) (A) : Note f (A*B) 0 :=
  ⟨b.cont,by rw [mul_act _ _ b.cont, b.mute, act_zero, zero_smul]⟩

lemma pow (a : Note f A x) (n : ℕ) : Note f (A^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one a.cont
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a

lemma zero (hf : Continuous f) : Note f 0 0 := ⟨hf,by rw [zero_act, zero_smul]⟩

lemma add (a : Note f A x) (b : Note f B y) : Note f (A+B) (x+y) :=
  ⟨a.cont,by rw [add_act, a.eqn, b.eqn, add_smul]⟩

lemma sub (a : Note f A x) (b : Note f B y) : Note f (A-B) (x-y) :=
  ⟨a.cont,by rw [sub_act, a.eqn, b.eqn, sub_smul]⟩

lemma smul (a : Note f A x) (z : ℂ) : Note f (z • A) (z*x) :=
  ⟨a.cont,by rw [smul_act, a.eqn, smul_smul]⟩

lemma trace (a : Note f A x) (b : Note f B y) (n : ℕ) :
    Note f (adams n A B) (adams n x y) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [adams_zero, adams_zero, ← one_add_one_eq_two, ← one_add_one_eq_two]
    exact (one a.cont).add (one a.cont)
  | one => rw [adams_one, adams_one]; exact a
  | more n h k => rw [adams_add_two, adams_add_two]; exact (a.mul k).sub (b.mul h)

lemma project (a : Note f A x) (hx : x ≠ 0) (h : B*A=A) : Note f B 1 := by
  apply played a.cont
  apply smul_right_injective _ hx
  dsimp only
  rw [← act_smul _ _ a.cont, ← a.eqn, ← mul_act _ _ a.cont, h]

lemma split (a : Note f A x) (hf : f ≠ 0) (h : A*A=A) : Note f A 0 ∨ Note f A 1 := by
  have k := a.mul a
  rw [h] at k
  by_cases hz : x = 0
  · exact .inl (hz ▸ a)
  have e : x = 1 := mul_left_cancel₀ hz ((k.unique a hf).trans (mul_one _).symm)
  exact .inr (e ▸ a)

lemma list {ι : Type*} (hf : Continuous f) {l : List ι} {op : ι → Amp G} {val : ι → ℂ}
    (h : ∀ i ∈ l, Note f (op i) (val i)) :
    Note f (l.map op).prod (l.map val).prod := by
  induction l with
  | nil => exact one hf
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact a.mul (ih b)

lemma sum {ι : Type*} (hf : Continuous f) {s : Finset ι} {op : ι → Amp G} {val : ι → ℂ}
    (h : ∀ i ∈ s, Note f (op i) (val i)) :
    Note f (∑ i ∈ s, op i) (∑ i ∈ s, val i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero hf
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Note

variable {H : Type*} [Monoid H] {f : G → ℂ}

lemma hear_char (p : H →* G) (hf : f ≠ 0)
    (h : ∀ x, ∃ z, Note f (point (p x)) z) :
    ∃ χ : H →* ℂ, ∀ x, Note f (point (p x)) (χ x) := by
  choose c hc using h
  have one : c 1 = 1 := by
    have h1 := hc 1
    rw [map_one, point_one] at h1
    exact h1.unique (.one h1.cont) hf
  have mul (x y : H) : c (x*y) = c x * c y := by
    have h1 := hc (x*y)
    rw [map_mul, point_mul] at h1
    exact h1.unique ((hc x).mul (hc y)) hf
  exact ⟨⟨⟨c,one⟩,mul⟩,hc⟩

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Line -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

structure Line (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) where
  center : (Ade K)ˣ →* ℂ
  tone : Key K S → ℂ
  knob : Spot K none → Knob → ℂ

theorem Line.ext {K : Type} [Field K] [NumberField K] {S : Set Nat.Primes} {x y : Line K S}
    (hc : x.center = y.center) (ht : x.tone = y.tone) (hk : x.knob = y.knob) : x = y := by
  cases x; cases y; congr
theorem Line.ext_iff {K : Type} [Field K] [NumberField K] {S : Set Nat.Primes} {x y : Line K S} :
    x = y ↔ x.center = y.center ∧ x.tone = y.tone ∧ x.knob = y.knob :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun h => Line.ext h.1 h.2.1 h.2.2⟩


structure Plays (f : GL2 (Ade K) → ℂ) (l : Line K S) : Prop where
  center (z) : Note f (point (GL2.scalar z)) (l.center z)
  sphere (j : Key K S) : Note f j.v.eK 1
  tone (j : Key K S) : Note f j.v.T (l.tone j)
  knob (v : Spot K none) (h : Knob) : Note f (h.ade v) (l.knob v h)

namespace Plays
variable {f : GL2 (Ade K) → ℂ} {l : Line K S}

lemma cont (h : Plays f l) : Continuous f := (h.center 1).cont

lemma unique {l' : Line K S} (a : Plays f l) (b : Plays f l') (hn : f ≠ 0) : l = l' :=
  Line.ext (DFunLike.ext _ _ fun z => (a.center z).unique (b.center z) hn)
    (funext fun j => (a.tone j).unique (b.tone j) hn)
    (funext fun v => funext fun h => (a.knob v h).unique (b.knob v h) hn)

lemma zed (a : Plays f l) (j : Key K S) :
    Note f j.v.Z (l.center j.v.P) := a.center _

lemma center_eq (a : Plays f l) (z) (g) :
    f (g * GL2.scalar z) = l.center z * f g := by
  rw [← point_act _ a.cont, (a.center z).eqn]; rfl

end Plays

namespace Side

variable {m : Score E S} (P : Side m K) {l : Line K S} {f : GL2 (Ade K) → ℂ}

def Root (l : Line K S) : Prop := ∀ z ∈ P.H, l.center z = 1

lemma core (a : Plays f l) (h : P.Root l) : Core P.H f := by
  intro z hz g
  rw [(GL2.scalar_commute g z).eq, a.center_eq, h z hz, one_mul]

lemma rooted (a : Plays f l) (hn : f ≠ 0) (h : Core P.H f) : P.Root l := by
  intro z hz
  refine (a.center z).unique (.played a.cont ?_) hn
  funext g
  rw [point_act _ a.cont, ← (GL2.scalar_commute g z).eq, h z hz]

def read (l : Line K S) : Chan E S → ℂ
  | .sky v h => l.knob (P.arch v) h
  | .land j => adams (P.k j) (l.tone (P.dest j)) (l.center (P.dest j).v.P)

def raw : Chan E S → Parcel K
  | .sky v h => h.ade (P.arch v)
  | .land j => adams (P.k j) (P.dest j).v.T (P.dest j).v.Z

lemma raw_note (a : Plays f l) (c) : Note f (P.raw c) (P.read l c) := by
  cases c with
  | sky v h => exact a.knob _ _
  | land j => exact (a.tone _).trace (a.zed _) _

structure Mark (l : Line K S) : Prop where
  root : P.Root l
  read : P.read l = m.target

variable {P}

lemma Root.pow (h : P.Root l) (j) :
    l.center (P.dest j).v.P ^ P.k j = 1 := by
  rw [← map_pow]
  exact h _ (P.reach j)

lemma Root.plain (h : P.Root l) {j} (hj : m.plain j) :
    l.center (P.dest j).v.P = 1 := by
  simpa only [P.short hj, pow_one] using h.pow j

lemma Mark.knob (h : P.Mark l) (v) (b) : l.knob v b = 1 := by
  obtain ⟨w,rfl⟩ := P.arch_onto v
  exact congrFun h.read (.sky w b)

lemma Mark.tone (h : P.Mark l) {j} (hj : m.plain j) : l.tone (P.dest j) = m.freq j := by
  simpa only [Side.read, P.short hj, adams_one, Score.target] using congrFun h.read (.land j)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Shot -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

lemma knob_local (v : Spot K none) (h : Knob) :
    (h.ade v).Local {v.place} := .postG _ _

namespace Side
variable (P : Side m K)

def shot : Chan E S → ℕ → Parcel K
  | .sky v h, n => h.ade (P.arch v) ^ n
  | .land j, n =>
    if m.plain j then (P.dest j).v.T ^ n
    else (P.dest j).v.CS (P.k j) n

lemma shot_out (n) :
    P.shot m.out n = P.e.v.CS (P.k m.esc) n := ite_eq_right m.dark

lemma shot_local {c} (hc : c ≠ m.out) (n) :
    (P.shot c n).Local P.e.away := by
  cases c with
  | sky v h => exact ((knob_local _ _).pow _).mono (P.e.sub_away (P.e.arch _))
  | land j =>
    have d := P.e.sub_away (P.apart (show j ≠ m.esc by rintro rfl; exact hc rfl))
    rw [shot]
    split
    · exact ((P.dest j).v.T_local.pow _).mono d
    · exact ((P.dest j).v.CS_local ..).mono d

lemma amp_ratio (j) : ((P.dest j).v.size : ℂ)⁻¹ ^ (P.k j) = (j.v.size : ℂ)⁻¹ := by
  rw [P.size, Nat.cast_pow, inv_pow]

variable {l : Line K S} {f : GL2 (Ade K) → ℂ}

lemma diff_note (a : Plays f l) (r : P.Root l) (j) (n) :
    Note f ((P.dest j).v.CS (P.k j) n) ((diff j).sample n (P.read l (.land j))) := by
  have seq := (a.tone (P.dest j)).trace (a.zed (P.dest j))
  have h := ((seq (P.k j*(n+2))).sub ((((a.zed (P.dest j)).pow (P.k j)).mul
    (seq (P.k j*n))).smul ((j.v.size : ℂ)⁻¹))).mul (a.sphere (P.dest j))
  rw [Spot.CS, P.amp_ratio]
  rw [mul_one, adams_mul, adams_mul, r.pow, one_mul] at h
  exact h

lemma shot_note (a : Plays f l) (r : P.Root l) (c) (n) :
    Note f (P.shot c n) ((m.shape c).sample n (P.read l c)) := by
  cases c with
  | sky v h => exact (a.knob (P.arch v) h).pow n
  | land j =>
    rw [shot, Score.shape]
    split
    · rename_i hj
      rw [read, P.short hj, adams_one]
      exact (a.tone _).pow n
    · exact P.diff_note a r j n

def shots (L : List (Chan E S × ℕ)) : Parcel K :=
  (L.map fun c => P.shot c.1 c.2).prod

lemma shots_local {L} (h : m.Valid L) : (P.shots L).Local P.e.away := by
  apply Local.list_prod
  intro x hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  exact P.shot_local (fun e => (List.nodup_cons.mp h.1).1 (List.mem_map.mpr ⟨c,hc,e⟩)) _


def sphereTest (L : List (Chan E S × ℕ)) (n : ℕ) : Parcel K :=
  P.shots L * P.shot m.out n

lemma sphereTest_live (a : Plays f l) (r : P.Root l) (L) (n) :
    Note f (P.sphereTest L n) (scan m.shape (P.read l) ((m.out,n)::L)) := by
  rw [scan_cons, mul_comm]
  exact (Note.list a.cont fun _ _ => P.shot_note a r _ _).mul (P.shot_note a r _ _)

lemma sphereTest_dead (h : Note f P.e.v.eK 0) (L) (n) : Note f (P.sphereTest L n) 0 := by
  have t := h.prepend (P.sphereTest L n)
  rw [sphereTest, shot_out, mul_assoc, Spot.CS_mul_eK] at t
  rwa [sphereTest, shot_out]


def spike (n : ℕ) : Parcel K := P.e.v.CI (P.k m.esc) n

lemma spike_local (n) : (P.spike n).Local {P.e.loc} := P.e.v.CI_local ..


def burst (L : List (Chan E S × ℕ)) (n : ℕ) : Parcel K :=
  P.shots L * P.spike n

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Panel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

inductive Kind
  | ball
  | t
  | adj

namespace Kind

def op (k : Kind) (j : Key K S) : Parcel K :=
  match k with
  | .ball => j.v.eK
  | .t => j.v.T
  | .adj => star j.v.T

variable (k k' : Kind) (j j' : Key K S)

lemma cell : (k.op j).Local {j.loc} := by
  cases k
  · exact j.v.eK_local
  · exact j.v.T_local
  · exact j.v.T_local.star

lemma left : j.v.eK * k.op j = k.op j := by
  cases k
  · exact j.v.eK_mul_self
  · exact j.v.eK_mul_T
  · simpa only [star_mul, Spot.star_eK, op] using congrArg star j.v.T_mul_eK

lemma right : k.op j * j.v.eK = k.op j := by
  cases k
  · exact j.v.eK_mul_self
  · exact j.v.T_mul_eK
  · simpa only [star_mul, Spot.star_eK, op] using congrArg star j.v.eK_mul_T

lemma ball_commute : Commute j.v.eK (k.op j) :=
  (k.left j).trans (k.right j).symm

lemma commute : Commute (k.op j) (k'.op j') := by
  by_cases h : j ≠ j'
  · exact (k.cell j).commute (k'.cell j') (Key.sep h)
  push Not at h
  subst j'
  cases k with
  | ball => exact k'.ball_commute j
  | t =>
    cases k'
    · exact (t.ball_commute j).symm
    · exact .refl _
    · exact j.v.T_commute_star
  | adj =>
    cases k'
    · exact (adj.ball_commute j).symm
    · exact j.v.T_commute_star.symm
    · exact .refl _

lemma iw_commute : Commute j.v.eI (k.op j) := by
  calc
    _ = k.op j := by
      conv_lhs => rhs; rw [← k.left j]
      rw [← mul_assoc, Spot.eI_mul_eK, k.left]
    _ = _ := by
      conv_rhs => lhs; rw [← k.right j]
      rw [mul_assoc, Spot.eK_mul_eI, k.right]

end Kind

inductive Gen (S : Set Nat.Primes) : Parcel K → Prop
  | center (z) : Gen S (point (GL2.scalar z))
  | fin (k : Kind) (j : Key K S) : Gen S (k.op j)
  | sky (v : Spot K none) (h : Knob) : Gen S (h.ade v)

def panel (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) : Set (Parcel K) :=
  {A | Gen S A}

variable {A B : Parcel K}

def Quiet (S : Set Nat.Primes) (A : Parcel K) : Prop :=
  ∀ ⦃X⦄, Gen S X → Commute A X

namespace Quiet

lemma make
    (fin : ∀ k (j : Key K S), Commute A (Kind.op k j))
    (sky : ∀ (v : Spot K none) (h : Knob), Commute A (h.ade v)) :
    Quiet S A := by
  intro X h
  cases h with
  | center _ => exact (scalar_commute ..).symm
  | fin k j => exact fin k j
  | sky v h => exact sky v h

lemma mul (a : Quiet S A) (b : Quiet S B) : Quiet S (A*B) :=
  fun _ h => (a h).mul_left (b h)

lemma bell (C : Amp (Ade K)ˣ) : Quiet S (Match.bell C) :=
  fun _ _ => bell_commute ..

lemma pad (a : Pad S A) : Quiet S A :=
  make (fun k j => a.rooted.commute (k.cell _) j.bad)
    (fun v _ => (a.rooted.mono fin_bad).commute (knob_local _ _) (fin_arch v))

lemma iw (j : Key K S) : Quiet S j.v.eI := by
  apply make
  · intro k j'
    by_cases e : j = j'
    · subst j'; exact k.iw_commute j
    · exact j.v.eI_local.commute (k.cell j') (Key.sep e)
  · exact fun _ _ => j.v.eI_local.commute (knob_local _ _) (j.arch _).symm

end Quiet

lemma Gen.quiet (a : Gen S A) : Quiet S A := by
  cases a with
  | center => exact fun _ _ => scalar_commute ..
  | fin k j =>
    exact .make (fun _ _ => k.commute ..)
      (fun _ _ => (k.cell j).commute (knob_local _ _) (j.arch _).symm)
  | sky v h =>
    refine .make (fun k j => (knob_local v h).commute (k.cell j) (j.arch v)) ?_
    intro v' h'
    by_cases e : v = v'
    · subst v'; exact h.commute_ade v h'
    · exact (knob_local v h).commute (knob_local v' h')
        (Set.disjoint_singleton.mpr fun he => by cases he; contradiction)

lemma Gen.star (a : Gen S A) : Gen S (star A) := by
  cases a with
  | center z =>
    rw [star_point, ← map_inv]
    exact .center _
  | fin k j =>
    cases k
    · rw [Kind.op, Spot.star_eK]; exact .fin .ball _
    · exact .fin .adj _
    · rw [Kind.op, star_star]; exact .fin .t _
  | sky v h =>
    rw [Knob.star_ade]
    exact .sky _ _

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Head -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Side
variable (P : Side m K)

structure Gate (A : Parcel K) (r : ℂ) : Prop where
  away : A.Local P.e.away
  self : star A = A
  comm {X} : Quiet S X → Commute A X
  note {f l} : Plays f l → P.Mark l → Note f A r

namespace Gate
variable {P} {A B : Parcel K} {r s : ℂ}

lemma quiet (a : P.Gate A r) : Quiet S A :=
  fun _ h => a.comm h.quiet

lemma one : P.Gate 1 1 where
  away := .one _
  self := star_one _
  comm _ := .one_left _
  note h _ := .one h.cont

lemma mul (a : P.Gate A r) (b : P.Gate B s) : P.Gate (A*B) (r*s) where
  away := a.away.mul b.away
  self := by rw [star_mul, a.self, b.self, (a.comm b.quiet).eq]
  comm h := (a.comm h).mul_left (b.comm h)
  note h e := (a.note h e).mul (b.note h e)

lemma pow (a : P.Gate A r) (n : ℕ) : P.Gate (A^n) (r^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a

lemma smul (a : P.Gate A r) (c : ℝ) : P.Gate ((c:ℂ) • A) ((c:ℂ) * r) where
  away := a.away.smul _
  self := by simp [a.self]
  comm h := (a.comm h).smul_left _
  note h e := (a.note h e).smul _

lemma sum {ι : Type*} [Fintype ι] {u : ι → Parcel K} {v : ι → ℂ}
    (h : ∀ i, P.Gate (u i) (v i)) :
    P.Gate (∑ i, u i) (∑ i, v i) where
  away := .sum fun i _ => (h i).away
  self := by rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (h i).self
  comm k := .sum_left _ _ _ fun i _ => (h i).comm k
  note k e := .sum k.cont fun i _ => (h i).note k e

lemma list {ι : Type*} {u : ι → Parcel K} (h : ∀ i, P.Gate (u i) 1) (l : List ι) :
    P.Gate (l.map u).prod 1 := by
  induction l with
  | nil => exact one
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons, ← one_mul (1 : ℂ)]
    exact (h i).mul ih

end Gate

lemma gate_knob (v : Spot K none) (h : Knob) : P.Gate (h.ade v) 1 where
  away := (knob_local v h).mono (P.e.sub_away (P.e.arch v))
  self := h.star_ade v
  comm k := (k (.sky v h)).symm
  note k e := (e.knob v h) ▸ (k.knob v h)

lemma plain_away {j} (hj : m.plain j) : P.dest j ≠ P.e :=
  fun e => m.dark ((P.only e) ▸ hj)

open Arch.Chimes

lemma gate_beat {j} (hj : m.plain j) :
    P.Gate (beat (P.dest j).v) (m.freq j) where
  away :=
    let h := (P.dest j).v.T_local.mono (P.e.sub_away (Key.sep (P.plain_away hj)))
    (h.add h.star).smul _
  self := by simp [beat, add_comm]
  comm k :=
    ((k (.fin .t (P.dest j))).add_right (k (.fin .adj (P.dest j)))).symm.smul_left _
  note {f l} a h := by
    let v := (P.dest j).v
    have n : Note f v.T (m.freq j) := h.tone hj ▸ a.tone _
    have s : Note f (star v.T) (m.freq j) := by
      rw [v.star_T, Spot.Z, star_point, ← map_inv]
      have c := a.center v.P⁻¹
      have e : l.center v.P⁻¹ = 1 := by
        have k := h.root.plain hj
        calc
          _ = l.center (v.P * v.P⁻¹) := by rw [map_mul, k, one_mul]
          _ = 1 := by simp
      rw [e] at c
      simpa only [one_mul] using c.mul n
    have b := (n.add s).smul (2:ℂ)⁻¹
    rwa [← two_mul, inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)] at b

def chime (b : Arch.Chimes (Spot E none)) (j : Key E S) : Parcel K :=
  b.total P.arch (P.dest j).v

lemma gate_chime {j} (hj : m.plain j) (freq : m.freq j = -2) (b) :
    P.Gate (P.chime b j) b.response := by
  have g := P.gate_beat hj
  rw [freq] at g
  refine Gate.sum fun i => Gate.smul ?_ (b.coeff i)
  conv_rhs => rw [← mul_one ((-2 : ℂ)^b.exponent i)]
  exact (g.pow _).mul (Gate.list (fun _ => P.gate_knob ..) _)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Hush -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}


def Hush (s : Set (Place K)) (A : Parcel K) : Prop :=
  ∀ᶠ g in 𝓝 1, point (((Ade.placeG K)).clip s g) * A = A

namespace Hush
variable {A B : Parcel K} {s t : Set (Place K)}

lemma union (h : Hush s A) (k : Hush t A) (d : Disjoint s t) :
    Hush (s ∪ t) A := by
  filter_upwards [h,k] with x hx hy
  rw [((Ade.placeG K)).clip_union d, point_mul, mul_assoc, hy, hx]

lemma of_project (h : Hush s B) (p : B*A=A) : Hush s A :=
  h.mono fun _ hx => by rw [← p, ← mul_assoc, hx]

lemma level (h : Hush (finPlaces K) A) : Ade.leftLevel K A := by
  filter_upwards [h] with g hg
  intro e
  rwa [((Ade.placeG K)).clip_of_mem] at hg
  rintro ⟨_|p,v⟩ hv
  · change v.readG (Ade.getG none g) = 1
    rw [e,map_one]
  · exact (hv (fun e => by cases e)).elim

lemma bad (p : Pad S A) : Hush (badPlaces K S) A := by
  have t := (((Ade.placeG K)).continuous_clip (badPlaces K S)).tendsto 1
  rw [map_one] at t
  exact (t.eventually p.level).mono fun _ h => h (((Ade.placeG K)).clip_mem _ _)

lemma iw (j : Key K S) : Hush {j.loc} j.v.eI := by
  have t := j.loc.continuous_readG.tendsto 1
  rw [map_one] at t
  filter_upwards [t (j.v.iw_open.mem_nhds j.v.iw.one_mem)] with g hg
  rw [((Ade.placeG K)).clip_singleton]
  exact j.v.point_mul_eI hg

lemma patch (h : s ⊆ finPlaces K) : Hush s (((Ade.placeG K)).pad s) := by
  have o := ((Ade.placeG K)).open_window (s:=sᶜ) (by
    rintro ⟨_|p,v⟩ hv
    · exact (h (not_not.mp hv) rfl).elim
    · exact v.ballG_open)
  filter_upwards [o.mem_nhds (((Ade.placeG K)).window _).one_mem] with g hg
  have m := ((Ade.placeG K)).clip_tail hg
  rw [Bank.tail, compl_compl] at m
  exact (((Ade.placeG K)).avg_pad _).left _ m

end Hush

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Tail -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}


namespace Side
variable (P : Side m K)

def outer : Set (Place K) :=
  Key.loc '' {j | j ≠ P.e}

lemma loc_outer {j} (h : j ≠ P.e) : j.loc ∈ P.outer := ⟨j,h,rfl⟩

lemma outer_away : P.outer ⊆ P.e.away := by
  rintro _ ⟨j,h,rfl⟩ e
  exact h (Key.loc_inj e)

lemma outer_fin : P.outer ⊆ finPlaces K := by
  rintro _ ⟨j,_,rfl⟩
  exact fin_key j rfl

lemma bad_outer : Disjoint (badPlaces K S) P.outer := by
  apply Set.disjoint_right.mpr
  rintro _ ⟨j,_,rfl⟩
  exact Set.disjoint_right.mp j.bad rfl

lemma away_parts : badPlaces K S ∪ P.outer ⊆ P.e.away :=
  Set.union_subset (P.e.sub_away P.e.bad) P.outer_away

lemma fin_parts : {P.e.loc} ∪ (badPlaces K S ∪ P.outer) = finPlaces K := by
  refine Set.Subset.antisymm (Set.union_subset (fin_key _)
    (Set.union_subset fin_bad P.outer_fin)) ?_
  intro v hv
  rcases fin_cases S hv with b|⟨j,rfl⟩
  · exact Or.inr (Or.inl b)
  by_cases h : j = P.e
  · subst j; exact Or.inl rfl
  · exact Or.inr (Or.inr (P.loc_outer h))

def tail : Parcel K := ((Ade.placeG K)).pad P.outer

lemma singleton (j : Key K S) : ((Ade.placeG K)).pad {j.loc} = j.v.eK :=
  ((Ade.placeG K)).pad_singleton _

lemma tail_self : star P.tail = P.tail := ((Ade.placeG K)).pad_star _

lemma tail_idem : P.tail * P.tail = P.tail := (((Ade.placeG K)).avg_pad _).idem

lemma tail_local : P.tail.Local P.outer := ((Ade.placeG K)).pad_within _

lemma tail_quiet : Quiet S P.tail := by
  intro A h
  apply ((Ade.placeG K)).pad_commute_of_singleton
  rintro _ ⟨j,_,rfl⟩
  rw [singleton]
  exact (h.quiet (.fin .ball j)).symm

lemma tail_ball {j} (h : j ≠ P.e) : j.v.eK * P.tail = P.tail := by
  rw [← singleton,tail, ← ((Ade.placeG K)).pad_union, Set.union_eq_self_of_subset_left
    (Set.singleton_subset_iff.mpr (P.loc_outer h))]

lemma tail_note {f} {l : Line K S} (a : Plays f l) : Note f P.tail 1 := by
  refine Note.played a.cont (((Ade.placeG K)).pad_induct (P:=fun A => A.act f = f)
    (one_act a.cont) ?_ ?_ ?_)
  · rintro _ ⟨j,_,rfl⟩
    rw [singleton]
    exact (a.sphere j).play
  · intro x y hx hy
    rw [mul_act _ _ a.cont, hy, hx]
  · intro u A t e
    funext g
    exact tendsto_nhds_unique_of_eventuallyEq
      (t _ (a.cont.comp (continuous_const.mul continuous_id)))
      tendsto_const_nhds (.of_forall fun i => congrFun (e i) g)


abbrev Routes (m : Score E S) := {j : Key E S // j ≠ m.esc}

def pick (j : Routes m) : Place K := (P.dest j.1).loc

def clip (s : Finset (Routes m)) : Parcel K :=
  ((Ade.placeG K)).pad (P.pick '' (s : Set _))

lemma clip_empty : P.clip ∅ = 1 := by simp [clip]

lemma clip_insert (s : Finset (Routes m)) (j : Routes m) :
    P.clip (insert j s) = (P.dest j.1).v.eK * P.clip s := by
  rw [clip, clip, Finset.coe_insert, Set.image_insert_eq,
      ← Set.singleton_union, ((Ade.placeG K)).pad_union]
  unfold pick
  rw [singleton]

lemma clip_limit (onto : Function.Surjective P.dest) :
    Converges atTop P.clip P.tail := by
  apply ((Ade.placeG K)).converges_pad
  intro v
  by_cases h : v ∈ P.outer
  · obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨k,rfl⟩ := onto j
    let i : Routes m := ⟨k,fun e => hj (congrArg _ e)⟩
    exact (eventually_finset_mem_atTop i).mono fun _ hi =>
      iff_of_true ⟨i,hi,rfl⟩ (P.loc_outer hj)
  · refine .of_forall fun _ => iff_of_false ?_ h
    rintro ⟨j,_,rfl⟩
    exact h (P.loc_outer (mt P.only j.2))

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Rack -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

section
variable {R : Type*} [Monoid R] {x y z : R}

lemma absorb (h : x*y=y) (k : y*z=z) : x*z=z := by rw [← k, ← mul_assoc, h]

lemma absorb_mul (h : x*y=y) (z) : x*(y*z)=y*z := by rw [← mul_assoc,h]

lemma self_mul [StarMul R] (a : star x = x) (b : star y = y) (c : Commute x y) :
    star (x*y) = x*y := by rw [star_mul, a, b, c.eq]

end

namespace Side
variable (P : Side m K)

def R : Parcel K := P.W * P.tail

def Q : Parcel K := P.e.v.eI * P.R

lemma R_local : P.R.Local P.e.away :=
  (P.pad.rooted.mono (P.e.sub_away P.e.bad)).mul (P.tail_local.mono P.outer_away)

lemma Q_quiet : Quiet S P.Q :=
  (Quiet.iw _).mul ((Quiet.pad P.pad).mul P.tail_quiet)

lemma W_tail : Commute P.W P.tail :=
  P.pad.rooted.commute P.tail_local P.bad_outer

lemma I_R : Commute P.e.v.eI P.R :=
  P.e.v.eI_local.commute P.R_local P.e.disjoint_away

lemma Q_self : star P.Q = P.Q :=
  self_mul P.e.v.star_eI (self_mul P.pad.selfadj P.tail_self P.W_tail) P.I_R

lemma Q_W : P.W * P.Q = P.Q := by
  rw [Q,P.I_R.eq]
  exact absorb_mul (absorb_mul P.pad.idem _) _

lemma Q_tail : P.tail * P.Q = P.Q := by
  rw [Q,P.I_R.eq,R,P.W_tail.eq]
  exact absorb_mul (absorb_mul P.tail_idem _) _

lemma Q_I : P.e.v.eI * P.Q = P.Q := absorb_mul P.e.v.eI_mul_self _

lemma Q_ball {j} (hj : j ≠ P.e) : j.v.eK * P.Q = P.Q :=
  absorb (P.tail_ball hj) P.Q_tail

lemma Q_iw (j : Key K S) : j.v.eI * P.Q = P.Q := by
  by_cases e : j = P.e
  · subst j; exact P.Q_I
  exact absorb j.v.eI_mul_eK (P.Q_ball e)

lemma Q_level : Ade.leftLevel K P.Q := by
  apply Hush.level
  rw [← P.fin_parts]
  exact ((Hush.iw _).of_project P.Q_I).union
    (((Hush.bad P.pad).of_project P.Q_W).union
      ((Hush.patch P.outer_fin).of_project P.Q_tail) P.bad_outer)
    (P.e.disjoint_away.mono_right P.away_parts)

lemma Q_note {f} {l : Line K S} (a : Plays f l) (hw : P.W.act f = f) :
    Note f P.Q 1 := by
  have w := Note.played a.cont hw
  have i := (a.sphere P.e).project one_ne_zero P.e.v.eI_mul_eK
  simpa only [Q,R,one_mul] using i.mul (w.mul (P.tail_note a))

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

