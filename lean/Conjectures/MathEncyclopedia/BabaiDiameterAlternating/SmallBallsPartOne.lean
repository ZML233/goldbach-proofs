import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.InitialSteps
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.PrefixMixing
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Set.Finite.List

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/SmallBalls.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Twenty
open Finset Five Equiv
variable {A G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def endpoint (f : A → G) : ∀ j : ℕ, (Fin j → A) → G
  | 0, _ => 1
  | j+1, q => endpoint f j (fun i => q i.castSucc) * f (q (Fin.last j))

end Twenty

end

section

namespace Diameter
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

def members (H : Subgroup G) : Finset G := by
  classical
  exact univ.filter (· ∈ H)

omit [DecidableEq G] in
lemma mem_members {H : Subgroup G} {g : G} : g ∈ members H ↔ g ∈ H := by
  classical
  simp [members]

lemma doubles {H K : Subgroup G} {g : G} (h : H ≤ K)
    (hin : g ∈ K) (hout : g ∉ H) : 2*(members H).card ≤ (members K).card := by
  let P := (members H).image (fun x => g*x)
  have hd : Disjoint (members H) P := by
    refine disjoint_left.mpr fun y hy hp => hout ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (mul_inv_cancel_right g x) ▸ H.mul_mem (mem_members.mp hy)
      (H.inv_mem (mem_members.mp hx))
  have hp : P.card = (members H).card := card_image_of_injective _ (mul_right_injective g)
  rw [two_mul,← show (members H).card + P.card = (members H).card + (members H).card by rw [hp],
    ← card_union_of_disjoint hd]
  apply card_le_card
  intro y hy
  apply mem_members.mpr
  rcases mem_union.mp hy with hy|hy
  · exact h (mem_members.mp hy)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact K.mul_mem hin (h (mem_members.mp hx))

theorem prune (S : Finset G) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = Subgroup.closure (S : Set G) ∧
      2^T.card ≤ (members (Subgroup.closure (S : Set G))).card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,subset_rfl,rfl,?_⟩
    rw [card_empty,pow_zero]
    exact card_pos.mpr ⟨1,mem_members.mpr (Subgroup.one_mem _)⟩
  | @insert g S hg ih =>
    obtain ⟨T,ht,he,hc⟩ := ih
    have hle : Subgroup.closure (S : Set G) ≤ Subgroup.closure (↑(insert g S) : Set G) :=
      Subgroup.closure_mono (by exact_mod_cast (subset_insert g S))
    have hmem : g ∈ Subgroup.closure (↑(insert g S) : Set G) :=
      Subgroup.subset_closure (mem_insert_self _ _ : g ∈ insert g S)
    by_cases h : g ∈ Subgroup.closure (S : Set G)
    · have heq : Subgroup.closure (↑(insert g S) : Set G) = Subgroup.closure (S : Set G) := by
        refine le_antisymm ((Subgroup.closure_le _).mpr ?_) hle
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact h
        · exact Subgroup.subset_closure hx
      refine ⟨T,ht.trans (subset_insert _ _),he.trans heq.symm,?_⟩
      rwa [heq]
    · refine ⟨insert g T,insert_subset_insert g ht,?_,?_⟩
      · rw [coe_insert,coe_insert,Set.insert_eq,Set.insert_eq,
          Subgroup.closure_union,Subgroup.closure_union,he]
      · rw [card_insert_of_notMem (fun hgt => hg (ht hgt)),pow_succ']
        exact (Nat.mul_le_mul_left 2 hc).trans (doubles hle hmem h)

theorem small_generators (S : Finset G) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = Subgroup.closure (S : Set G) ∧
      2^T.card ≤ Fintype.card G := by
  obtain ⟨T,ht,he,hc⟩ := prune S
  exact ⟨T,ht,he,hc.trans (card_le_univ _)⟩

omit [Fintype G] in
theorem symmetric (S : Finset G) : ∀ g ∈ S ∪ S⁻¹, g⁻¹ ∈ S ∪ S⁻¹ := by
  intro g hg
  rcases mem_union.mp hg with hg|hg
  · exact mem_union_right _ (inv_mem_inv hg)
  · exact mem_union_left _ (mem_inv'.mp hg)

omit [Fintype G] in
theorem closure_symmetric (S : Finset G) :
    Subgroup.closure (↑(S ∪ S⁻¹) : Set G) = Subgroup.closure (S : Set G) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
  · intro g hg
    rcases mem_union.mp hg with hg|hg
    · exact Subgroup.subset_closure hg
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (mem_inv'.mp hg))
  · exact fun _ h => mem_union_left _ h

end
end Diameter

end

section

namespace Diameter
open Finset Equiv WordBall LowDegree Sixteen
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset (Perm V)} {W : ℕ} {g : Perm V}

theorem ball_subset (h : T ⊆ S) : ball T W ⊆ ball S W := by
  intro a ha
  obtain ⟨l,hl,hk,he⟩ := mem_ball.mp ha
  exact mem_ball.mpr ⟨l,fun x hx => h (hl x hx),hk,he⟩

theorem factorial_bound (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hg : g ∈ alternatingGroup V) :
    g ∈ ball (S ∪ S⁻¹) (Fintype.card V).factorial := by
  let e := (Fintype.equivFin V).symm
  have hm : g ∈ Subgroup.closure (↑(S ∪ S⁻¹) : Set (Perm V)) := by
    rwa [closure_symmetric,hS]
  obtain ⟨a,ha,he⟩ := short_path (symmetric S) e.toEmbedding g hm
  have heq : a = g := by
    ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun he i
  rwa [heq,WordBall.label_card,Nat.descFactorial_self] at ha

theorem nine_of_closure (hn : 11 ≤ Fintype.card V)
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) : Nine S := by
  intro p q
  rw [hS]
  obtain ⟨a,ha⟩ := ExtendTuples.extend p q
  rcases Int.units_eq_one_or (Perm.sign a) with he|he
  · exact ⟨a,Perm.mem_alternatingGroup.mpr he,ha⟩
  let U : Finset V := (univ.image q)ᶜ
  have hcard : 1 < U.card := by
    unfold U
    rw [card_compl,card_image_of_injective _ q.injective,
      card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hcard
  have hne' (z : V) (hz : z ∈ U) (i : Fin 9) : q i ≠ z := fun h =>
    (mem_compl.mp hz) (mem_image.mpr ⟨i,mem_univ _,h⟩)
  refine ⟨swap x y * a,Perm.mem_alternatingGroup.mpr ?_,fun i => ?_⟩
  · rw [map_mul,Perm.sign_swap hne,he,neg_mul_neg,one_mul]
  · rw [Perm.mul_apply,ha,swap_apply_of_ne_of_ne (hne' x hx i) (hne' y hy i)]

lemma generator_count (hn : 2 ≤ Fintype.card V)
    (hT : 2^T.card ≤ Fintype.card (Perm V)) :
    (T ∪ T⁻¹).card ≤ (Fintype.card V)^3 := by
  let n := Fintype.card V
  have hb : 2^T.card ≤ 2^(n*n) := by
    rw [Fintype.card_perm] at hT
    exact hT.trans (n.factorial_le_pow.trans
      ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le n).trans_eq (pow_mul _ _ _).symm))
  have hc : T.card ≤ n*n := by
    by_contra! hf
    exact hb.not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hf)
  calc
    _ ≤ T.card + (T⁻¹).card := card_union_le _ _
    _ = 2*T.card := by rw [card_inv,two_mul]
    _ ≤ n*(n*n) := Nat.mul_le_mul hn hc
    _ = _ := by unfold n; ring

theorem generate (hn : 11 ≤ Fintype.card V)
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) :
    ∃ T ⊆ S ∪ S⁻¹, (∀ a ∈ T, a⁻¹ ∈ T) ∧ T.card ≤ (Fintype.card V)^3 ∧
      Subgroup.closure (T : Set (Perm V)) = alternatingGroup V ∧ Nine T := by
  obtain ⟨U,hu,he,hc⟩ := small_generators S
  have hg := (closure_symmetric U).trans (he.trans hS)
  exact ⟨U ∪ U⁻¹,union_subset_union hu (inv_subset_inv hu),symmetric _,
    generator_count (by omega) hc,hg,nine_of_closure hn hg⟩

end Diameter

end

section

namespace Walk
open Equiv WordBall Finset
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {r : ℕ}

theorem word_bound (d : Perm V → ℝ) {B : ℝ} (hB : 0 ≤ B) (h1 : d 1 = 0)
    (hm : ∀ x y, d (x*y) ≤ d x + d y) (hd : ∀ x ∈ S, d x ≤ B)
    {g : Perm V} (hg : g ∈ ball S r) : d g ≤ r * B := by
  obtain ⟨l,hl,hk,rfl⟩ := mem_ball.mp hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hB)
  clear hk hg
  induction l with
  | nil => simp [h1]
  | cons x l ih =>
    have hx := hd x (hl x List.mem_cons_self)
    have hi := ih fun a ha => hl a (List.mem_cons_of_mem x ha)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ]
    exact (hm x l.prod).trans ((add_le_add hx hi).trans_eq (by ring))

theorem in_group (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {x : Perm V} (hx : x ∈ ball S r) : x ∈ alternatingGroup V := by
  obtain ⟨l,hl,_,rfl⟩ := mem_ball.mp hx
  rw [← hg]
  exact Subgroup.list_prod_mem _ (fun g h => Subgroup.subset_closure (hl g h))

theorem short (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {x : Perm V} (hx : x ∈ alternatingGroup V) : x ∈ ball S (Fintype.card V).factorial := by
  refine Diameter.ball_subset ?_ (Diameter.factorial_bound hg hx)
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact h
  · obtain ⟨g,hg,rfl⟩ := mem_inv.mp h
    exact hs g hg

end Walk

end

section

namespace Walk
open Finset Equiv WordBall Twenty Five Real
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ}

structure Model (S : Finset (Perm V)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : ℕ) where
  w : S → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  ρ : Perm V → E ≃ₗᵢ[ℝ] E
  mul : ∀ g h v, ρ (g*h) v = ρ g (ρ h v)
  b : Perm V → E
  zero : b 1 = 0
  add : ∀ g h, b (g*h) = b g + ρ g (b h)
  bound : ∀ a : S, ‖b a.val‖ ≤ 2*(Fintype.card V:ℝ)^2
  second : ∑ a : S, w a * ‖b a.val‖^2 = 2
  drift : ‖∑ a : S, w a • b a.val‖^2 * (T:ℝ)^39 ≤ 1

def value (j : ℕ) (q : Fin j → S) := endpoint (fun g : S => g.val) j q

namespace Model
variable (M : Model S E T)

def eps := ‖∑ a : S, M.w a • M.b a.val‖
def block (t : ℕ) (q : Fin t → S) := (√(t:ℝ))⁻¹ • M.b (value t q)

end Model
end
end Walk

end

section

namespace Walk
open Finset
noncomputable section

def weight (t j : ℕ) : ℝ := (1 - j/(2*(t:ℝ))) / (2*(t:ℝ))

end
end Walk

end

section

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def avg (j : ℕ) (f : Perm V → ℝ) := ∑ q : Fin j → S, trials M.w q * f (value j q)

end
end Walk.Model

end

section

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def mean (j : ℕ) : E := ∑ q : Fin j → S, trials M.w q • M.b (value j q)

lemma mean_bound_aux {A : Type*} [Fintype A] (w : A → ℝ) (f : A → E)
    (hw : ∀ a, 0 ≤ w a) {C : ℝ} (ht : ∑ a, w a = 1) (hf : ∀ a, ‖f a‖ ≤ C) :
    ‖∑ a, w a • f a‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, w a * C := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw _)]
      exact mul_le_mul_of_nonneg_left (hf a) (hw a)
    _ = C := by rw [← sum_mul,ht,one_mul]

lemma eps_nn : 0 ≤ M.eps := norm_nonneg _

lemma small_eps {t : ℕ} (ht : t ≤ T) (hp : 0 < T) :
    √(t:ℝ) * M.eps ≤ ((T:ℝ)^19)⁻¹ := by
  have hn : (0:ℝ) < T := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr ht)) M.eps_nn).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hn.le,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) M.drift
  unfold eps
  ring

end
end Walk.Model

end

section

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def K (j : ℕ) (φ : E → ℝ) :=
  M.avg j (fun g => ∑ a : S, M.w a * φ (M.ρ g (M.b a.val)))

def variance (j : ℕ) (φ : E → ℝ) := M.avg j (fun g => φ (M.b g))

def sqTest (Q : E →ₗ[ℝ] F) (x : E) := ‖Q x‖^2

end
end Walk.Model

end

section

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def H (t : ℕ) (φ : E → ℝ) := ∑ j ∈ range t, weight t j * M.K j φ

end
end Walk.Model

end

section

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

abbrev Index (S : Finset (Perm V)) (t : ℕ) :=
  Σ i : Fin t, (Fin i.val → S) × ↥S

def weights (t : ℕ) (u : Index S t) : ℝ :=
  weight t u.1.val * trials M.w u.2.1 * M.w u.2.2

def sample (t : ℕ) (u : Index S t) : E :=
  M.ρ (value u.1.val u.2.1) (M.b u.2.2.val)

end
end Walk.Model

end

section

namespace Gap
open Finset
open scoped RealInnerProductSpace
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma op_norm_sq (e : OrthonormalBasis J ℝ E) (B : E →L[ℝ] E) :
    ‖B‖^2 ≤ ∑ j, ‖B (e j)‖^2 := by
  have ht : 0 ≤ ∑ j, ‖B (e j)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) ht).mp
  refine B.opNorm_le_bound (by positivity) fun x => ?_
  have h (y : E) : ∑ j, ⟪e j,y⟫ • B (e j) = B y := by
    simpa only [map_sum,map_smul] using congrArg B (e.sum_repr' y)
  have hh := norm_sum_le (univ : Finset J) fun j => ⟪e j,x⟫ • B (e j)
  rw [h] at hh
  simp only [norm_smul,Real.norm_eq_abs] at hh
  refine hh.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow,Real.sq_sqrt ht,mul_comm]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => |⟪e j,x⟫|) (fun j => ‖B (e j)‖)
  simpa only [sq_abs,e.sum_sq_inner_right] using hc

end Gap

end

section

namespace Gap
open Finset Module Submodule
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis J ℝ E) (S : Finset J)

def slice : Submodule ℝ E := span ℝ (Set.range fun j : ↥S => e j.val)

lemma slice_rank : finrank ℝ (slice e S) = S.card := by
  have h : LinearIndependent ℝ (fun j : ↥S => e j.val) :=
    e.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [slice,finrank_span_eq_card h,Fintype.card_coe]

variable [FiniteDimensional ℝ E]

lemma slice_fixed {j : J} (hj : j ∈ S) : (slice e S).starProjection (e j) = e j := by
  apply starProjection_eq_self_iff.mpr
  exact subset_span ⟨⟨j,hj⟩,rfl⟩

lemma slice_zero {j : J} (hj : j ∉ S) : (slice e S).starProjection (e j) = 0 := by
  have hle : slice e S ≤ (ℝ ∙ e j)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr
      (e.inner_eq_zero (by rintro rfl; exact hj k.property))
  have ho : e j ∈ (slice e S)ᗮ := by
    rw [mem_orthogonal']
    exact fun _ hx => mem_orthogonal_singleton_iff_inner_right.mp (hle hx)
  rw [starProjection_apply,orthogonalProjectionOnto_apply_of_mem_orthogonal ho,Submodule.coe_zero]

lemma slice_norm (x : E) :
    ‖(slice e S).starProjection x‖^2 = ∑ j ∈ S, ⟪e j,x⟫^2 := by
  rw [← e.sum_sq_inner_right]
  simp_rw [← inner_starProjection_left_eq_right]
  have hm (j) (hj : j ∉ S) : ⟪(slice e S).starProjection (e j),x⟫^2 = 0 := by
    rw [slice_zero e S hj,inner_zero_left]; norm_num
  rw [← sum_subset (subset_univ S) (fun j _ hj => hm j hj)]
  exact sum_congr rfl fun j hj => by rw [slice_fixed e S hj]

lemma slice_trace (V : E ≃ₗᵢ[ℝ] E) :
    ∑ j, ‖(slice e S).starProjection (V (e j))‖^2 = (S.card:ℝ) := by
  simp_rw [slice_norm]
  rw [sum_comm]
  have h (k : J) : ∑ j, ⟪e k,V (e j)⟫^2 = 1 := by
    have he (j) : ⟪e k,V (e j)⟫ = ⟪V.symm (e k),e j⟫ := by
      rw [V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
    simp_rw [he,e.sum_sq_inner_left,V.symm.norm_map,e.norm_eq_one,one_pow]
  simp_rw [h]
  simp

end
end Gap

end

section

namespace Gap
open Finset
variable {J : Type*} [Fintype J] {θ : J → ℝ} {h : ℝ}

lemma trace_count (hθ : ∀ j, 0 ≤ θ j) (ht : ∑ j, θ j ≤ 1) (hh : 0 < h)
    (S : Finset J) (hl : ∀ j ∈ S, h/2 ≤ θ j) :
    (S.card:ℝ) ≤ 2/h := by
  have hs := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at hs
  have hu := sum_le_univ_sum_of_nonneg (s := S) (f := θ) fun j => hθ j
  rw [le_div_iff₀ hh]
  linarith only [hs,hu,ht]

theorem band (hθ : ∀ j, 0 ≤ θ j) (ht : ∑ j, θ j ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (he : ∃ j, θ j = h) :
    ∃ (S : Finset J) (a : ℝ), 1 ≤ S.card ∧ (S.card:ℝ) ≤ 2/h ∧ h/2 ≤ a ∧
      (∀ j ∈ S, a + h^2/6 ≤ θ j) ∧ (∀ j ∉ S, θ j ≤ a) := by
  classical
  let T := univ.filter (fun j => h/2 ≤ θ j)
  have ht' : (T.card:ℝ)*h ≤ 2 := (le_div_iff₀ hh).mp
    (trace_count hθ ht hh T fun _ hj => (mem_filter.mp hj).2)
  let a (i : Fin (T.card+1)) : ℝ := h/2 + (i.val:ℝ)*(h^2/6)
  have hlo (i) : h/2 ≤ a i := le_add_of_nonneg_right (by positivity)
  have hhi (i : Fin (T.card+1)) : a i + h^2/6 ≤ h := by
    have hi : (i.val:ℝ) ≤ T.card := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hp := mul_le_mul_of_nonneg_right hi (sq_nonneg h)
    unfold a
    linarith only [hp,mul_le_mul_of_nonneg_right ht' hh.le,mul_le_mul_of_nonneg_left hh' hh.le]
  have hn : ∃ i, ∀ j, a i < θ j → a i + h^2/6 ≤ θ j := by
    by_contra! hf
    choose p hp hq using hf
    have hpT (i) : p i ∈ T := mem_filter.mpr ⟨mem_univ _,(hlo i).trans (hp i).le⟩
    let q (i) : ↥T := ⟨p i,hpT i⟩
    have hstrict : StrictMono (θ ∘ Subtype.val ∘ q) := by
      intro i j hij
      change θ (p i) < θ (p j)
      refine (hq i).trans_le (le_trans ?_ (hp j).le)
      have hij' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
      unfold a
      linarith only [mul_le_mul_of_nonneg_right hij' (sq_nonneg h)]
    have hcard := Fintype.card_le_of_injective q
      (fun i j hij => hstrict.injective (congrArg (θ ∘ Subtype.val) hij))
    rw [Fintype.card_fin,Fintype.card_coe] at hcard
    omega
  obtain ⟨i,hi⟩ := hn
  let S := univ.filter (fun j => a i < θ j)
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj]; linarith only [hhi i,sq_pos_of_pos hh]⟩⟩
  have hm (j) (hj : j ∈ S) : a i < θ j := (mem_filter.mp hj).2
  refine ⟨S,a i,card_pos.mpr hs,trace_count hθ ht hh S (fun j hj =>
    (hlo i).trans (hm j hj).le),hlo i,fun j hj => hi j (hm j hj),?_⟩
  intro j hj
  exact le_of_not_gt fun hgt => hj (mem_filter.mpr ⟨mem_univ _,hgt⟩)

end Gap

end

section

namespace Gap
open Finset Module
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (e : OrthonormalBasis J ℝ E) (S : Finset J)
  (V : E ≃ₗᵢ[ℝ] E) {θ : J → ℝ} {a h : ℝ}

def defect (U : Submodule ℝ E) (V : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection

lemma defect_apply (U : Submodule ℝ E) (x : E) :
    defect U V x = U.starProjection (V x) - V (U.starProjection x) := rfl

lemma gain (hin : ∀ j ∈ S, a + h^2/6 ≤ θ j) (hout : ∀ j ∉ S, θ j ≤ a) (j : J) :
    θ j * ‖(slice e S).starProjection (V (e j))‖^2 +
      h^2/12 * ‖defect (slice e S) V (e j)‖^2 ≤
    θ j * ‖(slice e S).starProjection (e j)‖^2 +
      (a+h^2/12) * (‖(slice e S).starProjection (V (e j))‖^2 -
        ‖(slice e S).starProjection (e j)‖^2) := by
  rw [defect_apply]
  by_cases hj : j ∈ S
  · rw [slice_fixed e S hj,e.norm_eq_one,norm_sub_rev]
    have he := (slice e S).norm_sq_eq_add_norm_sq_starProjection (V (e j))
    rw [Submodule.starProjection_orthogonal_val,V.norm_map,e.norm_eq_one,one_pow] at he
    have hs := sq_nonneg ‖V (e j) - (slice e S).starProjection (V (e j))‖
    rw [show ‖V (e j) - (slice e S).starProjection (V (e j))‖^2 =
      1 - ‖(slice e S).starProjection (V (e j))‖^2 by linarith only [he]] at hs ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr (hin j hj)) hs]
  · rw [slice_zero e S hj,map_zero,sub_zero,norm_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr (hout j hj))
      (sq_nonneg ‖(slice e S).starProjection (V (e j))‖)]

lemma slice_mass : ∑ j, ‖(slice e S).starProjection (e j)‖^2 = (S.card:ℝ) :=
  slice_trace e S (LinearIsometryEquiv.refl ℝ E)

theorem comparison (hin : ∀ j ∈ S, a + h^2/6 ≤ θ j) (hout : ∀ j ∉ S, θ j ≤ a) :
    (∑ j, θ j * ‖(slice e S).starProjection (V (e j))‖^2) +
      h^2/12 * ‖defect (slice e S) V‖^2 ≤
    ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 := by
  have ht := sum_le_sum (s := univ) fun j _ => gain e S V hin hout j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    slice_trace,slice_mass,sub_self,mul_zero,add_zero] at ht
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (op_norm_sq e _) (by positivity))).trans ht

theorem slice_lower (hin : ∀ j ∈ S, a + h^2/6 ≤ θ j) (ha : h/2 ≤ a) :
    (S.card:ℝ)*h/2 ≤ ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 := by
  have hh (j : J) : (h/2)*‖(slice e S).starProjection (e j)‖^2 ≤
      θ j * ‖(slice e S).starProjection (e j)‖^2 := by
    by_cases hj : j ∈ S
    · exact mul_le_mul_of_nonneg_right (by linarith only [hin j hj,ha,sq_nonneg h]) (sq_nonneg _)
    · simp [slice_zero e S hj]
  have ht := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [← mul_sum,slice_mass] at ht
  linarith only [ht]

end
end Gap

end

section

namespace Gap
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {I E J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

def moment (f : I → E) (w : I → ℝ) : E →ₗ[ℝ] E where
  toFun x := ∑ i, (w i * ⟪x,f i⟫) • f i
  map_add' x y := by simp only [inner_add_left,mul_add,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [real_inner_smul_left,RingHom.id_apply,smul_sum,smul_smul]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm]

lemma symmetric (f : I → E) (w : I → ℝ) : (moment f w).IsSymmetric := by
  intro x y
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm y (f i)]; ring

lemma quadratic (f : I → E) (w : I → ℝ) (x : E) :
    ∑ i, w i * ⟪x,f i⟫^2 = ⟪x,moment f w x⟫ := by
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,inner_sum,real_inner_smul_right,sq,mul_assoc]

structure Diagonal (f : I → E) (w : I → ℝ) (e : OrthonormalBasis J ℝ E) (θ : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ θ j
  trace : ∑ j, θ j ≤ 1
  eval : ∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 = ∑ j, θ j * ⟪x,e j⟫^2
  coord : ∀ j, ∑ i, w i * ⟪e j,f i⟫^2 = θ j

theorem diagonal [FiniteDimensional ℝ E] (f : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i * ‖f i‖^2 ≤ 1) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (θ : Fin (finrank ℝ E) → ℝ),
      Diagonal f w e θ := by
  let s := symmetric f w
  let e := s.eigenvectorBasis rfl
  let θ := s.eigenvalues rfl
  have eig (j) : moment f w (e j) = θ j • e j := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using s.apply_eigenvectorBasis rfl j
  have coord (j) : ∑ i, w i * ⟪e j,f i⟫^2 = θ j := by
    rw [quadratic,eig,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
    ring
  refine ⟨e,θ,?_,?_,?_,coord⟩
  · intro j
    rw [← coord]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · simp_rw [← coord]
    rw [sum_comm]
    simp_rw [← mul_sum,e.sum_sq_inner_right]
    exact hm
  · intro x
    rw [quadratic,← e.sum_inner_mul_inner x (moment f w x)]
    refine sum_congr rfl fun j _ => ?_
    rw [← s (e j) x,eig,real_inner_smul_left,real_inner_comm x (e j)]
    ring

theorem Diagonal.top {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      (∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 ≤ h * ‖x‖^2) ∧ (0 < h → ∃ j, θ j = h) := by
  classical
  let S := insert 0 (univ.image θ)
  have hs : (0:ℝ) ∈ S := mem_insert_self _ _
  let h := S.max' ⟨0,hs⟩
  have hm : h ∈ S := max'_mem S _
  have he (hp : 0 < h) : ∃ j, θ j = h := by
    obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hp.ne')
    exact ⟨j,hj⟩
  refine ⟨h,le_max' _ _ hs,?_,?_,he⟩
  · by_cases hp : 0 < h
    · obtain ⟨j,hj⟩ := he hp
      rw [← hj]
      exact (single_le_sum (f := θ) (fun i _ => H.nonneg i) (mem_univ j)).trans H.trace
    · linarith only [hp]
  · intro x
    rw [H.eval,← e.sum_sq_inner_left x,mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))

end
end Gap

end

section

namespace Gap
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {I E J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Diagonal.rotated {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) (S : Finset J) (V : E ≃ₗᵢ[ℝ] E) :
    ∑ i, w i * ‖(slice e S).starProjection (V (f i))‖^2 =
      ∑ j, θ j * ‖(slice e S).starProjection (V (e j))‖^2 := by
  have he (k) (x : E) : ⟪e k,V x⟫ = ⟪V.symm (e k),x⟫ := by
    rw [V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
  simp_rw [slice_norm,he,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => H.eval _

lemma Diagonal.projected {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) (S : Finset J) :
    ∑ i, w i * ‖(slice e S).starProjection (f i)‖^2 =
      ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 :=
  H.rotated S (LinearIsometryEquiv.refl ℝ E)

def Good (f : I → E) (w : I → ℝ) (h : ℝ) (U : Submodule ℝ E) : Prop :=
  1 ≤ finrank ℝ U ∧ (finrank ℝ U:ℝ) ≤ 2/h ∧
  (finrank ℝ U:ℝ)*h/2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2 ∧
  ∀ V : E ≃ₗᵢ[ℝ] E, (∑ i, w i * ‖U.starProjection (V (f i))‖^2) +
    h^2/12 * ‖defect U V‖^2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2

theorem attained (f : I → E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i * ‖f i‖^2 ≤ 1) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ (∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 ≤ h * ‖x‖^2) ∧
      (0 < h → (∃ x : E, ‖x‖ = 1 ∧ ∑ i, w i * ⟪x,f i⟫^2 = h) ∧
        ∃ U : Submodule ℝ E, Good f w h U) := by
  obtain ⟨e,θ,H⟩ := diagonal f w hw hm
  obtain ⟨h,hl,hu,hx,he⟩ := H.top
  refine ⟨h,hl,hu,hx,?_⟩
  intro hp
  obtain ⟨j,hj⟩ := he hp
  obtain ⟨S,a,hs,ht,ha,hin,hout⟩ := band H.nonneg H.trace hp hu (he hp)
  refine ⟨⟨e j,e.norm_eq_one j,(H.coord j).trans hj⟩,slice e S,?_⟩
  unfold Good
  rw [slice_rank]
  refine ⟨hs,ht,?_,?_⟩
  · rw [H.projected]
    exact slice_lower e S hin ha
  · intro V
    rw [H.rotated,H.projected]
    exact comparison e S V hin hout

end
end Gap

end

section

namespace Walk.Model
open Module
open scoped RealInnerProductSpace
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Equiv.Perm V)} {T : ℕ} (M : Model S E T) [FiniteDimensional ℝ E]

structure Peak (t : ℕ) (h : ℝ) (U : Submodule ℝ E) : Prop where
  pos : 1 ≤ finrank ℝ U
  rank : (finrank ℝ U : ℝ) ≤ 2/h
  mass : (finrank ℝ U : ℝ)*h/2 ≤ M.H t (fun x => ‖U.starProjection x‖^2)
  gap : ∀ V : E ≃ₗᵢ[ℝ] E,
    M.H t (fun x => ‖U.starProjection (V x)‖^2) + h^2/12 * ‖Gap.defect U V‖^2 ≤
      M.H t (fun x => ‖U.starProjection x‖^2)

structure Profile (a : ℕ → ℝ) : Prop where
  upper : ∀ t, 0 < t → a t ≤ 1
  bound : ∀ t, 0 < t → ∀ x : E, M.H t (fun y => ⟪x,y⟫^2) ≤ a t * ‖x‖^2
  peak : ∀ t, 0 < t → 0 < a t → ∃ U, M.Peak t (a t) U

end Walk.Model

end

section

namespace Walk
open Real
noncomputable section

def rounds (L : ℝ) := ⌈6*log L⌉₊

end
end Walk

end

section

namespace Walk
open Real
noncomputable section

structure Schedule (n D T s t : ℕ) (h : ℝ) : Prop where
  large : 100000000 ≤ log n
  size : D = n^1000000000000
  lower : D ≤ s
  spacing : D^2000*s ≤ t
  upper : t ≤ T
  top : 1/log n ≤ h

namespace Schedule

variable {n D T s t : ℕ} {h : ℝ} (B : Schedule n D T s t h)
include B

lemma log_pos : 0 < log n := by linarith only [B.large]

end Schedule
end
end Walk

end

section

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def direction (x : E) : E →ₗ[ℝ] ℝ where
  toFun y := ⟪x,y⟫
  map_add' := inner_add_right x
  map_smul' r y := by simp [real_inner_smul_right]

end
end Walk.Model

end

section

namespace Walk
open Real
variable {n T r : ℕ}

theorem factorial_budget (hn : 2 ≤ n) (ht : n^10 ≤ T) (hr : r ≤ n^3) :
    (n.factorial:ℝ)^4 * 2 * r * (2*exp (-(T:ℝ)/2)) < 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have hr' : (r:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hr
  have h4 : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hpow : (n.factorial:ℝ)^4 * 2 * r * 2 ≤ (n:ℝ)^(n*4+5) := by
    calc
      _ = (n.factorial:ℝ)^4 * r * 4 := by ring
      _ ≤ ((n:ℝ)^n)^4 * n^3 * n^2 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hf 4) hr'
          (by positivity) (by positivity)) h4 (by norm_num) (by positivity)
      _ = _ := by rw [pow_add,pow_mul]; ring
  have htime : (n:ℝ)^2 * 2^8 ≤ T := by
    calc
      _ ≤ (n:ℝ)^2 * n^8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn' 8) (by positivity)
      _ = (n:ℝ)^10 := by ring
      _ ≤ T := by exact_mod_cast ht
  have he : (n:ℝ)^(n*4+5) < exp ((T:ℝ)/2) := by
    rw [← log_lt_iff_lt_exp (by positivity),log_pow,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_ofNat]
    have hlog := log_le_sub_one_of_pos hn0
    nlinarith only [htime,hn',mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ (n:ℝ)*4+5)]
  rw [neg_div,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  exact hpow.trans_lt he

end Walk

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Twenty
open Finset
variable {p : ℕ} {Z B r δ z : ℝ}

def offset (B : ℝ) (p : ℕ) : ℝ := (100*B*p)^4

theorem offset_pos (hB : 1 ≤ B) (hp : 1 ≤ p) : 0 < offset B p := by
  unfold offset
  have : (0:ℝ) < p := Nat.cast_pos.mpr hp
  positivity

theorem offset_budget (hB : 1 ≤ B) (hp : 1 ≤ p) :
    10*(p:ℝ)^2*(B^2+1)^2 ≤ offset B p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hh : B^2+1 ≤ 2*B^2 := by linarith only [one_le_pow₀ hB (n := 2)]
  calc
    _ ≤ 10*(p:ℝ)^4*(2*B^2)^2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (by decide : 2 ≤ 4)) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by positivity)
    _ = 40*(B^4*(p:ℝ)^4) := by ring
    _ ≤ 100^4*(B^4*(p:ℝ)^4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold offset; ring

theorem shift_lower (hB : 1 ≤ B) (hp : 1 ≤ p) (hz : r^2 + offset B p ≤ Z)
    (hd : -(2*r*B + 1/2) ≤ δ) : Z/2 ≤ Z + (p:ℝ)*δ := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 4*(p:ℝ)^2*B^2 + p ≤ 10*(p:ℝ)^2*(B^2+1)^2 := by
    have h₁ : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [hp']
    linarith only [h₁,sq_nonneg (p:ℝ),
      mul_nonneg (sq_nonneg (p:ℝ)) (sq_nonneg B),
      mul_nonneg (sq_nonneg (p:ℝ)) (show 0 ≤ B^4 by positivity)]
  linarith only [h₀.trans (offset_budget hB hp),hz,sq_nonneg (r-2*(p:ℝ)*B),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p)]

lemma bernoulli {p : ℕ} (hz : 0 < 1+z)
    (hl : 1/2 ≤ 1+(p:ℝ)*z) :
    ((1+z)^p)⁻¹ ≤ 1-(p:ℝ)*z+2*((p:ℝ)*z)^2 := by
  have ht : 0 < 1+(p:ℝ)*z := by linarith only [hl]
  calc
    _ ≤ (1+(p:ℝ)*z)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le ht (one_add_mul_le_pow (by linarith only [hz]) p)
    _ = 1-(p:ℝ)*z + ((p:ℝ)*z)^2/(1+(p:ℝ)*z) := by
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ((p:ℝ)*z))]

theorem reciprocal_jump (hz : 0 < Z) (hd : 0 < Z+δ)
    (hl : Z/2 ≤ Z + (p:ℝ)*δ) :
    ((Z+δ)^p)⁻¹ ≤ (Z^p)⁻¹ *
      (1-((p:ℝ)/Z)*δ + 2*((p:ℝ)/Z)^2*δ^2) := by
  have hx : Z * (1+δ/Z) = Z+δ := by field_simp
  have hy : Z * (1+(p:ℝ)*(δ/Z)) = Z+(p:ℝ)*δ := by field_simp
  have ha : 0 < 1+δ/Z := pos_of_mul_pos_right (hx.symm ▸ hd) hz.le
  have hb : 1/2 ≤ 1+(p:ℝ)*(δ/Z) := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hy,hl]
  rw [← hx,mul_pow,mul_inv]
  refine mul_le_mul_of_nonneg_left ((bernoulli ha hb).trans_eq ?_) (by positivity)
  ring

end Twenty

end

section

namespace Twenty
open Finset
variable {A : Type*} [Fintype A] {p : ℕ} {Z M Q r B : ℝ}

theorem drift_budget (hz : 0 < Z) (hm : 2/5 ≤ M) (hq : 5*(p:ℝ)*Q ≤ Z) :
    1-((p:ℝ)/Z)*M + 2*((p:ℝ)/Z)^2*Q ≤ 1 := by
  have h : (p:ℝ)/Z * (2*Q) ≤ M := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]
    linarith only [hq,hz,mul_le_mul_of_nonneg_right hm hz.le]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p:ℝ)/Z)]

theorem second_budget (hB : 1 ≤ B) (hp : 1 ≤ p) (hz : r^2+offset B p ≤ Z)
    {D : ℝ} (hd : D ≤ r^2/(50*p))
    (hq : Q ≤ 8*D + 2*(B^2+1)^2) :
    5*(p:ℝ)*Q ≤ Z := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by positivity)] at hd
  have h : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [hp']
  linarith only [hd,hz,offset_budget hB hp,sq_nonneg r,
    mul_le_mul_of_nonneg_left h (sq_nonneg (B^2+1)),
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)]

theorem mean_jump (w Δ : A → ℝ) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hz : 0 < Z)
    (hd : ∀ a, w a ≠ 0 → 0 < Z+Δ a)
    (hl : ∀ a, w a ≠ 0 → Z/2 ≤ Z+(p:ℝ)*Δ a)
    (hm : 2/5 ≤ ∑ a, w a * Δ a) (hq : 5*(p:ℝ)*(∑ a, w a*(Δ a)^2) ≤ Z) :
    (∑ a, w a * ((Z+Δ a)^p)⁻¹) ≤ (Z^p)⁻¹ := by
  let t := (p:ℝ)/Z
  have hu (a : A) : w a * ((Z+Δ a)^p)⁻¹ ≤ (Z^p)⁻¹ *
      (w a - t*(w a*Δ a) + (2*t^2)*(w a*(Δ a)^2)) := by
    by_cases ha : w a = 0
    · simp [ha]
    refine (mul_le_mul_of_nonneg_left
      (reciprocal_jump hz (hd _ ha) (hl _ ha)) (hw a)).trans_eq ?_
    unfold t
    ring
  apply (sum_le_sum (s := univ) fun a _ => hu a).trans
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,ht]
  exact mul_le_of_le_one_right (by positivity) (drift_budget hz hm hq)

end Twenty

end

section

namespace Twenty
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p m : ℕ} {B : ℝ}

def jump (x y : E) : ℝ := 2*⟪x,y⟫ + ‖y‖^2 - 1/2

theorem jump_energy (x y : E) (O : E ≃ₗᵢ[ℝ] E) :
    ‖x + O y‖^2 = ‖x‖^2 + jump (O.symm x) y + 1/2 := by
  have he : ⟪O.symm x,y⟫ = ⟪x,O y⟫ := by
    rw [← O.inner_map_map,O.apply_symm_apply]
  rw [norm_add_sq_real,O.norm_map,jump,he]
  ring

theorem jump_lower (x y : E) (hy : ‖y‖ ≤ B) :
    -(2*‖x‖*B + 1/2) ≤ jump x y := by
  have h := (abs_le.mp (abs_real_inner_le_norm x y)).1
  unfold jump
  linarith only [h,mul_le_mul_of_nonneg_left hy (norm_nonneg x),sq_nonneg ‖y‖]

theorem jump_upper (x y : E) (hy : ‖y‖ ≤ B) :
    jump x y ^ 2 ≤ 8*⟪x,y⟫^2 + 2*(B^2+1)^2 := by
  have h : |‖y‖^2 - 1/2| ≤ B^2+1 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg B,sq_nonneg ‖y‖]
    · linarith only [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  unfold jump
  linarith only [hh,sq_nonneg (2*⟪x,y⟫ - (‖y‖^2-1/2))]

theorem mean_lower (w : A → ℝ) (Y : A → E) (x : E) (ht : ∑ a, w a = 1)
    (hx : ‖x‖ ≤ 2*(m:ℝ)*B)
    (hm : (m:ℝ)*B*‖∑ a, w a • Y a‖ ≤ 1/10)
    (hv : 3/2 ≤ ∑ a, w a * ‖Y a‖^2) :
    2/5 ≤ ∑ a, w a * jump x (Y a) := by
  let M := ∑ a, w a • Y a
  have hi := (abs_le.mp (abs_real_inner_le_norm x M)).1
  have h : -(2/10:ℝ) ≤ ⟪x,M⟫ := by
    have hhm : (m:ℝ)*B*‖M‖ ≤ 1/10 := hm
    linarith only [hi,hhm,mul_le_mul_of_nonneg_right hx (norm_nonneg M)]
  have he (a : A) : w a * jump x (Y a) =
      2*⟪x,w a • Y a⟫ + w a * ‖Y a‖^2 - w a * (1/2) := by
    rw [jump,real_inner_smul_right]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← inner_sum,← sum_mul,ht]
  unfold M at h
  linarith only [h,hv]

theorem mean_upper (w : A → ℝ) (Y : A → E) (x : E)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hb : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ B) :
    (∑ a, w a * (jump x (Y a))^2) ≤
      8 * (∑ a, w a * ⟪x,Y a⟫^2) + 2*(B^2+1)^2 := by
  have h (a : A) :
      w a * (jump x (Y a))^2 ≤ 8*(w a * ⟪x,Y a⟫^2) + w a * (2*(B^2+1)^2) := by
    by_cases ha : w a = 0
    · simp [ha]
    exact (mul_le_mul_of_nonneg_left (jump_upper x (Y a) (hb _ ha)) (hw a)).trans_eq (by ring)
  have hu := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_add_distrib,← mul_sum,← sum_mul,ht,one_mul] at hu
  exact hu

end
end Twenty

end

section

namespace Twenty
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}

structure Hyp (w : A → ℝ) (Y : A → E) (m p : ℕ) (B : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  p_pos : 1 ≤ p
  B_pos : 1 ≤ B
  bounded : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ B
  drift : (m:ℝ)*B*‖∑ a, w a • Y a‖ ≤ 1/10
  variance : 3/2 ≤ ∑ a, w a * ‖Y a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x,Y a⟫^2) ≤ ‖x‖^2/(50*p)

def energy (B : ℝ) (p k : ℕ) (x : E) := ‖x‖^2 + offset B p + (k:ℝ)/2
def potential (B : ℝ) (p k : ℕ) (x : E) := ((energy B p k x)^p)⁻¹

omit [InnerProductSpace ℝ E] in
theorem energy_pos (hB : 1 ≤ B) (hp : 1 ≤ p) (k : ℕ) (x : E) :
    0 < energy B p k x := by
  have := offset_pos hB hp
  unfold energy
  positivity

theorem energy_step (B : ℝ) (p k : ℕ) (x y : E) (O : E ≃ₗᵢ[ℝ] E) :
    energy B p k (x + O y) = energy B p (k+1) x + jump (O.symm x) y := by
  unfold energy
  rw [jump_energy,Nat.cast_add,Nat.cast_one]
  ring

theorem step (h : Hyp w Y m p B) (k : ℕ) (x : E) (O : E ≃ₗᵢ[ℝ] E)
    (hx : ‖x‖ ≤ 2*(m:ℝ)*B) :
    (∑ a, w a * potential B p k (x + O (Y a))) ≤ potential B p (k+1) x := by
  let Z := energy B p (k+1) x
  have hpos := energy_pos h.B_pos h.p_pos (k+1) x
  have hz : ‖O.symm x‖^2 + offset B p ≤ Z := by
    rw [O.symm.norm_map]
    exact le_add_of_nonneg_right (by positivity)
  have hx' : ‖O.symm x‖ ≤ 2*(m:ℝ)*B := by rwa [O.symm.norm_map]
  unfold potential
  simp_rw [energy_step]
  refine mean_jump w (fun a => jump (O.symm x) (Y a)) h.nn h.total hpos ?_ ?_
    (mean_lower w Y _ h.total hx' h.drift h.variance)
    (second_budget h.B_pos h.p_pos hz (h.direction _) (mean_upper w Y _ h.nn h.total h.bounded))
  · intro a _
    rw [← energy_step]
    exact energy_pos h.B_pos h.p_pos _ _
  · intro a ha
    exact shift_lower h.B_pos h.p_pos hz (jump_lower _ _ (h.bounded a ha))

end
end Twenty

end

section

namespace Twenty
open Finset Five
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

theorem radius (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Predictable Y X m) {j : ℕ} (hj : j ≤ m) (q : Fin j → A)
    (hq : trials w q ≠ 0) : ‖X j q‖ ≤ (j:ℝ)*B := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => A)).surjective q
    change trials w (extend q a) ≠ 0 at hq
    rw [weight_extend] at hq
    have hq₁ := left_ne_zero_of_mul hq
    have ha := right_ne_zero_of_mul hq
    obtain ⟨O,hO⟩ := hX j hj q
    change ‖X (j+1) (extend q a)‖ ≤ _
    rw [hO,Nat.cast_succ,add_mul,one_mul]
    apply le_trans (norm_add_le _ _)
    rw [O.norm_map]
    exact add_le_add (ih (by omega) q hq₁) (h.bounded a ha)

theorem mean_potential (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Predictable Y X m) (c : E) (hc : ‖c‖ ≤ (m:ℝ)*B) (j : ℕ) (hj : j ≤ m) :
    (∑ q, trials w q * potential B p (m-j) (X j q - c)) ≤ potential B p m (0:E) := by
  induction j with
  | zero =>
    simp_rw [h₀,Nat.sub_zero]
    rw [← sum_mul,trials_total w h.total,one_mul]
    have hle : energy B p m (0:E) ≤ energy B p m (0-c) := by
      unfold energy
      rw [norm_zero]
      exact add_le_add_left (add_le_add_left (pow_le_pow_left₀ le_rfl (norm_nonneg _) 2) _) _
    unfold potential
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (pow_pos (energy_pos h.B_pos h.p_pos m (0:E)) p)
      (pow_le_pow_left₀ (energy_pos h.B_pos h.p_pos m (0:E)).le hle p)
  | succ j ih =>
    rw [condition_last w (fun q => potential B p (m-(j+1)) (X (j+1) q - c))]
    refine le_trans ?_ (ih (by omega))
    refine sum_le_sum fun q _ => ?_
    by_cases hq : trials w q = 0
    · simp [hq]
    obtain ⟨O,hO⟩ := hX j hj q
    have hx : ‖X j q‖ ≤ (m:ℝ)*B := (radius h h₀ hX (by omega) q hq).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans h.B_pos))
    apply mul_le_mul_of_nonneg_left _ (trials_nn w h.nn q)
    have hu : ‖X j q - c‖ ≤ 2*(m:ℝ)*B := by
      linarith only [norm_sub_le (X j q) c,hx,hc]
    have he (a) : X (j+1) (extend q a) - c = X j q - c + O (Y a) := by
      rw [hO,add_sub_right_comm]
    simp_rw [he]
    rw [show m-j = m-(j+1)+1 by omega]
    exact step h _ _ O hu

end Twenty

end

section

namespace Twenty
open Finset Five
open scoped RealInnerProductSpace
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

omit [InnerProductSpace ℝ E] in
lemma terminal (hB : 1 ≤ B) (hp : 1 ≤ p) (x : E) (hx : ‖x‖ ≤ 1) :
    1 ≤ (offset B p + 1)^p * potential B p 0 x := by
  have h : energy B p 0 x ≤ offset B p + 1 := by
    unfold energy
    rw [Nat.cast_zero,zero_div,add_zero,add_comm]
    exact add_le_add_right ((pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (one_pow _)) _
  have he := energy_pos hB hp 0 x
  rw [potential,← div_eq_mul_inv,one_le_div (pow_pos he p)]
  exact pow_le_pow_left₀ he.le h p

theorem small_ball_center (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m) (c : E) (hc : ‖c‖ ≤ (m:ℝ)*B) :
    (∑ q, if ‖X m q - c‖ ≤ 1 then trials w q else 0) ≤
      ((offset B p+1)/(offset B p+(m:ℝ)/2))^p := by
  let C := (offset B p + 1)^p
  have hpos := offset_pos h.B_pos h.p_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hq (q : Fin m → A) : (if ‖X m q - c‖ ≤ 1 then trials w q else 0) ≤
      C * (trials w q * potential B p 0 (X m q - c)) := by
    have hw := trials_nn w h.nn q
    split
    · rename_i hx
      rw [mul_left_comm]
      exact le_mul_of_one_le_right hw (terminal h.B_pos h.p_pos _ hx)
    · have := energy_pos h.B_pos h.p_pos 0 (X m q - c)
      unfold potential
      positivity
  have hsum := mean_potential h h₀ hX c hc m le_rfl
  rw [Nat.sub_self] at hsum
  refine (sum_le_sum (s := univ) fun q _ => hq q).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hC).trans_eq ?_
  rw [div_pow,div_eq_mul_inv]
  simp [C,potential,energy]

end Twenty

end

section

namespace Twenty
open Finset Five
variable {A E K : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq K] {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

theorem fibre_prob (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m)
    (F : (Fin m → A) → K)
    (hd : ∀ q r, trials w q ≠ 0 → trials w r ≠ 0 → F q = F r → ‖X m q - X m r‖ ≤ 1)
    (k : K) :
    (∑ q, if F q = k then trials w q else 0) ≤
      ((offset B p+1)/(offset B p+(m:ℝ)/2))^p := by
  by_cases hk : ∃ r, trials w r ≠ 0 ∧ F r = k
  · obtain ⟨r,hr,rfl⟩ := hk
    have hu := small_ball_center h h₀ hX (X m r) (radius h h₀ hX le_rfl r hr)
    refine le_trans (sum_le_sum ?_) hu
    intro q _
    split
    · rename_i hq
      by_cases hw : trials w q = 0
      · simp [hw]
      rw [ite_eq_left (hd q r hw hr hq)]
    · split
      · exact trials_nn _ h.nn _
      · exact le_rfl
  · have hz (q) : (if F q = k then trials w q else 0) = 0 := by
      split
      · rename_i hq
        exact Classical.byContradiction fun he => hk ⟨q,he,hq⟩
      · rfl
    simp_rw [hz,sum_const_zero]
    have := offset_pos h.B_pos h.p_pos
    positivity

theorem encoding_card (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m)
    (T : Finset K) (F : (Fin m → A) → K)
    (hs : ∀ q, trials w q ≠ 0 → F q ∈ T)
    (hd : ∀ q r, trials w q ≠ 0 → trials w r ≠ 0 → F q = F r → ‖X m q - X m r‖ ≤ 1) :
    ((offset B p+(m:ℝ)/2)/(offset B p+1))^p ≤ (T.card:ℝ) := by
  have hm := sum_le_sum (s := T) fun k _ => fibre_prob h h₀ hX F hd k
  rw [sum_comm,sum_const,nsmul_eq_mul] at hm
  have he (q) : (∑ k ∈ T, if F q = k then trials w q else 0) = trials w q := by
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i hq
      exact (not_ne_iff.mp fun hu => hq (hs _ hu)).symm
  simp_rw [he,trials_total w h.total] at hm
  have hu := offset_pos h.B_pos h.p_pos
  have hx : 0 < ((offset B p+1)/(offset B p+(m:ℝ)/2))^p := by positivity
  refine le_of_mul_le_mul_right (le_trans ?_ hm) hx
  have heq : ((offset B p+(m:ℝ)/2)/(offset B p+1)) *
      ((offset B p+1)/(offset B p+(m:ℝ)/2)) = 1 := by
    field_simp
  rw [← mul_pow,heq,one_pow]

end Twenty

end

section

namespace Twenty
open Real
variable {n T p : ℕ} {R B : ℝ}

theorem block_bound (hn : 2 ≤ n) (hT : 10 ≤ (T:ℝ)) (ht : (n:ℝ)^6 ≤ T)
    (hp : 1 ≤ p) (hu : 200*(p:ℝ) ≤ n)
    (hb : B = 2*(n:ℝ)^2*sqrt T) :
    1 ≤ B ∧ B ≤ T ∧ offset B p ≤ (T:ℝ)^4 := by
  have ht' : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 ≤ B := by
    rw [hb]
    refine one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn')) ?_
    exact (le_sqrt (by norm_num) ht').mpr (by linarith only [hT])
  have h₂ : 100*B*p ≤ (T:ℝ) := by
    have hc : (n:ℝ)^3 ≤ sqrt T :=
      (le_sqrt (by positivity) ht').mpr (by rw [← pow_mul]; exact ht)
    calc
      _ = (200*(p:ℝ))*((n:ℝ)^2*sqrt T) := by rw [hb]; ring
      _ ≤ (n:ℝ)*((n:ℝ)^2*sqrt T) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (n:ℝ)^3*sqrt T := by ring
      _ ≤ sqrt T * sqrt T := mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)
      _ = _ := mul_self_sqrt ht'
  refine ⟨h₁,?_,pow_le_pow_left₀ (by positivity) h₂ 4⟩
  have h₃ := mul_le_mul_of_nonneg_left hp' (zero_le_one.trans h₁)
  linarith only [h₁,h₂,h₃]

end Twenty

end

section

namespace Twenty
open Real
variable {T p n : ℕ} {u R : ℝ}

theorem ratio_lower (ht : 10 ≤ (T:ℝ)) (hu : u ≤ (T:ℝ)^4) (hp : 0 ≤ u) :
    (T:ℝ)^2 ≤ (u + ((T^10:ℕ):ℝ)/2) / (u+1) := by
  have h₁ : (1:ℝ) ≤ T := by linarith only [ht]
  rw [Nat.cast_pow,le_div_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (T:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6)
  linarith only [h₂,h₃,hp,pow_le_pow_right₀ h₁ (by decide : 2 ≤ 6),
    pow_le_pow_right₀ h₁ (by decide : 7 ≤ 10),pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6]

end Twenty

end

section

namespace Walk
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Kernel (A E : Type*) [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  rot : A → E ≃ₗᵢ[ℝ] E
  rev : A ≃ A
  back : ∀ a, rot (rev a) = (rot a).symm
  even : ∀ a, w (rev a) = w a

namespace Kernel
variable (K : Kernel A E)

def drift (x : E) := ∑ a, K.w a • (K.rot a x - x)
def energy (x : E) : ℝ := -⟪x,K.drift x⟫
def step (x : E) := x + (1/2:ℝ) • K.drift x

theorem symmetric (x y : E) : ⟪x,K.drift y⟫ = ⟪y,K.drift x⟫ := by
  unfold drift
  rw [inner_sum,inner_sum,← Equiv.sum_comp K.rev]
  refine sum_congr rfl fun a _ => ?_
  rw [K.back,K.even,real_inner_smul_right,real_inner_smul_right,
    inner_sub_right,inner_sub_right,← (K.rot a).inner_map_map x ((K.rot a).symm y),
    (K.rot a).apply_symm_apply,real_inner_comm y (K.rot a x),real_inner_comm x y]

theorem squared (x : E) :
    (∑ a, K.w a * ‖K.rot a x - x‖^2) = 2*K.energy x := by
  unfold energy drift
  rw [inner_sum,← sum_neg_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [norm_sub_sq_real,(K.rot a).norm_map,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm x (K.rot a x)]
  ring

theorem nonneg (x : E) : 0 ≤ K.energy x := by
  have h := sum_nonneg (s := univ) fun a _ =>
    mul_nonneg (K.nn a) (sq_nonneg ‖K.rot a x - x‖)
  rw [K.squared] at h
  linarith only [h]

theorem upper (x : E) : K.energy x ≤ 2*‖x‖^2 := by
  have h (a : A) : ‖K.rot a x - x‖^2 ≤ 4*‖x‖^2 := by
    have h' := norm_sub_le (K.rot a x) x
    rw [(K.rot a).norm_map] at h'
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (by ring)
  have hh := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (h a) (K.nn a)
  rw [K.squared,← sum_mul,K.total,one_mul] at hh
  linarith only [hh]

theorem drift_add (x y : E) : K.drift (x + y) = K.drift x + K.drift y := by
  unfold drift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_add,← smul_add,add_sub_add_comm]

theorem drift_smul (c : ℝ) (x : E) : K.drift (c • x) = c • K.drift x := by
  unfold drift
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,← smul_sub,smul_comm]

theorem descent (x : E) : K.energy (K.step x) ≤ K.energy x - ‖K.drift x‖^2/2 := by
  have h := K.upper (K.drift x)
  unfold energy at *
  unfold step
  rw [K.drift_add,K.drift_smul,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    K.symmetric x (K.drift x),real_inner_self_eq_norm_sq]
  linarith only [h]

end Kernel
end
end Walk

end

section

namespace Walk.Kernel
open Real
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Kernel A E)

theorem slow {T : ℕ} (ht : 0 < T) (v : E) (hv : ‖v‖ = 1)
    (hl : 2 * exp (-(T:ℝ)/2) < K.energy (K.step^[T^40] v)) :
    ∃ x, 0 < K.energy x ∧ ‖K.drift x‖^2 * (T:ℝ)^39 ≤ K.energy x := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  let c := (2*(T:ℝ)^39)⁻¹
  by_contra! hf
  have bound (x : E) : K.energy (K.step x) ≤ K.energy x * exp (-c) := by
    have hs : K.energy x ≤ ‖K.drift x‖^2 * (T:ℝ)^39 := by
      rcases (K.nonneg x).eq_or_lt with h|h
      · rw [← h]
        positivity
      · exact (hf x h).le
    have hd : K.energy x * c ≤ ‖K.drift x‖^2 / 2 := by
      unfold c
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith only [hs]
    refine (K.descent x).trans ?_
    linarith only [hd,mul_le_mul_of_nonneg_left (add_one_le_exp (-c)) (K.nonneg x)]
  have total (j : ℕ) : K.energy (K.step^[j] v) ≤ 2*exp (j*(-c)) := by
    induction j with
    | zero => simpa [hv] using K.upper v
    | succ j ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc]
      exact (bound _).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
  have he : (↑(T^40 : ℕ):ℝ)*(-c) = -(T:ℝ)/2 := by
    unfold c
    rw [Nat.cast_pow]
    field_simp
  have hu := total (T^40)
  rw [he] at hu
  exact hl.not_ge hu

end Walk.Kernel

end

section

namespace Walk
open Finset Equiv WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Space (V : Type*) [Fintype V] [DecidableEq V] := EuclideanSpace ℝ (Perm V)

def regular (g : Perm V) : Space V ≃ₗᵢ[ℝ] Space V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)

lemma regular_apply (g : Perm V) (v : Space V) (x : Perm V) :
    regular g v x = v (g⁻¹*x) := rfl

lemma regular_mul (g h : Perm V) (v : Space V) :
    regular (g*h) v = regular g (regular h v) := by
  ext x
  simp only [regular_apply,mul_inv_rev,mul_assoc]

lemma regular_inv (g : Perm V) : regular g⁻¹ = (regular g).symm := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (regular g).injective
  rw [← regular_mul,mul_inv_cancel,(regular g).apply_symm_apply]
  ext x
  simp [regular_apply]

variable {S : Finset (Perm V)}

def reverse (hs : ∀ g ∈ S, g⁻¹ ∈ S) : S ≃ S where
  toFun g := ⟨g.val⁻¹,hs g.val g.property⟩
  invFun g := ⟨g.val⁻¹,hs g.val g.property⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

def simple (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card) :
    Kernel S (Space V) where
  w _ := (S.card:ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Nat.ne_of_gt hp]
  rot a := regular a.val
  rev := reverse hs
  back g := regular_inv g.val
  even _ := rfl

variable (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)

lemma step_apply (v : Space V) (x : Perm V) :
    (simple hs hp).step v x =
      v x + (1/2:ℝ) * ∑ a : S, (S.card:ℝ)⁻¹ * (v (a.val⁻¹*x) - v x) := by
  let L : Space V →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) x
  change L ((simple hs hp).step v) = _
  rw [Kernel.step,map_add,map_smul,Kernel.drift,map_sum]
  simp only [map_smul,map_sub]
  rfl

lemma step_mass (v : Space V) :
    ∑ x, (simple hs hp).step v x = ∑ x, v x := by
  simp only [step_apply]
  rw [sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun x (a : S) => (S.card:ℝ)⁻¹ * (v (a.val⁻¹*x) - v x))]
  have h (a : S) : ∑ x, (S.card:ℝ)⁻¹ * (v (a.val⁻¹*x) - v x) = 0 := by
    have he : ∑ x, v (a.val⁻¹*x) = ∑ x, v x := Equiv.sum_comp (Equiv.mulLeft a.val⁻¹) v
    rw [← mul_sum,sum_sub_distrib,he,sub_self,mul_zero]
  simp [h]

def density (j : ℕ) : Space V :=
  ((simple hs hp).step)^[j] (PiLp.single 2 1 1)

theorem density_mass (j : ℕ) : ∑ x, density hs hp j x = 1 := by
  induction j with
  | zero => simp [density,PiLp.single_apply]
  | succ j ih =>
    unfold density
    rw [Function.iterate_succ_apply',step_mass]
    exact ih

lemma letter_mem {a : Perm V} (ha : a ∈ S) : a ∈ ball S 1 := by
  exact mem_ball.mpr ⟨[a],by simp [ha]⟩

theorem density_zero (j : ℕ) (x : Perm V) (hx : x ∉ ball S j) :
    density hs hp j x = 0 := by
  induction j generalizing x with
  | zero =>
    have h : x ≠ 1 := fun h => hx (h.symm ▸ one_mem S 0)
    simp [density,h]
  | succ j ih =>
    have hz := ih x fun h => hx (ball_mono (Nat.le_succ _) h)
    have ha (a : S) : density hs hp j (a.val⁻¹*x) = 0 := by
      apply ih
      intro h
      have hh := WordBall.mul_mem (letter_mem a.property) h
      rw [mul_inv_cancel_left,add_comm] at hh
      exact hx hh
    have he : density hs hp (j+1) = (simple hs hp).step (density hs hp j) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,step_apply]
    simp [hz,ha]

end
end Walk

end

section

namespace Walk
open Finset Equiv WordBall Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)

theorem letter_square (v : Space V) (a : S) :
    ‖regular a.val v - v‖^2 ≤ 2*S.card*(simple hs hp).energy v := by
  let K := simple hs hp
  have hh := single_le_sum (f := fun g => K.w g * ‖K.rot g v - v‖^2)
    (fun g _ => mul_nonneg (K.nn g) (sq_nonneg _)) (mem_univ a)
  rw [K.squared] at hh
  have h : (0:ℝ) < S.card := by exact_mod_cast hp
  change (S.card:ℝ)⁻¹ * ‖regular a.val v - v‖^2 ≤ _ at hh
  rw [inv_mul_le_iff₀ h] at hh
  exact hh.trans_eq (by unfold K; ring)

theorem regular_subadd (v : Space V) (x y : Perm V) :
    ‖regular (x*y) v - v‖ ≤ ‖regular x v - v‖ + ‖regular y v - v‖ := by
  rw [regular_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (regular x v) _).trans ?_
  rw [← map_sub,(regular x).norm_map]

theorem mass_lower (v : Space V) (hm : ∑ x, v x = 1)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hz : ∀ x, v x ≠ 0 → x ∈ alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (h0 : v y = 0) :
    1 ≤ ((Fintype.card V).factorial:ℝ)^4 * 2 * S.card * (simple hs hp).energy v := by
  let B := √(2*S.card*(simple hs hp).energy v)
  have hB : B^2 = 2*S.card*(simple hs hp).energy v :=
    sq_sqrt (mul_nonneg (by positivity) ((simple hs hp).nonneg _))
  have hb : 0 ≤ B := sqrt_nonneg _
  have h1 : ‖regular (1 : Perm V) v - v‖ = 0 := by
    have h : regular 1 v = v := by ext; simp [regular_apply]
    rw [h,sub_self,norm_zero]
  have ha (x : Perm V) (hx : x ∈ S) : ‖regular x v - v‖ ≤ B := by
    have h := letter_square hs hp v ⟨x,hx⟩
    exact le_of_sq_le_sq ((show ‖regular x v - v‖^2 ≤ _ from h).trans_eq hB.symm) hb
  have hx (x : Perm V) : v x ≤ (Fintype.card V).factorial * B := by
    by_cases h : v x = 0
    · rw [h]
      positivity
    have hxy : x*y⁻¹ ∈ alternatingGroup V :=
      (alternatingGroup V).mul_mem (hz _ h) ((alternatingGroup V).inv_mem hy)
    have hu := word_bound (fun g => ‖regular g v - v‖) hb h1 (regular_subadd v)
      ha (short hs hg hxy)
    have hh := (PiLp.norm_apply_le (regular (x*y⁻¹) v - v) x).trans hu
    change ‖regular (x*y⁻¹) v x - v x‖ ≤ _ at hh
    rw [regular_apply,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,
      h0,zero_sub,norm_neg,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hu := sum_le_sum (s := univ) fun x _ => hx x
  rw [hm,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] at hu
  have hh := pow_le_pow_left₀ zero_le_one hu 2
  rw [one_pow,mul_pow,mul_pow,hB] at hh
  exact hh.trans_eq (by ring)

theorem lower {T : ℕ} (hn : 2 ≤ Fintype.card V) (ht : (Fintype.card V)^10 ≤ T)
    (hc : S.card ≤ (Fintype.card V)^3)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (hy' : y ∉ ball S (T^40)) :
    2*exp (-(T:ℝ)/2) < (simple hs hp).energy (density hs hp (T^40)) := by
  have hz (x : Perm V) (hx : density hs hp (T^40) x ≠ 0) : x ∈ alternatingGroup V := by
    exact in_group (r := T^40) hg (by by_contra h; exact hx (density_zero hs hp _ x h))
  have h := mass_lower hs hp _ (density_mass hs hp (T^40)) hg hz y hy (density_zero hs hp _ _ hy')
  exact lt_of_mul_lt_mul_left ((factorial_budget hn ht hc).trans_le h) (by positivity)

end
end Walk

end

end BabaiDiameter
