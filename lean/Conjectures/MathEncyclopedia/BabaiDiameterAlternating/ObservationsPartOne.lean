import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Rotation
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Cycles
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.PrefixMixing
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Ring.Fin
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.OrderAndGeneration
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.SmallBalls
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.InitialSteps

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Observations.lean.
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

namespace Hexagon
open Real
variable {P r t L k : ℕ} {u : ℝ}

set_option maxRecDepth 8192 in
theorem double_room (hp : (2:ℝ) ≤ P) (ht : t < r) :
    room P k r + room P k r ≤ room P k t := by
  have h₀ : 0 < (P:ℝ) := by linarith only [hp]
  unfold room
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show t+1 ≤ r from ht)
  rw [pow_succ] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h₀.le k)]

set_option maxRecDepth 8192 in
theorem word_errors (hp : (2:ℝ) ≤ P) (hr : (2:ℝ)^r ≤ (P:ℝ)^2)
    (hu : u ≤ (P:ℝ)) (hl : L ≤ P^102) :
    (L:ℝ)^2*(1/(P:ℝ)^1200)^2 ≤ room P 1850 r ∧
    (L:ℝ)^2*(1/(P:ℝ)^1200)*u ≤ room P 800 r := by
  have hp' : (1:ℝ) ≤ P := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le hp'
  have hl' : (L:ℝ) ≤ (P:ℝ)^102 := by exact_mod_cast hl
  have he : (L:ℝ)^2 ≤ (P:ℝ)^204 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2).trans_eq (by rw [← pow_mul])
  have h (k : ℕ) : 1/(P:ℝ)^(k+2) ≤ room P k r := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  constructor
  · refine le_trans ?_ (h 1850)
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hp' (by decide)
  · refine le_trans ?_ (h 800)
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hb := (mul_le_mul_of_nonneg_left hu (sq_nonneg (L:ℝ))).trans
      (mul_le_mul_of_nonneg_right he h₀.le)
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ hp' (by decide)

set_option maxRecDepth 8192 in
theorem repeat_cost {n m : ℕ} (hn : n ≤ P) (hm : m ≤ n^2) (hl : L ≤ (P^10)^10) :
    L*m ≤ P^102 := by
  refine (Nat.mul_le_mul hl (hm.trans (Nat.pow_le_pow_left hn _))).trans_eq ?_
  rw [← pow_mul,← pow_add]

end Hexagon

end

section

namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma center_cost (G K : Kernel V) (hz : ∀ x p, ∑ z, G x p z = 0) :
    frob G (center K) ≤ frob G K := by
  refine sum_le_sum fun p _ => sum_le_sum fun x _ => ?_
  have ht := center_contraction K x p (G x p) (hz x p)
  have hs (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
  exact le_trans (sum_congr rfl (fun z _ => hs (G x p z) (center K x p z))).le
    (ht.trans_eq (sum_congr rfl (fun z _ => hs _ _)))

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma center_op (K : Kernel V) (h : Operator K θ) (ht : 0 ≤ θ) :
    Operator (center K) θ := by
  intro u
  let v (x z : V) := u x z - Observe.mean (u x)
  have hs : ∑ x, ∑ z, v x z ^ 2 ≤ ∑ x, ∑ z, u x z ^ 2 :=
    sum_le_sum fun x _ => center_squares (fun y _ => u y) x (fun _ => x)
  have he (x : V) (p : Test V) :
      (∑ z, u x z * center K x p z) = ∑ z, v x z * K x p z := by
    simp only [center,v,Observe.mean,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum]
    ring
  simp_rw [he]
  exact (h v).trans (mul_le_mul_of_nonneg_left hs (by positivity))

set_option maxRecDepth 8192 in
lemma model_op (a b : ℝ) (u : V → V → ℝ) :
    ∑ i, ∑ j, act (model a b) u i j ^ 2 ≤
      2*(a^2+b^2)*(∑ i, ∑ j, u i j ^ 2) := by
  have he (i j : V) :
      act (model a b) u i j ^ 2 ≤ 2*a^2*u i j^2 + 2*b^2*u j i^2 := by
    rw [act_model]
    linarith only [sq_nonneg (a*u i j-b*u j i)]
  have h := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f:=fun i j => u j i^2)] at h
  exact h.trans_eq (by ring)

end
end Hexagon.Factor

end

section

namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] {a b θ : ℝ}

abbrev Pairs (V : Type) := Rows (V × V)
abbrev Triples (V : Type) := Rows (Test V)

set_option maxRecDepth 8192 in
def column (G : Kernel V) (s : V × V) (p : Test V) := G s.1 p s.2
set_option maxRecDepth 8192 in
def op (G : Kernel V) := asMap (column G)
set_option maxRecDepth 8192 in
def readOp (T : Pairs V →ₗ[ℝ] Triples V) : Kernel V :=
  fun x p z => entries T (x,z) p
set_option maxRecDepth 8192 in
def square (H : PairOp V) := asMap (fun s t : V × V => H t.1 t.2 s.1 s.2)
set_option maxRecDepth 8192 in
def readSq (T : Pairs V →ₗ[ℝ] Pairs V) : PairOp V :=
  fun i j x z => entries T (x,z) (i,j)
set_option maxRecDepth 8192 in
def root (G : Kernel V) := readSq (make (op G)).H
set_option maxRecDepth 8192 in
def vec (u : V → V → ℝ) : Pairs V :=
  WithLp.toLp 2 (fun s : V × V => u s.1 s.2)

set_option maxRecDepth 8192 in
lemma op_read (T : Pairs V →ₗ[ℝ] Triples V) : op (readOp T) = T := map_entries T

set_option maxRecDepth 8192 in
lemma square_read (T : Pairs V →ₗ[ℝ] Pairs V) : square (readSq T) = T := map_entries T

set_option maxRecDepth 8192 in
lemma op_sq (G : Kernel V) (u : V → V → ℝ) :
    ‖op G (vec u)‖^2 = ∑ p, (∑ x, ∑ z, u x z*G x p z)^2 := by
  rw [rows_sq]
  refine sum_congr rfl fun p _ => ?_
  rw [op,as_apply,Fintype.sum_prod_type]
  rfl

set_option maxRecDepth 8192 in
lemma square_sq (H : PairOp V) (u : V → V → ℝ) :
    ‖square H (vec u)‖^2 = ∑ i, ∑ j, act H u i j ^ 2 := by
  rw [rows_sq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [square,as_apply,Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_comm _ _

set_option maxRecDepth 8192 in
lemma root_rep (G : Kernel V) : Represents G (root G) := by
  intro u
  rw [← square_sq,← op_sq,root,square_read]
  exact (make (op G)).represent _

set_option maxRecDepth 8192 in
lemma op_distance (G K : Kernel V) :
    mass (unitVec (V × V)) (op G - op K) = frob G K := by
  rw [distance,sum_comm]
  simp only [op,entries_map,column,frob,Fintype.sum_prod_type]

set_option maxRecDepth 8192 in
lemma sq_distance (A B : PairOp V) :
    mass (unitVec (V × V)) (square A - square B) =
       ∑ i, ∑ j, ∑ x, ∑ z, (A i j x z - B i j x z)^2 := by
  rw [distance,sum_comm]
  simp only [square,entries_map,Fintype.sum_prod_type]

set_option maxRecDepth 8192 in
lemma root_error [DecidableEq V] (G : Kernel V) (a b : ℝ) :
    mass (unitVec (V × V)) ((make (op G)).H - square (model a b)) = defect (root G) a b := by
  have h := sq_distance (root G) (model a b)
  rw [root,square_read] at h
  exact h

end
end Hexagon.Factor

end

section

namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}

set_option maxRecDepth 8192 in
def candidate (G : Kernel V) (a b : ℝ) :=
  readOp ((make (op G)).lift.comp (square (model a b)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem candidate_cost (G : Kernel V) (a b : ℝ) :
    frob G (candidate G a b) ≤ defect (root G) a b := by
  rw [← op_distance,candidate,op_read,← root_error]
  exact approximation _ _ _

set_option maxRecDepth 8192 in
theorem candidate_size (G : Kernel V) (a b : ℝ)
    (h : a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ) :
    Operator (candidate G a b) θ := by
  intro u
  rw [← op_sq,candidate,op_read,LinearMap.comp_apply]
  refine ((make (op G)).contract _).trans ?_
  rw [square_sq]
  refine (model_op a b u).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith only [h]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {r : ℕ} {ν : Law.Prob V}
set_option maxRecDepth 8192 in
theorem matrix_input (G : (Fin r → V) → Kernel V)
    (ht : 0 ≤ θ)
    (hg : ∀ Y x p z, |G Y x p z| ≤ 1)
    (hs : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ)
    (hz : ∀ Y x p, ∑ z, G Y x p z = 0)
    (hm : (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => frob (G X) (Observe.pull (G (g ∘ X)) g))) ≤
      (Fintype.card V:ℝ)^5*θ/10^27)
    (hl : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (hu : a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (root (G X)) a b) ≤
      (Fintype.card V:ℝ)^5*θ/10^27) :
    MatrixInput ν θ a b G (fun Y => center (candidate (G Y) a b))
      (fun X => root (G X)) := by
  refine ⟨hg,hs,fun _ => sum_center _,fun Y =>
    center_op _ (candidate_size _ _ _ hu) ht,?_,hm,fun _ => root_rep _,hl,he⟩
  refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_) he
  · exact (center_cost _ _ (hz _)).trans (candidate_cost _ _ _)
  · unfold prefixWeight
    positivity

end
end Hexagon.Factor

end

section

namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [DecidableEq V] {r : ℕ}

set_option maxRecDepth 8192 in
lemma fresh_mark {X : Tuple V r} {i j x z : V}
    (hx : x ∉ Set.range X) (hne : x ≠ z) (hm : x ∈ fringe X i j z) :
    x = i ∨ x = j := by
  simp only [fringe,mem_insert,mem_map,mem_univ,true_and] at hm
  rcases hm with e|e|e|e
  · exact (hne e).elim
  · exact Or.inl e
  · exact Or.inr e
  · exact (hx e).elim

set_option maxRecDepth 8192 in
lemma fresh_case {X : Tuple V r} {i j x z : V}
    (hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X)
    (h₁ : ¬ (i = x ∧ j = z)) (h₂ : ¬ (i = z ∧ j = x)) :
    z ∉ fringe X i j x ∨ x ∉ fringe X i j z := by
  by_contra! h
  rcases fresh_mark hx.2.1 hx.1 h.2 with he|he <;>
    rcases fresh_mark hx.2.2 hx.1.symm h.1 with hf|hf
  · exact hx.1 (he.trans hf.symm)
  · exact h₁ ⟨he.symm,hf.symm⟩
  · exact h₂ ⟨hf.symm,he.symm⟩
  · exact hx.1 (he.trans hf.symm)

set_option maxRecDepth 8192 in
lemma entries_le {f : Tuple V r → PairOp V} {a b : ℝ}
    (hd : ∀ (X : Tuple V r) (i j : V), i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b)
    (X : Tuple V r) (H : PairOp V) (i j x z : V) :
    (H i j x z - model a b i j x z)^2 ≤
      (H i j x z - f X i j x z)^2 +
      (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) +
      (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) +
      2*(if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else H i j x z ^ 2) +
      2*(if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else model a b i j x z ^ 2) := by
  have h₁ : 0 ≤ (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₂ : 0 ≤ (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₃ := sq_nonneg (H i j x z - f X i j x z)
  by_cases hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X
  · simp only [ite_eq_left hx,mul_zero,add_zero]
    by_cases hs : i = x ∧ j = z
    · obtain ⟨hs₁,hs₂⟩ := hs
      subst x z
      have hm : model a b i j i j = f X i j i j := by simp [model,hx.1,(hd X i j hx).1]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    by_cases ht : i = z ∧ j = x
    · obtain ⟨ht₁,ht₂⟩ := ht
      subst x z
      have hh := (hd X i j ⟨hx.1.symm,hx.2.2,hx.2.1⟩).2
      have hm : model a b i j j i = f X i j j i := by simp [model,hx.1.symm,hh]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    have hm : model a b i j x z = 0 := by simp only [model,hs,ht,↓reduceIte,add_zero]
    rw [hm,sub_zero]
    rcases fresh_case hx hs ht with hz|hz
    · rw [ite_eq_right hz]
      linarith only [h₂,h₃]
    · rw [ite_eq_right hz]
      linarith only [h₁,h₃]
  simp only [hx,↓reduceIte]
  linarith only [h₁,h₂,h₃,sq_nonneg (H i j x z + model a b i j x z)]

end
end Hexagon.Variance

end

section

namespace Hexagon.Variance
open Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} {r : ℕ} {f : Tuple V r → PairOp V}

set_option maxRecDepth 8192 in
def marked (X : Tuple V r) (i j : V)
    (h : i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X) : (Fin r ⊕ Bool) ↪ V where
  toFun := Sum.elim X (fun b => if b then i else j)
  inj' := by
    rintro (a|u) (b|v) e
    · exact congrArg Sum.inl (X.injective e)
    · cases v
      · exact (h.2.2 ⟨a,e⟩).elim
      · exact (h.2.1 ⟨a,e⟩).elim
    · cases u
      · exact (h.2.2 ⟨b,e.symm⟩).elim
      · exact (h.2.1 ⟨b,e.symm⟩).elim
    · cases u <;> cases v
      · rfl
      · exact (h.1 e.symm).elim
      · exact (h.1 e).elim
      · rfl

set_option maxRecDepth 8192 in
theorem invariant.diagonals [Fintype V] (h : invariant f) :
    ∃ a b : ℝ, ∀ (X : Tuple V r) (i j : V),
      i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b := by
  by_cases hex : ∃ (Y : Tuple V r) (u v : V),
      u ≠ v ∧ u ∉ Set.range Y ∧ v ∉ Set.range Y
  · obtain ⟨Y,u,v,hy⟩ := hex
    refine ⟨f Y u v u v, f Y u v v u, fun X i j hx => ?_⟩
    obtain ⟨g,hg⟩ := ExtendTuples.extend (marked Y u v hy) (marked X i j hx)
    have hX : onTuple r g Y = X := Function.Embedding.ext fun t => hg (.inl t)
    have hi : g u = i := hg (.inr true)
    have hj : g v = j := hg (.inr false)
    simpa only [hX,hi,hj] using And.intro (h g Y u v u v) (h g Y u v v u)
  exact ⟨0,0,fun X i j hi => (hex ⟨X,i,j,hi⟩).elim⟩

variable [DecidableEq V]

set_option maxRecDepth 8192 in
theorem invariant.fringe_pair (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ a b : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = a ∧ f X i j z x = b := by
  by_cases hex : ∃ y, y ∉ fringe X i j x
  · obtain ⟨y,hy⟩ := hex
    refine ⟨f X i j x y, f X i j y x, fun z hz => ?_⟩
    let g := swap y z
    have hg (a : V) (ha : a ∈ fringe X i j x) : g a = a :=
      swap_apply_of_ne_of_ne (fun e => hy (e ▸ ha)) (fun e => hz (e ▸ ha))
    have hX : onTuple r g X = X := by
      refine Function.Embedding.ext fun t => hg (X t) ?_
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr
        ⟨t,mem_univ _,rfl⟩)))
    have hi := hg i (by simp [fringe])
    have hj := hg j (by simp [fringe])
    have hx := hg x (by simp [fringe])
    have hyz : g y = z := swap_apply_left _ _
    simpa only [hX,hi,hj,hx,hyz] using And.intro (h g X i j x y) (h g X i j y x)
  exact ⟨0,0,fun z hz => (hex ⟨z,hz⟩).elim⟩

set_option maxRecDepth 8192 in
theorem invariant.fringe_right (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = c := by
  obtain ⟨a,_,ha⟩ := h.fringe_pair X i j x
  exact ⟨a,fun z hz => (ha z hz).1⟩

set_option maxRecDepth 8192 in
theorem invariant.fringe_left (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j z x = c := by
  obtain ⟨_,b,hb⟩ := h.fringe_pair X i j x
  exact ⟨b,fun z hz => (hb z hz).2⟩

end
end Hexagon.Variance

end

section

namespace Hexagon
open RotationWord Module

set_option maxRecDepth 8192 in
def Geometry : Prop :=
  ∀ {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (_hp : 100 ≤ P) (_hn : 2 ≤ n) (_hnp : n ≤ P)
    (_hr : finrank ℝ E ≤ P) (_hj : ∀ a, ‖A.step a‖ ≤ (P:ℝ))
    (_hP : A.PowerBound ((P^4)^10) n (error (P^4)))
    (_hR : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
      gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
      gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ 1/(P:ℝ)^1700)
    (w : List J) (_hw : w.length ≤ 2*P) (_hlo : cutoff n ≤ gap (A.rot w) 1)
    (_hhi : gap (A.rot w) 1 ≤ 1/10) {m : ℕ} (_hm : 1 ≤ m) (_hm' : m ≤ n^2)
    (_hpw : gap (A.rot w ^ m) 1 ≤ 1/(P:ℝ)^1700),
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16

end Hexagon

end

section

namespace Hexagon.Induct
open Real WordBall Equiv Sixteen Diameter
noncomputable section

structure Frame {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)
  logs : 100000 ≤ log (log (Fintype.card V))

set_option maxRecDepth 8192 in
def base (n : ℕ) := ⌈(100/alpha)*log n⌉₊
set_option maxRecDepth 8192 in
def mark (n : ℕ) := ⌈log n^4⌉₊

set_option maxRecDepth 8192 in
def Initial (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + B*log n ∧
        (Small S W ∨ Sixteen.Ready S W (base n))

set_option maxRecDepth 8192 in
def First (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → H*log n ≤ exponent S W → Sixteen.Ready S W (base n) →
      ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + B*log n ∧
        (Small S R ∨ 4*(mark n:ℝ) ≤ exponent S R ∨ Child S R H (19*log (log n)))

set_option maxRecDepth 8192 in
def Prefix (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → Last.PrefixInput S W (1/log (log n)) c

set_option maxRecDepth 8192 in
def Recurse (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H*log Y.card ≤ exponent P 1 →
    Covers P ⌊budget Y.card C⌋₊

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R W : ℕ} {A B C H : ℝ}

set_option maxRecDepth 8192 in
theorem Frame.nine_le (h : Frame S) : 9 ≤ Fintype.card V :=
  le_trans (by decide) h.degree

set_option maxRecDepth 8192 in
theorem Frame.pos (h : Frame S) : 0 < log (Fintype.card V) := by
  linarith only [h.large]

set_option maxRecDepth 8192 in
theorem Recurse.specialize (ih : Recurse V H C) : Middle.Induction V H C :=
  fun Y P hy hlt _ _ => ih Y P hy hlt

end
end Hexagon.Induct

end

section

namespace Hexagon.Middle
open Equiv Finset Real WordBall LowDegree

set_option maxRecDepth 8192 in
theorem many_lengths {n m : ℕ} (hL : 100000000 ≤ log n)
    (hm : m = ⌈10*log n⌉₊) :
    n < Nat.lcmUpto m ∧ m^2 ≤ ⌈log n^4⌉₊ := by
  have hp : 0 < log n := by linarith only [hL]
  have hl : 10*log n ≤ (m:ℝ) := hm.symm ▸ Nat.le_ceil _
  constructor
  · have hn : (0:ℝ) < n := Nat.cast_pos.mpr
      ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hL))
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((m:ℝ)+1)/4)
    rw [log_div (by positivity) (by norm_num)] at hlog
    have hg := Chebyshev.psi_ge m
    rw [Chebyshev.psi_eq_log_lcmUpto] at hg
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply (log_lt_log_iff hn (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))).mp
    linarith only [hl,hL,hg,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]
  · have hs : (m:ℝ) ≤ (log n)^2 := by
      rw [hm]
      have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * log n by positivity)
      nlinarith only [h,hL]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
      ((show ((log n)^2)^2 = log n^4 by ring).le.trans (Nat.le_ceil _))

abbrev Blocks (m : ℕ) := Σ i : Fin m, Fin (i.val+1)

set_option maxRecDepth 8192 in
theorem blocks_fit (m : ℕ) : Fintype.card (Blocks m) ≤ m^2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin m, m := sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact i.isLt
    _ = m^2 := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]

variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W D m : ℕ}

omit [Fintype V] [DecidableEq V] in
open Fin.NatCast in
set_option maxRecDepth 8192 in
theorem forced_order (e : Blocks m ↪ V) (g : Perm V)
    (hg : ∀ (i : Fin m) (j : Fin (i.val+1)), g (e ⟨i,j⟩) = e ⟨i,j+1⟩) :
    Nat.lcmUpto m ∣ orderOf g := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  let i : Fin m := ⟨d-1, by omega⟩
  have h (k : ℕ) : (g^k) (e ⟨i,0⟩) = e ⟨i,(Nat.cast k:Fin (i.val+1))⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : (Nat.cast k : Fin (i.val + 1)) + 1 = Nat.cast (k+1) := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast,Fin.val_one',← Nat.add_mod]
      rw [pow_succ',Perm.mul_apply,ih,hg,hsucc]
  have hp := h (orderOf g)
  rw [pow_orderOf_eq_one,Perm.one_apply] at hp
  have ht : (Nat.cast (orderOf g) : Fin (i.val+1)) = 0 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hp.symm)).2
  have ha := Fin.natCast_eq_zero.mp ht
  rwa [show i.val+1 = d by unfold i; simp; omega] at ha

end Hexagon.Middle

end

section

namespace Hexagon.Anchor
open Equiv Real LowDegree Law WordBall Induct
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}

set_option maxRecDepth 8192 in
def width (n : ℕ) := ⌈10*log n⌉₊
set_option maxRecDepth 8192 in
def error (n : ℕ) := exp (-1000*(log n)^2)

set_option maxRecDepth 8192 in
def fixes (P : Tuple V i) (g : Perm V) : Prop := ∀ j, g (P j) = P j

set_option maxRecDepth 8192 in
def localOn (U : Finset V) (f : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ x ∈ U, g x = h x) → f g = f h

structure Witness (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) where
  κ : Prob V
  ρ : Prob V
  d : ℕ
  many : 51*Fintype.card V < 100*d
  supported : κ.Supported S (4*R)
  fixed : ∀ g, κ.w g ≠ 0 → fixes P g ∧ g.support.card = d
  model : ∀ g, ρ.w g ≠ 0 → fixes P g ∧ g.support.card = d
  symm : ∀ t, fixes P t → ∀ g, ρ.w (t*g*t⁻¹) = ρ.w g
  approx : ∀ U : Finset V, U.card ≤ width (Fintype.card V) →
    ∀ f : Perm V → ℝ, localOn U f → (∀ g, |f g| ≤ 1) →
      |κ.E f - ρ.E f| ≤ error (Fintype.card V)

set_option maxRecDepth 8192 in
def law (S : Finset (Perm V)) (R i : ℕ) : Prop :=
  ∃ G : Finset (Tuple V i),
    ((Finset.univ \ G).card:ℝ) ≤ error (Fintype.card V)*Fintype.card (Tuple V i) ∧
      ∀ P ∈ G, Nonempty (Witness S R P)

set_option maxRecDepth 8192 in
def LemmaSeven : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → Middle.target n ≤ exponent S R →
      Sixteen.Ready S R (mark n) → ¬ Small S (12*R) →
      ∀ i : ℕ, (i:ℝ) ≤ (1-(log (exponent S R)/log n)/100000000/4)*exponent S R →
      law S R i

end
end Hexagon.Anchor

end

section

namespace Hexagon.Induct
open Equiv Finset Real WordBall BoundaryDecay Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ}

set_option maxRecDepth 8192 in
theorem mark_bounds (h : Frame S) :
    let n := Fintype.card V
    let L := log n
    L ≤ (base n:ℝ) ∧ base n ≤ mark n ∧ mark n ≤ n ∧
      (mark n:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) ∧
      (mark n:ℝ) ≤ Middle.target n ∧ log (mark n) ≤ 10*log L := by
  intro n L
  have hl : 100000000 ≤ L := h.large
  have hl' : 1 ≤ L := by linarith only [hl]
  have ha : 100000 ≤ log L := h.logs
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : (base n:ℝ) ≤ L^3 := (Sixteen.start_degree n hl ha).2.2.1
  have hm : L^4 ≤ (mark n:ℝ) := Nat.le_ceil _
  have hs : (mark n:ℝ) ≤ L^5 := by
    have hu : 4*(mark n:ℝ) ≤ 5*L^4 := (Sixteen.threshold n hl).1
    rw [pow_succ L 4]
    linarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ L^4 by positivity),hm,
      show 0 ≤ L^4 by positivity]
  have hL : L ≤ (base n:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold L
    norm_num [alpha,eta]
    linarith only [h.pos]
  have hM : base n ≤ mark n := Nat.cast_le.mp
    (hb.trans ((pow_le_pow_right₀ hl' (by decide : 3 ≤ 4)).trans hm))
  have hp := (zero_lt_one.trans_le hl').trans_le (hL.trans (Nat.cast_le.mpr hM))
  have hc : (mark n:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) := by
    have hbound := (Sixteen.threshold n hl).1.trans (Sixteen.threshold n hl).2.1
    exact (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans
      (hbound.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have ht := log_le_log hp hs
  rw [log_pow,Nat.cast_ofNat] at ht
  refine ⟨hL,hM,Nat.cast_le.mp (hc.trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _))),hc,?_,by linarith only [ht,ha]⟩
  change (mark n:ℝ) ≤ exp (L/log L)
  rw [← log_le_iff_le_exp hp,le_div_iff₀ (by linarith only [ha] : 0 < log L)]
  have hh : 5*(log L)^2 ≤ L := by
    have hu := log_le_sub_one_of_pos (by positivity : 0 < √L/10)
    rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)] at hu
    have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
    have hh : 3*log L ≤ √L := by linarith only [hu,h10,ha]
    have hn := pow_le_pow_left₀ (by linarith only [ha]) hh 2
    rw [sq_sqrt (by positivity)] at hn
    linarith only [hn,sq_nonneg (log L)]
  linarith only [hh,mul_le_mul_of_nonneg_right ht (by linarith only [ha] : 0 ≤ log L)]

end Hexagon.Induct

end

section

namespace Hexagon.Seed
open Finset Equiv Real WordBall LowDegree BoundaryDecay Twelve
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    {S : Finset (Perm V)} {U W j : ℕ} {F : ℝ}

set_option maxRecDepth 8192 in
theorem separate (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hf : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hu : 0 ≤ F) (hc : (Fintype.card ι:ℝ)^2 * F < Fintype.card V)
    (g : ι → Perm V) (hg : ∀ a, g a ∈ ball S W) (hi : Function.Injective g) :
    ∃ z : V, Function.Injective fun a => g a z := by
  classical
  let bad (p : ι × ι) := if p.1 = p.2 then (∅ : Finset V) else fixed ((g p.2)⁻¹ * g p.1)
  have hh (p : ι × ι) : ((bad p).card:ℝ) ≤ F := by
    unfold bad
    split
    · simpa using hu
    · rename_i hne
      exact hf _ (quotient_mem hs (hg p.1) (hg p.2)) (fun h => hne (hi (inv_mul_eq_one.mp h).symm))
  have hsmall : (univ.biUnion bad).card < Fintype.card V := by
    refine Nat.cast_lt (α:=ℝ) |>.mp (lt_of_le_of_lt ?_ hc)
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum fun p _ => hh p).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq])
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion bad).card < (univ : Finset V).card by simpa using hsmall)
  refine ⟨z,fun a b he => ?_⟩
  by_contra hne
  apply hz
  refine mem_biUnion.mpr ⟨(a,b),mem_univ _,?_⟩
  simp only [bad,hne,↓reduceIte]
  exact mem_filter.mpr ⟨mem_univ _,(show (g b)⁻¹ (g a z) = z by
    rw [show g a z = g b z from he]; exact (g b).symm_apply_apply _)⟩

set_option maxRecDepth 8192 in
def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (8*U)).filter (fun g => onTuple j g x = x)

set_option maxRecDepth 8192 in
theorem product_count (x : Tuple V j) :
    (Eleven.imagesOf S U x).card * (stab S U x).card ≤ (ball S (10*U)).card := by
  let Y := Eleven.imagesOf S U x
  have hy (y : ↥Y) : ∃ g ∈ ball S U, onTuple j g x = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S U x) → ↥(ball S (10*U)) :=
    fun a => ⟨g a.1 * a.2.val, ball_mono (by omega : U + 8*U ≤ 10*U)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥(stab S U x)) : onTuple j (f a).val x = a.1.val := by
    change onTuple j (g a.1 * a.2.val) x = _
    rw [onTuple_mul, (mem_filter.mp a.2.property).2, he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ h
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple j t.val x) h).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

set_option maxRecDepth 8192 in
def comm (v h : Equiv.Perm V) := (v*h)⁻¹ * (h*v)

set_option maxRecDepth 8192 in
theorem comm_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (v h : Equiv.Perm V) (hv : v ∈ ball S (2*U)) (hh : h ∈ ball S (2*U))
    (he : ∀ t, v (h (x t)) = h (v (x t))) :
    comm v h ∈ stab S U x := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact ball_mono (by omega : 2*(2*U + 2*U) ≤ 8*U)
      (quotient_mem hs (WordBall.mul_mem hh hv) (WordBall.mul_mem hv hh))
  · have hfix : onTuple j (h*v) x = onTuple j (v*h) x :=
      Function.Embedding.ext fun t => (he t).symm
    rw [comm, onTuple_mul, hfix, ← onTuple_mul, inv_mul_cancel, onTuple_one]

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 8192 in
theorem commute {a b h : Equiv.Perm V} (he : comm a h = comm b h) :
    (b*a⁻¹)*h = h*(b*a⁻¹) := by
  simp only [comm, mul_inv_rev, mul_assoc] at he
  have he' : a⁻¹ * (h*a) = b⁻¹ * (h*b) := mul_left_cancel he
  suffices ((b*a⁻¹)*h)*a = (h*(b*a⁻¹))*a from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [he', mul_inv_cancel_left]

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma comm_prod (d : Perm V) (h : Bool → Perm V) (he : ∀ b, d*h b = h b*d)
    (w : List Bool) : d*(w.map h).prod = (w.map h).prod*d := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,he,mul_assoc,ih,mul_assoc]

set_option maxRecDepth 8192 in
theorem code (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (t : ℕ) (ht : 1 ≤ t) (htj : 2*t ≤ j)
    (hf : ∀ g ∈ ball S (2*(2*U*t)), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hF : 0 ≤ F) (hlo : F < (2:ℝ)^t) (hhi : ((2:ℝ)^t)^2 * F < Fintype.card V) :
    ∃ C : ℕ, 1 ≤ C ∧ (j-2*t).factorial ≤ Fintype.card V * C^25 ∧
      (Fintype.card V).descFactorial j * C ≤ 2*(ball S (10*U)).card := by
  obtain ⟨h,_,v,words,hb,_,hv,hvB,hcomm,hw,hi,_⟩ := seeds hs x hx t ht htj
  let f (a : Fin t → Bool) := ((words a).map h).prod
  have hw' (a) : f a ∈ ball S (2*U*t) :=
    ball_mono (Nat.mul_le_mul_left _ (hw a)) (word_length hb _)
  obtain ⟨z,hz⟩ := separate hs hf hF (by simpa using hhi :
    (Fintype.card (Fin t → Bool):ℝ)^2 * F < Fintype.card V) f hw' hi
  have hc : 1 ≤ (stab S U x).card := card_pos.mpr
    ⟨1,mem_filter.mpr ⟨one_mem _ _,onTuple_one _ _⟩⟩
  refine ⟨(stab S U x).card,hc,?_,?_⟩
  · let enc (a : Perm (Fin (j-2*t))) : V × (Bool → ↥(stab S U x)) :=
      ((v a)⁻¹ z, fun b => ⟨comm (v a) (h b),
        comm_mem hs x _ _ (hvB a) (hb b) (hcomm a b)⟩)
    have hinj : Function.Injective enc := by
      intro a b he
      have he' : (v a)⁻¹ z = (v b)⁻¹ z := congrArg Prod.fst he
      let d := v b * (v a)⁻¹
      have hbase : d z = z := by
        change v b ((v a)⁻¹ z) = z
        rw [he']
        exact (v b).apply_symm_apply _
      have heq (i) : d*h i = h i*d :=
        commute (congrArg Subtype.val (congrFun (congrArg Prod.snd he) i))
      have hball : d ∈ ball S (2*(2*U*t)) := by
        have hl := Nat.le_mul_of_pos_right (2*U) ht
        exact ball_mono (by omega : 2*U+2*U ≤ 2*(2*U*t))
          (WordBall.mul_mem (hvB b) (inv_mem hs (hvB a)))
      have hone : d = 1 := by
        by_contra hdne
        have hh : Fintype.card (Fin t → Bool) ≤ (fixed d).card := by
          refine Fintype.card_le_of_injective
            (fun w => (⟨f w z,mem_filter.mpr ⟨mem_univ _,?_⟩⟩ : ↥(fixed d))) ?_ |>.trans_eq
              (Fintype.card_coe _)
          · change (d*f w) z = f w z
            rw [show d*f w = f w*d from comm_prod d h heq (words w),Perm.mul_apply,hbase]
          · exact fun a b h => hz (congrArg Subtype.val h)
        simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hh
        exact hlo.not_ge ((by exact_mod_cast hh : (2:ℝ)^t ≤ (fixed d).card).trans (hf d hball hdne))
      exact hv (mul_inv_eq_one.mp hone).symm
    have hcard := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Fintype.card_perm,Fintype.card_fin] at hcard
    exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by decide)))
  · rw [WordBall.label_card] at hx
    refine (Nat.mul_le_mul_right _ hx.le).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (product_count x)

end
end Hexagon.Seed

end

section

namespace Hexagon.Anchor
open Equiv LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {s d : ℕ} {δ : ℝ}

set_option maxRecDepth 8192 in
theorem conjugate_size (h g : Perm V) : (h*g*h⁻¹).support.card = g.support.card := by
  have he : (h*g*h⁻¹).support = g.support.map h.toEmbedding := by
    ext x
    rw [Perm.mem_support,mem_map]
    constructor
    · intro hx
      refine ⟨h⁻¹ x,Perm.mem_support.mpr ?_,h.apply_symm_apply x⟩
      intro h'
      apply hx
      rw [Perm.mul_apply,Perm.mul_apply,h']
      exact h.apply_symm_apply x
    · rintro ⟨y,hy,rfl⟩
      change h (g (h⁻¹ (h y))) ≠ h y
      simpa using (Perm.mem_support.mp hy)
  rw [he,card_map]

set_option maxRecDepth 8192 in
def cut (p : Prob V) (d : ℕ) (g : Perm V) := if g.support.card = d then p.w g else 0
set_option maxRecDepth 8192 in
def weight (p : Prob V) (d : ℕ) := ∑ g, cut p d g

set_option maxRecDepth 8192 in
theorem cut_nn (p : Prob V) (d : ℕ) (g : Perm V) : 0 ≤ cut p d g := by
  unfold cut
  split
  · exact p.nonneg g
  exact le_rfl

set_option maxRecDepth 8192 in
theorem choose_weight (p : Prob V) (hn : 1 < Fintype.card V) (hp : p.w 1 ≤ 1/2) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card V ∧ 1/2 ≤ Fintype.card V * weight p d := by
  let n := Fintype.card V
  have ht : ∑ d ∈ range (n+1), weight p d = 1 := by
    unfold weight
    rw [sum_comm]
    refine Eq.trans ?_ p.total
    refine sum_congr rfl fun g _ => ?_
    have hg : g.support.card ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    simp [cut,hg]
  have hz : weight p 0 = p.w 1 := by simp [weight,cut]
  let D := (range (n+1)).erase 0
  have h0 : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  have hc : D.card = n := by unfold D; rw [card_erase_of_mem h0,card_range]; omega
  obtain ⟨d,hd,hm⟩ := D.exists_max_image (weight p)
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_range.mpr (by unfold n; omega)⟩⟩
  have ha : (∑ k ∈ D, weight p k) + weight p 0 = 1 :=
    (sum_erase_add _ _ h0).trans ht
  have hb := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,hc] at hb
  obtain ⟨hd',h⟩ := mem_erase.mp hd
  exact ⟨d,Nat.pos_of_ne_zero hd',Nat.le_of_lt_succ (mem_range.mp h),
    by change 1/2 ≤ (n:ℝ)*weight p d; linarith only [ha,hb,hz,hp]⟩

set_option maxRecDepth 8192 in
def conditioned (p : Prob V) (d : ℕ) (h : 0 < weight p d) : Prob V where
  w g := cut p d g / weight p d
  nonneg g := div_nonneg (cut_nn p d g) h.le
  total := by rw [← sum_div]; exact div_self h.ne'

set_option maxRecDepth 8192 in
theorem conditioned_mem {p : Prob V} {h : 0 < weight p d} {g : Perm V}
    (hg : (conditioned p d h).w g ≠ 0) : p.w g ≠ 0 ∧ g.support.card = d := by
  by_cases he : g.support.card = d
  · exact ⟨fun hz => hg (by simp [conditioned,cut,he,hz]),he⟩
  exact False.elim (hg (by simp [conditioned,cut,he]))

set_option maxRecDepth 8192 in
def entry (p : Prob V) (d : ℕ) (z t : Tuple V s) :=
  ∑ g, if onTuple s g z = t then cut p d g else 0

set_option maxRecDepth 8192 in
theorem entry_le (p : Prob V) (d : ℕ) (z t : Tuple V s) : |entry p d z t| ≤ 1 := by
  have h : 0 ≤ entry p d z t :=
    sum_nonneg fun g _ => by split; exact cut_nn p d g; exact le_rfl
  rw [abs_of_nonneg h]
  refine le_trans ?_ p.total.le
  refine sum_le_sum fun g _ => ?_
  unfold cut
  split_ifs <;> first | exact le_rfl | exact p.nonneg _

set_option maxRecDepth 8192 in
theorem test_lift (hs : s ≤ Fintype.card V) (U : Finset V) (hu : U.card ≤ s)
    (f : Perm V → ℝ) (hf : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
    ∃ (z : Tuple V s) (a : Tuple V s → ℝ), (∀ t, |a t| ≤ 1) ∧
      ∀ g : Perm V, f g = a (onTuple s g z) := by
  classical
  obtain ⟨B,hB,hc⟩ := exists_superset_card_eq hu hs
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)).symm
  let z : Tuple V s := e.toEmbedding.trans (Function.Embedding.subtype _)
  let a (t : Tuple V s) := if h : ∃ g, onTuple s g z = t then f h.choose else 0
  refine ⟨z,a,fun t => ?_,fun g => ?_⟩
  · unfold a
    split
    · exact hb _
    simp
  have hex : ∃ g', onTuple s g' z = onTuple s g z := ⟨g,rfl⟩
  unfold a
  rw [dite_eq_left hex]
  apply hf
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hB hx⟩
  have hh : g (e j).val = hex.choose (e j).val := DFunLike.congr_fun hex.choose_spec.symm j
  rwa [hj] at hh

set_option maxRecDepth 8192 in
theorem test_compare {p q : Prob V} (hs : s ≤ Fintype.card V) (hδ : 0 ≤ δ)
    (he : ∀ z t : Tuple V s, |entry p d z t - entry q d z t| ≤ δ)
    (U : Finset V) (hu : U.card ≤ s) (f : Perm V → ℝ) (hf : localOn U f)
    (hb : ∀ g, |f g| ≤ 1) :
    |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ (Fintype.card V:ℝ)^s*δ := by
  obtain ⟨z,a,ha,h⟩ := test_lift hs U hu f hf hb
  have hsum (u : Prob V) : (∑ g, cut u d g * f g) = ∑ t, entry u d z t * a t := by
    simp only [entry,sum_mul]
    rw [sum_comm (s := (univ : Finset (Tuple V s)))]
    exact sum_congr rfl fun g _ => by simp [h g,ite_mul]
  rw [hsum,hsum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tuple V s, δ := by
      refine sum_le_sum fun t _ => ?_
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha t)).trans (he z t)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,label_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) hδ

set_option maxRecDepth 8192 in
theorem condition_compare {p q : Prob V} {a b : ℝ}
    (hp : 0 < weight p d) (hq : 0 < weight q d)
    (h₁ : |weight p d-weight q d| ≤ a) (h₂ : 2*a ≤ b*weight p d)
    (f : Perm V → ℝ) (hb : ∀ g, |f g| ≤ 1)
    (h₃ : |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ a) :
    |(conditioned p d hp).E f - (conditioned q d hq).E f| ≤ b := by
  have he (u : Prob V) (h : 0 < weight u d) :
      weight u d*(conditioned u d h).E f = ∑ g, cut u d g * f g := by
    rw [Prob.E,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    change _ * (cut u d g / weight u d * f g) = _
    rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
  rw [← he p hp,← he q hq] at h₃
  have h₄ := mul_le_of_le_one_right (abs_nonneg (weight p d-weight q d))
    ((conditioned q d hq).abs_E_le f hb)
  rw [← abs_mul] at h₄
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← show ∀ x, |weight p d*x| = weight p d*|x| from
    fun x => by rw [abs_mul,abs_of_pos hp]]
  apply abs_le.mpr
  constructor <;> linarith only [h₂,(abs_le.mp (h₄.trans h₁)).1,(abs_le.mp (h₄.trans h₁)).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]

end
end Hexagon.Anchor

end

section

namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {H C : ℝ}

set_option maxRecDepth 8192 in
theorem up_to_mark (h : Frame S) (hw : 1 ≤ W)
    (ht : 4*(mark (Fintype.card V):ℝ) ≤ exponent S W)
    (hr : Sixteen.Ready S W (base (Fintype.card V))) :
    let n := Fintype.card V
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^26*log n ∧
      (Small S R ∨ Sixteen.Ready S R (mark n)) := by
  intro n
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  obtain ⟨hd,hb,hm,hcap,hmt,_⟩ := mark_bounds h
  have hd' : 1 ≤ base n := by
    exact_mod_cast (show 1 ≤ (base n:ℝ) by change L ≤ (base n:ℝ) at hd; linarith only [hL,hd])
  let Good (R d : ℕ) := base n ≤ d ∧ d ≤ mark n ∧ Sixteen.Ready S R d
  let Done (R : ℕ) := Small S R ∨ Sixteen.Ready S R (mark n)
  refine Middle.loop (fun _ => 1) Good Done hL hw
    (show Good W (base n) from ⟨le_rfl,hb,hr⟩) ?_ ?_ ?_
  · intro R d _ hg
    exact ⟨le_rfl,hd'.trans hg.1,(Nat.cast_le.mpr hg.2.1).trans hmt⟩
  · intro R _ ha
    have hp : 0 < L/log L := div_pos hl (by linarith only [show 100000 ≤ log L from h.logs])
    exact False.elim ((one_lt_exp_iff.mpr hp).not_ge ha)
  intro R d hwr hg _
  obtain ⟨hbd,hdm,hrd⟩ := hg
  have hR := hw.trans hwr
  have h₂ : 2*R ≤ rad R L 10 := by
    simpa only [rad,pow_zero,mul_one] using
      rad_factor R hL (by decide : 2 ≤ 100000000) (by decide : 0 < 10)
  have hc := rad_cost R 10 L hR (by decide) hL
  by_cases hns : Small S (2*R)
  · have hp : 0 < ((2*R:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    exact Or.inl ⟨2*R,by omega,(log_le_log hp (Nat.cast_le.mpr h₂)).trans hc,Or.inl hns⟩
  have hno : NoSmall S R := by
    intro g hg hne
    by_contra! hle
    apply hns
    refine ⟨g,hg,hne,?_⟩
    rwa [show g.support = Finset.univ.filter (fun x => g x ≠ x) by ext; simp]
  have hmark : (mark n:ℝ) ≤ (1-eta)*exponent S R := by
    have hh := ht.trans (exp_mono S h.large hwr)
    change 4*(mark n:ℝ) ≤ exponent S R at hh
    norm_num [eta]
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (mark n)]
  have hbase : (100/alpha)*log (Fintype.card V) ≤ (base n:ℝ) := Nat.le_ceil _
  rcases extend_law h.symm hno hL (hbase.trans (Nat.cast_le.mpr hbd))
    (hdm.trans hm) hmark hcap hrd with ⟨e,he,hem,hgap,hready⟩ | ⟨hfull,_⟩
  · exact Or.inr ⟨rad R L 10,e,by omega,hc,⟨hbd.trans he.le,hem,hready⟩,
      by simpa only [log_one,zero_add] using hgap⟩
  · exact Or.inl ⟨rad R L 10,by omega,hc,Or.inr hfull⟩

end Hexagon.Induct

end

section

namespace Hexagon.Pairing
open Finset LowDegree PrefixMixing MatrixTransfer WordBall
open Law Law.Prob StepBridge TupleSplit BabaiDiameter.Complement Ten
open WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i m : ℕ}

set_option maxRecDepth 8192 in
theorem relabel_trace (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (M : Rows (Entry V m 1)) {B : ℝ}
    (hM : ∀ Q : Layer V m, (∑ z : V, M (Q,WordBall.single z,WordBall.single z)) ≤ B) (x : Tuple V i) :
    (∑ z : V, relabel i σ.w M (index x,WordBall.single z,WordBall.single z)) ≤ B := by
  have he (z : V) : relabel i σ.w M (index x,WordBall.single z,WordBall.single z) =
      ∑ h : Equiv.Perm V, ∑ Q : Layer V m,
        ClassWalk.coeff i m σ.w x h Q * M (Q,WordBall.single (h z),WordBall.single (h z)) := by
    unfold relabel
    rw [walk_apply]
    apply sum_congr rfl
    intro h _
    change σ.w h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
        M (Q,WordBall.single (h z),WordBall.single (h z)) else 0) = _
    rw [← mul_assoc,mul_one_div,mul_sum]
    apply sum_congr rfl
    intro Q _
    unfold ClassWalk.coeff
    split
    · rfl
    · rw [zero_mul,mul_zero]
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ h, σ.w h * B := by
      refine sum_le_sum fun h _ => ?_
      rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w x h,sum_mul]
      refine sum_le_sum fun Q _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (ClassWalk.coeff_nonneg σ.w σ.nonneg x h Q)
      rw [Equiv.sum_comp h (fun z => M (Q,WordBall.single z,WordBall.single z))]
      exact hM Q
    _ = _ := by rw [← sum_mul,σ.total,one_mul]

set_option maxRecDepth 8192 in
lemma valid_one {x : Tuple V i} {z : Fin 1 → V} (hz : z 0 ∈ outside x) :
    valid (prefixRow x) z := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact mem_outside.mp hz

set_option maxRecDepth 8192 in
lemma last_outside (y : Tuple V (i+1)) :
    right y 0 ∈ outside (left y) :=
  mem_outside.mpr ((ok y).2 0)

set_option maxRecDepth 8192 in
lemma outside_size (x : Tuple V i) : (outside x).card = Fintype.card V - i := by
  rw [← Fintype.card_coe,Complement.card]

set_option maxRecDepth 8192 in
lemma row_const {x : Tuple V i} {v : V} (hv : v ∈ outside x)
    (f : Tuple V (i+1) → ℝ) :
    rowTest f x (fun _ => v) =
      f (TupleSplit.join x (fun _ : Fin 1 => v) (valid_one (z := fun _ => v) hv)) := by
  unfold rowTest
  rw [dite_eq_left (valid_one (z := fun _ => v) hv)]

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma denom_pos (hi : i < Fintype.card V) :
    0 < ((Fintype.card V-i : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)

set_option maxRecDepth 8192 in
theorem average (hi : i < Fintype.card V) (d : Tuple V i → (Fin 1 → V) → ℝ)
    {l B c : ℝ} (hl : 0 ≤ l) (hd : ∀ x z, 0 ≤ d x z)
    (ht : ∀ x, (∑ z : V, d x (fun _ => z)) ≤ B) :
    av (fun y : Tuple V (i+1) => l*d (left y) (right y)+c) ≤
      l*B/((Fintype.card V-i:ℕ):ℝ) + c := by
  let f (y : Tuple V (i+1)) := l*d (left y) (right y)+c
  have h (x : Tuple V i) : bar f x ≤ l*B/((Fintype.card V-i:ℕ):ℝ) + c := by
    have hs : (∑ z ∈ outside x, d x (fun _ => z)) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ (outside x)) fun _ _ _ => hd x _).trans (ht x)
    unfold bar
    have he : (∑ y ∈ outside x, rowTest f x (fun _ => y)) =
        ∑ y ∈ outside x, (l*d x (fun _ => y)+c) := by
      refine sum_congr rfl fun y hy => ?_
      rw [row_const hy]
      simp only [f,left_join,right_join]
    rw [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,outside_size,add_div,
      mul_div_cancel_left₀ _ (denom_pos hi).ne']
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl)
      (denom_pos hi).le) le_rfl
  rw [← av_bar]
  refine (av_mono h).trans_eq ?_
  have hc : (Fintype.card (Tuple V i):ℝ) ≠ 0 := by
    rw [label_card]
    exact (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi.le)).ne'
  rw [av,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc]

set_option maxRecDepth 8192 in
def centered (f : Tuple V (i+1) → ℝ) (x : Tuple V i) (z : Fin 1 → V) : ℝ :=
  if z 0 ∈ outside x then rowTest f x z - bar f x else 0

set_option maxRecDepth 8192 in
lemma centered_harmonic (hi : i < Fintype.card V) (f : Tuple V (i+1) → ℝ)
    (x : Tuple V i) : harmonic prefixRow x (centered f x) := by
  constructor
  · intro z hz
    rw [centered,ite_eq_right (fun h => hz (valid_one h))]
  · intro z j
    have hu (y : V) : Function.update z j y = (fun _ => y) := by
      funext k
      rw [show k = j from Subsingleton.elim _ _, Function.update_self]
    simp only [centered,hu]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
      sum_const,nsmul_eq_mul,outside_size,bar,mul_div_cancel₀ _ (denom_pos hi).ne',sub_self]

set_option maxRecDepth 8192 in
lemma centered_bound (hi : i < Fintype.card V) {f : Tuple V (i+1) → ℝ}
    (hf : unitTest f) (x : Tuple V i) (z : Fin 1 → V) : |centered f x z| ≤ 1 := by
  unfold centered
  split
  · rename_i hz
    have hb := unit_bar hi hf x
    unfold rowTest
    rw [dite_eq_left (valid_one hz)]
    have hf' := hf (TupleSplit.join x z (valid_one hz))
    exact abs_le.mpr ⟨by linarith only [hb.2,hf'.1],by linarith only [hb.1,hf'.2]⟩
  · simp

set_option maxRecDepth 8192 in
def Strong (w : Prob V) (i : ℕ) (a : Tuple V i → (Fin 1 → V) → ℝ) : Prop :=
  ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
    (∀ x z, |f x z| ≤ 1) → ∀ x z, |w.E (act f x z)| ≤ a x z

set_option maxRecDepth 8192 in
theorem Strong.mean {w : Prob V} {a : Tuple V i → (Fin 1 → V) → ℝ}
    (hw : Strong w i a) (hi : i < Fintype.card V) :
    meanTV w (i+1) ≤ meanTV w i + av (fun y : Tuple V (i+1) => a (left y) (right y)) := by
  have row (y : Tuple V (i+1)) :
      Ten.dist w y ≤ Ten.dist w (left y) + a (left y) (right y) := by
    apply dist_le
    intro f hf
    have h := hw (centered f) (centered_harmonic hi f) (centered_bound hi hf)
      (left y) (right y)
    have he : act (centered f) (left y) (right y) =
        fun g => f (onTuple (i+1) g y) - bar f (onTuple i g (left y)) := by
      funext g
      unfold act centered
      rw [← left_act, ← right_act, ite_eq_left (last_outside _), row_full]
    rw [he,E_sub] at h
    have h' := eval_le w (left y) (unit_bar hi hf)
    rw [av_bar] at h'
    change |evalRow w y f - evalRow w (left y) (bar f)| ≤ a (left y) (right y) at h
    linarith only [(abs_le.mp h).2,h']
  refine (av_mono row).trans_eq ?_
  rw [av_add,av_left hi]
  rfl

end
end Hexagon.Pairing

end

section

namespace Hexagon.Pairing
open PrefixMixing Finset

variable {G A B C : Type} [Fintype G] [Fintype B] [Fintype C]
    {W : Walk G A B} {l : ℝ}

set_option maxRecDepth 8192 in
theorem young (hl : 0 < l) (a b : ℝ) : |a*b| ≤ l*a^2 + b^2/l := by
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add, mul_div_cancel₀ _ hl.ne',abs_mul]
  have h := sq_nonneg (l*|a|-|b|)
  have he : l^2 * |a|^2 = l^2 * a^2 := by rw [sq_abs]
  linarith only [h,he,sq_abs b,sq_nonneg (l*|a|),sq_nonneg |b|]

set_option maxRecDepth 8192 in
theorem pair (hl : 0 < l) (a b : B → ℝ) :
    |∑ z, a z*b z| ≤ l*PrefixMixing.sq a + PrefixMixing.sq b/l := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold PrefixMixing.sq
  rw [mul_sum,sum_div,← sum_add_distrib]
  exact sum_le_sum fun _ _ => young hl _ _

variable [DecidableEq B]

set_option maxRecDepth 8192 in
def point (z : B) (t : B) := if t = z then (1:ℝ) else 0

set_option maxRecDepth 8192 in
theorem diagonal (J : Cells W C) (s : G → Equiv.Perm B) (x : A) (z : B) :
    J.energy s x (point z) = J.matrix s x z z := by
  rw [J.energy_eq_form]
  simp [form,point,mul_ite]

set_option maxRecDepth 8192 in
theorem diag_nonneg (J : Cells W C) (s : G → Equiv.Perm B) (x : A) (z : B) :
    0 ≤ J.matrix s x z z := by
  rw [← diagonal]
  exact sum_nonneg fun t _ => mul_nonneg (J.wt_nonneg x t) (sum_nonneg fun _ _ => sq_nonneg _)

set_option maxRecDepth 8192 in
theorem step (J : Cells W C) (s : G → Equiv.Perm B) (hs : ∀ g z, W.s g z = s g z)
    (hl : 0 < l) {f : A → B → ℝ} {R : ℝ} (hR : ∀ y, PrefixMixing.sq (f y) ≤ R) (x : A) (z : B) :
    |W.step f x z| ≤ l * J.matrix s x z z + R/l := by
  let a := J.action s x (point z)
  have he : W.step f x z = ∑ t, J.wt x t * ∑ y, a t y * f (J.Y x t) y := by
    simpa [point,ite_mul,a] using J.pairing s hs x f (point z)
  rw [he, ← diagonal]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t, J.wt x t * (l * PrefixMixing.sq (a t) + R/l) := by
      refine sum_le_sum fun t _ => ?_
      rw [abs_mul,abs_of_nonneg (J.wt_nonneg x t)]
      exact mul_le_mul_of_nonneg_left ((pair hl (a t) (f (J.Y x t))).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (hR _) hl.le))) (J.wt_nonneg x t)
    _ = _ := by
      unfold Cells.energy
      simp only [a,mul_add,sum_add_distrib,← sum_mul,J.wt_one,one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

set_option maxRecDepth 8192 in
theorem two (J : Cells W C) (s : G → Equiv.Perm B) (hs : ∀ g z, W.s g z = s g z)
    (hl : 0 < l) {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1)
    (bad : A → Prop) [DecidablePred bad] {R : ℝ} (hr : 0 ≤ R)
    (hR : ∀ y, ¬ bad y → PrefixMixing.sq (W.step f y) ≤ R) (x : A) (z : B) :
    |(W.step^[2] f) x z| ≤ W.avg (fun y => if bad y then 1 else 0) x +
      (l * J.matrix s x z z + R/l) := by
  let g (y : A) (u : B) := if bad y then 0 else W.step f y u
  have hg : ∀ y, PrefixMixing.sq (g y) ≤ R := by
    intro y
    by_cases h : bad y
    · simpa [g,h,PrefixMixing.sq] using hr
    · simpa [g,h,PrefixMixing.sq] using hR y h
  have hdiff (y : A) (u : B) :
      |W.step f y u - g y u| ≤ if bad y then 1 else 0 := by
    by_cases h : bad y
    · simpa [g,h] using W.step_le hf y u
    · simp [g,h]
  have ha := W.diff_le hdiff x z
  have hb := step J s hs hl hg x z
  change |W.step (W.step f) x z| ≤ _
  exact (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]))

end Hexagon.Pairing

end

section

namespace Hexagon.Observe
open Finset Equiv Law Four LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

set_option maxRecDepth 8192 in
lemma accepted {I : Type} [Fintype I] (w s E : I → ℝ) {L t : ℝ}
    (hl : 0 < L) (ht : 0 < t) (hnn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i ≤ t) (he : ∀ i, 0 ≤ E i)
    (hs' : t - (∑ i, w i*s i) ≤ t/10^6) (he' : ∑ i, w i*E i ≤ L*t/10^20) :
    ∃ H : Finset I, 9/10 ≤ ∑ i ∈ H, w i ∧
      ∀ i ∈ H, t/2 ≤ s i ∧ E i ≤ L*t/10^6 := by
  classical
  let good (i : I) := t/2 ≤ s i ∧ E i ≤ L*t/10^6
  let H := univ.filter good
  refine ⟨H,?_,fun i hi => (mem_filter.mp hi).2⟩
  have h (i : I) : w i * (L*t) ≤ (if good i then w i else 0)*(L*t) +
      2*L*(w i*t - w i*s i) + 10^6*(w i * E i) := by
    have h₁ := mul_le_mul_of_nonneg_left (hs i) (mul_nonneg hl.le (hnn i))
    have h₂ := mul_nonneg (hnn i) (he i)
    split
    · linarith only [h₁,h₂]
    rename_i hh
    by_cases hx : t/2 ≤ s i
    · have hh' := (lt_of_not_ge (fun h' => hh ⟨hx,h'⟩))
      linarith only [h₁,mul_le_mul_of_nonneg_left hh'.le (hnn i)]
    linarith only [h₂,mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le
      (mul_nonneg hl.le (hnn i))]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,
    ← mul_sum,← mul_sum,sum_sub_distrib,← sum_mul,hw,one_mul,one_mul] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  unfold H
  linarith only [hh,mul_le_mul_of_nonneg_left hs' hl.le,he',mul_pos hl ht]

abbrev Trial (S : Scheme V) (r : ℕ) := (Tuple V r × S.I) × Perm V

set_option maxRecDepth 8192 in
def weight (S : Scheme V) (ξ : Prob V) (p : Trial S r) :=
  prefixWeight p.1.1 * S.w p.1.2 * ξ.w p.2

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma prefix_total (hr : r ≤ Fintype.card V) :
    ∑ X : Tuple V r, prefixWeight X = 1 := by
  have : Nonempty (Tuple V r) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hr)
  unfold prefixWeight
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

set_option maxRecDepth 8192 in
lemma weight_nn (S : Scheme V) (ξ : Prob V) (p : Trial S r) : 0 ≤ weight S ξ p :=
  mul_nonneg (mul_nonneg (by unfold prefixWeight; positivity) (S.nn _)) (ξ.nonneg _)

set_option maxRecDepth 8192 in
lemma by_prefix (S : Scheme V) (ξ : Prob V) (F : Trial S r → ℝ) :
    (∑ p, weight S ξ p * F p) =
      ∑ X, prefixWeight X * ∑ i, S.w i * ξ.E (fun h => F ((X,i),h)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [weight,Prob.E,mul_assoc,← mul_sum]

set_option maxRecDepth 8192 in
lemma weight_total (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    ∑ p : Trial S r, weight S ξ p = 1 := by
  simpa only [mul_one,Prob.E_const,S.total,prefix_total hr] using
    by_prefix S ξ (fun _ : Trial S r => (1:ℝ))

set_option maxRecDepth 8192 in
lemma weight_size (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    (∑ p : Trial S r, weight S ξ p * ((S.U p.1.2).card:ℝ)) =
      ∑ i, S.w i * ((S.U i).card:ℝ) := by
  rw [by_prefix S ξ (fun p : Trial S r => ((S.U p.1.2).card:ℝ))]
  simp only [Prob.E_const,← sum_mul,prefix_total hr,one_mul]

end
end Hexagon.Observe

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace HexPrefix
open Real Finset
noncomputable section

set_option maxRecDepth 8192 in
def excess (n t : ℝ) := max 0 (log (n*t))
set_option maxRecDepth 8192 in
def phi (n t : ℝ) := t * excess n t
set_option maxRecDepth 8192 in
def loss {X : Type*} [Fintype X] (n : ℝ) (p : X → ℝ) := ∑ x, phi n (p x)

variable {n p r t u : ℝ}

set_option maxRecDepth 8192 in
lemma excess_nonneg (n t : ℝ) : 0 ≤ excess n t := le_max_left _ _

set_option maxRecDepth 8192 in
lemma excess_le (hn : 1 < n) (ht : 0 ≤ t) (hu : t ≤ 1) : excess n t ≤ log n := by
  apply max_le (log_pos hn).le
  rcases ht.eq_or_lt with he|he
  · rw [← he,mul_zero,log_zero]; exact (log_pos hn).le
  exact log_le_log (by have := zero_lt_one.trans hn; positivity)
    (mul_le_of_le_one_right (zero_lt_one.trans hn).le hu)

set_option maxRecDepth 8192 in
theorem excess_mul (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    excess n (p*r) ≤ excess n p * excess n r / log n := by
  have hL := log_pos hn
  have h₀ := zero_lt_one.trans hn
  have hnn := div_nonneg (mul_nonneg (excess_nonneg n p) (excess_nonneg n r)) hL.le
  apply max_le hnn
  rcases (mul_nonneg hp hr).eq_or_lt with he|he
  · rwa [← he,mul_zero,log_zero]
  have ha := pos_of_mul_pos_left he hr
  have hb := pos_of_mul_pos_right he hp
  have h₁ : log (n*r) ≤ excess n r := le_max_right _ _
  have h₂ : log (n*p) ≤ excess n p := le_max_right _ _
  have h₃ := mul_nonneg (sub_nonneg.mpr (excess_le hn hp hp'))
    (sub_nonneg.mpr (excess_le hn hr hr'))
  rw [log_mul h₀.ne' he.ne',log_mul ha.ne' hb.ne',le_div_iff₀ hL]
  rw [log_mul h₀.ne' hb.ne'] at h₁
  rw [log_mul h₀.ne' ha.ne'] at h₂
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hL.le,mul_le_mul_of_nonneg_left h₂ hL.le]

set_option maxRecDepth 8192 in
lemma excess_sum (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    excess n (t+u) ≤ excess n t + n*u := by
  let a := max 1 (n*t)
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ := zero_lt_one.trans_le ha
  have he : log a ≤ excess n t := by
    rcases le_total 1 (n*t) with h|h
    · rw [show a = n*t from max_eq_right h]; exact le_max_right _ _
    · rw [show a = 1 from max_eq_left h,log_one]; exact excess_nonneg _ _
  have hnu := mul_nonneg hn.le hu
  apply max_le (add_nonneg (excess_nonneg _ _) hnu)
  rcases (add_nonneg ht hu).eq_or_lt with h|h
  · rw [← h,mul_zero,log_zero]; exact add_nonneg (excess_nonneg _ _) hnu
  have h₁ : n*(t+u) ≤ a + n*u := by
    rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl
  refine (log_le_log (mul_pos hn h) h₁).trans ?_
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (a+n*u)/a)
  rw [log_div (by positivity) ha₀.ne',add_div,div_self ha₀.ne'] at h₂
  linarith only [h₂,he,div_le_self hnu ha]

set_option maxRecDepth 8192 in
lemma charge (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 0 ≤ u) :
    p*r*excess n (p*r+u) ≤ phi n p * phi n r / log n + n*(p*r)*u := by
  have h := (excess_sum (zero_lt_one.trans hn) (mul_nonneg hp hr) hu).trans
    (add_le_add (excess_mul hn hp hp' hr hr') le_rfl)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hp hr)).trans_eq (by unfold phi; ring)

set_option maxRecDepth 8192 in
lemma score_le (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    t * log (n*u) ≤ phi n t + u := by
  rcases ht.eq_or_lt with he|he
  · simpa [phi,← he] using hu
  rcases hu.eq_or_lt with hf|hf
  · rw [← hf,mul_zero,log_zero,mul_zero,add_zero]
    exact mul_nonneg ht (excess_nonneg _ _)
  have h := log_le_sub_one_of_pos (by positivity : 0 < u/t)
  rw [log_div hf.ne' he.ne'] at h
  have ha : log (n*t) ≤ excess n t := le_max_right _ _
  rw [log_mul hn.ne' he.ne'] at ha
  rw [log_mul hn.ne' hf.ne',phi]
  have hb := mul_le_mul_of_nonneg_left h ht
  rw [mul_sub t (u/t),mul_div_cancel₀ _ he.ne'] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left ha ht,ht]

end
end HexPrefix

end

section

namespace HexRotation
open RotationWord

set_option maxRecDepth 8192 in
theorem small_impossible {J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n D d : ℕ} {u h : ℝ}
    (A : RotationWord.Action J E) (w : J → ℝ) (b : RotationWord.Budget n D u)
    (hd : Module.finrank ℝ E ≤ d) (hc : ((128^(d^2):ℕ):ℝ) ≤ u)
    (hx : 1 ≤ (d:ℝ)*h*u) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hj : ∀ a, ‖A.step a‖ ≤ u) (hm : ‖∑ a, w a • A.step a‖ ≤ 1/(D:ℝ)^8)
    (hv : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖A.step a‖^2)
    (h41 : HexRotation.Relations A D (RotationWord.error D)) : False := by
  have he : error D ≤ 1/100 := by
    have h₁ := mul_le_mul_of_nonneg_right b.large (error_nonneg D)
    linarith only [h₁,b.error_small,error_nonneg D]
  have hc' : ((41^(d^2) : ℕ) : ℝ) ≤ u :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_left (by decide : 41 ≤ 128) _)).trans hc
  have hb (v : List J) (hv : v.length ≤ D) : ‖A.shift v‖ ≤ u^3 := by
    refine (short_displacement A hd h41 he b.pos.le hj v hv).trans ?_
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4)
      (error_nonneg D))).trans (b.label_radius hc')
  exact (b.escape hx).not_ge (A.bounded_moment w hw ht hm hv D hb)

end HexRotation

end

section

namespace HexRotation
open RotationWord Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : I → End ℝ E} {d : ℕ} {ε δ : ℝ}

set_option maxRecDepth 8192 in
lemma chain_fixes (h : ∀ i, Shrinks (F i)) (x : E) (L : List I)
    (hx : ∀ i ∈ L, ‖F i x - x‖ ≤ δ) :
    ‖chain F L x - x‖ ≤ L.length*δ := by
  induction L with
  | nil => simp [chain]
  | cons i L ih =>
    have hb := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    change ‖F i (chain F L x) - x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i x) _).trans
      (add_le_add ?_ (hx _ List.mem_cons_self))
    rw [← map_sub]
    exact (h i _).trans hb

variable [FiniteDimensional ℝ E]

set_option maxRecDepth 8192 in
theorem selected (h : ∀ i, Shrinks (F i)) (he : 0 ≤ ε) (he' : ε ≤ 1/4)
    (depth : I → ℕ) (i₀ : I) (hzero : depth i₀ = 0)
    (hP : ∀ L : List I, ∃ P : Submodule ℝ E, L.length ≤ d+1 →
      ∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε*‖x‖)
    (hfirst : ∀ P : Submodule ℝ E, (∀ x, ‖F i₀ x - P.starProjection x‖ ≤ ε*‖x‖) →
      finrank ℝ P < d) :
    ∃ (L : List I) (P : Submodule ℝ E), L.length ≤ d ∧ finrank ℝ P < d ∧
      (∀ i ∈ L, depth i < L.length) ∧
      (∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε*‖x‖) ∧
      ∀ i, depth i ≤ L.length → ∀ x ∈ P, ‖F i x - x‖ ≤ 8*ε*‖x‖ := by
  choose Q hQ using hP
  have h₀ := hfirst (Q [i₀]) (by
    simpa [chain] using hQ [i₀] (by simp))
  obtain ⟨L,hl,hr,ht,hmin⟩ := pick_list (fun L => finrank ℝ (Q L)) depth i₀ hzero h₀
  have hb := hQ L (by omega)
  refine ⟨L,Q L,hl,hr,ht,hb,?_⟩
  intro i hi x hx
  have hc (y : E) : ‖F i ((Q L).starProjection y) - (Q (i::L)).starProjection y‖ ≤
      2*ε*‖y‖ := by
    have hu := hQ (i::L) (by simp [hl]) y
    change ‖F i (chain F L y) - _‖ ≤ _ at hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i (chain F L y)) _).trans ?_
    rw [← map_sub]
    have hv := h i ((Q L).starProjection y - chain F L y)
    rw [norm_sub_rev ((Q L).starProjection y)] at hv
    linarith only [hv,hu,hb y]
  have hf := fixed_of_rank (by positivity) (by linarith only [he']) hc (hmin i hi) hx
  exact hf.trans_eq (by ring)

set_option maxRecDepth 8192 in
theorem chain_invariant {P : Submodule ℝ E} (h : ∀ i, Shrinks (F i)) (V : Rot E)
    (L : List I) (hc : ∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε*‖x‖)
    (hv : ∀ i ∈ L, ∀ x ∈ P, ‖F i (V x) - V x‖ ≤ 8*ε*‖x‖)
    {x : E} (hx : x ∈ P) :
    ‖V x - P.starProjection (V x)‖ ≤ (1+8*(L.length:ℝ))*ε*‖x‖ := by
  have ha := chain_fixes h (V x) L (fun i hi => hv i hi x hx)
  have hb := hc (V x)
  rw [V.norm_map] at hb
  rw [norm_sub_rev] at ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (chain F L (V x)) _).trans
    (by linarith only [ha,hb])

set_option maxRecDepth 8192 in
lemma off_diagonal {P : Submodule ℝ E} (V : Rot E) (he : 0 ≤ ε)
    (h : ∀ y ∈ P, ‖V⁻¹ y - P.starProjection (V⁻¹ y)‖ ≤ ε*‖y‖)
    (x : E) (hx : P.starProjection x = 0) :
    ‖P.starProjection (V x)‖ ≤ ε*‖x‖ := by
  let y := P.starProjection (V x)
  have hy : y ∈ P := by simp [y]
  have ident : ‖y‖^2 = ⟪V⁻¹ y - P.starProjection (V⁻¹ y),x⟫ := by
    rw [inner_sub_left,P.inner_starProjection_left_eq_right,hx,inner_zero_right,sub_zero,
      ← V.inner_map_map,← rot_mul,mul_inv_cancel,rot_one]
    have hxy := P.inner_starProjection_left_eq_right y (V x)
    rw [P.starProjection_eq_self_iff.mpr hy] at hxy
    exact (real_inner_self_eq_norm_sq y).symm.trans hxy.symm
  change ‖y‖ ≤ _
  by_cases hpos : 0 < ‖y‖
  · apply le_of_mul_le_mul_right _ hpos
    rw [← sq,ident,mul_right_comm ε]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)))
  exact (not_lt.mp hpos).trans (mul_nonneg he (norm_nonneg _))

set_option maxRecDepth 8192 in
theorem projection_commutator {P : Submodule ℝ E} (V : Rot E) (he : 0 ≤ ε)
    (h : ∀ y ∈ P, ‖V y - P.starProjection (V y)‖ ≤ ε*‖y‖)
    (hi : ∀ y ∈ P, ‖V⁻¹ y - P.starProjection (V⁻¹ y)‖ ≤ ε*‖y‖)
    (x : E) :
    ‖P.starProjection (V x) - V (P.starProjection x)‖ ≤ 3*ε*‖x‖ := by
  have hu := off_diagonal V he hi (x-P.starProjection x) (by
    rw [map_sub,P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),sub_self])
  have hv := P.norm_starProjection_apply_le x
  have hw := h (P.starProjection x) (by simp)
  rw [map_sub,map_sub] at hu
  rw [norm_sub_rev] at hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (V (P.starProjection x))) _).trans
    (by linarith only [hu,hw,mul_le_mul_of_nonneg_left hv he,
      mul_le_mul_of_nonneg_left (norm_sub_le x (P.starProjection x)) he])

end HexRotation

end

section

namespace HexRotation.Scale
noncomputable section
variable {P l : ℕ}

set_option maxRecDepth 8192 in
def cost (P : ℕ) : ℝ :=
  P*(tau P 700 + tau P 1600*(P:ℝ)^6) + (tau P 700 + 10*tau P 1600*(P:ℝ)^5)

set_option maxRecDepth 8192 in
lemma cost_nonneg (hp : 100 ≤ P) : 0 ≤ cost P := by
  unfold cost
  have h₁ := positive hp 700
  generalize (1600 : ℕ) = d
  have h₂ := positive hp d
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg P)
    (add_nonneg h₁.le (mul_nonneg h₂.le (by positivity))))
    (add_nonneg h₁.le (mul_nonneg (mul_nonneg (by norm_num) h₂.le) (by positivity)))

set_option maxRecDepth 8192 in
lemma cost_bound (hp : 100 ≤ P) :
    cost P ≤ (P:ℝ)^2 * tau P 700 := by
  have h₁ : tau P 1600 * (P:ℝ)^6 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have h₂ : tau P 1600 * (P:ℝ)^5 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have he : 2*(P:ℝ)+11 ≤ (P:ℝ)^2 := by nlinarith only [large hp]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg P),h₂,
    mul_le_mul_of_nonneg_right he (positive hp 700).le]

set_option maxRecDepth 8192 in
lemma center_cost (hp : 100 ≤ P) (hl : l ≤ P) :
    (l:ℝ)*(tau P 700 + tau P 1600*(P:ℝ)^6) + (tau P 700 + 10*tau P 1600*(P:ℝ)^5) ≤
      cost P := by
  unfold cost
  have h₁ := positive hp 700
  generalize (1600 : ℕ) = d
  have h₂ := positive hp d
  have he : 0 ≤ tau P 700 + tau P d*(P:ℝ)^6 := add_nonneg h₁.le (mul_nonneg h₂.le (by positivity))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) he) le_rfl

set_option maxRecDepth 8192 in
lemma image_bound (hp : 100 ≤ P) :
    (P:ℝ) + (P:ℝ)^6 ≤ (P:ℝ)^7 := by
  have h := le_self_pow₀ (one hp) (by decide : 6 ≠ 0)
  rw [pow_succ (P:ℝ) 6]
  linarith only [h,mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P:ℝ)^6),
    show 0 ≤ (P:ℝ)^6 by positivity]

set_option maxRecDepth 8192 in
lemma final_center (hp : 100 ≤ P) (hl : l ≤ P) :
    (l:ℝ)*(tau P 700 + cost P) + tau P 1600*(P:ℝ)^7 ≤ tau P 16 := by
  have h₁ : tau P 1600 * (P:ℝ)^7 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have h₂ : (l:ℝ) ≤ (P:ℝ) := by exact_mod_cast hl
  have h₃ : (l:ℝ)*(tau P 700 + cost P) ≤
      (P:ℝ)*(tau P 700 + (P:ℝ)^2*tau P 700) :=
    mul_le_mul h₂ (add_le_add le_rfl (cost_bound hp))
      (add_nonneg (positive hp _).le (cost_nonneg hp)) (Nat.cast_nonneg _)
  have h₄ : (P:ℝ) + (P:ℝ)^3 + 1 ≤ (P:ℝ)^4 := by
    have h := le_self_pow₀ (one hp) (by decide : 3 ≠ 0)
    rw [pow_succ (P:ℝ) 3]
    linarith only [h,large hp,mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P:ℝ)^3)]
  apply le_trans _ (spare hp (r := 4) (k := 700) (j := 16) (by decide))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₄ (positive hp 700).le]

set_option maxRecDepth 8192 in
lemma final_commutator (hp : 100 ≤ P) (hl : l ≤ P) :
    3*((1+8*(l:ℝ))*tau P 1600) ≤ tau P 1202 := by
  have hl' : (l:ℝ) ≤ (P:ℝ) := by exact_mod_cast hl
  have he : 3*(1+8*(l:ℝ)) ≤ (P:ℝ)^2 := by nlinarith only [large hp,hl']
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

end
end HexRotation.Scale

end

section

namespace HexRotation
open Module
noncomputable section
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxRecDepth 8192 in
def origin (F : I → End ℝ E) (b : I → E) : List I → E
  | [] => 0
  | i::L => b i + F i (origin F b L)

variable {F : I → End ℝ E} {b : I → E} {δ η M N : ℝ}

set_option maxRecDepth 8192 in
lemma origin_norm (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (L : List I) : ‖origin F b L‖ ≤ L.length*M := by
  induction L with
  | nil => simp [origin]
  | cons i L ih =>
    rw [origin,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((L.length:ℝ)*M)]
    exact (norm_add_le _ _).trans (add_le_add (hb i) ((hf i _).trans ih))

set_option maxRecDepth 8192 in
theorem affine_fixes (hf : ∀ i, Shrinks (F i)) (L : List I) (x : E)
    (hx : ∀ i ∈ L, ‖b i + F i x - x‖ ≤ η) :
    ‖origin F b L + chain F L x - x‖ ≤ L.length*η := by
  induction L with
  | nil => simp [origin,chain]
  | cons i L ih =>
    have hb := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    change ‖b i + F i (origin F b L) + F i (chain F L x) - x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b i + F i x) _).trans
      (add_le_add ?_ (hx i List.mem_cons_self))
    rw [add_assoc,add_sub_add_left_eq_sub,← map_add,← map_sub]
    exact (hf i _).trans hb

set_option maxRecDepth 8192 in
lemma affine_swap (i j : I) (h : Swaps (F i) (F j) δ)
    (hs : ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η) (x : E) :
    ‖b i + F i (b j + F j x) - (b j + F j (b i + F i x))‖ ≤ η + δ*‖x‖ := by
  rw [map_add,map_add,← add_assoc,← add_assoc (b j),add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hs (h x))

set_option maxRecDepth 8192 in
theorem origin_swap (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (hm : 0 ≤ M) (hd : 0 ≤ δ) (i : I)
    (hc : ∀ j, Swaps (F i) (F j) δ)
    (hs : ∀ j, ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η)
    (L : List I) (hl : (L.length:ℝ)*M ≤ N) :
    ‖b i + F i (origin F b L) - (origin F b L + chain F L (b i))‖ ≤
      L.length*(η + δ*N) := by
  induction L with
  | nil => simp [origin,chain]
  | cons j L ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hl ⊢
    have hu : (L.length:ℝ)*M ≤ N := by linarith only [hl,hm]
    have hx := (origin_norm hf hb L).trans hu
    rw [add_comm ((L.length:ℝ)*_)]
    change ‖b i + F i (b j + F j (origin F b L)) -
      (b j + F j (origin F b L) + F j (chain F L (b i)))‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (b j + F j (b i + F i (origin F b L))) _).trans (add_le_add ?_ ?_)
    · exact (affine_swap i j (hc j) (hs j) _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hd))
    rw [add_assoc (b j) (F j (origin F b L)),add_sub_add_left_eq_sub,← map_add,← map_sub]
    exact (hf j _).trans (ih hu)

end
end HexRotation

end

section

namespace HexRotation
open RotationWord Module Scale
noncomputable section

abbrev Index (J : Type*) (P : ℕ) := {s : List J // s.length ≤ P}

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Source (A : Action J E) (w : List J) (n P m : ℕ) : Prop where
  large : 100 ≤ P
  degree : 2 ≤ n
  size : n ≤ P
  jump : ∀ a, ‖A.step a‖ ≤ (P:ℝ)
  powers : A.PowerBound ((P^4)^10) n (error (P^4))
  commute : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
    gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
    gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ tau P 1700
  short : w.length ≤ 2*P
  low : cutoff n ≤ gap (A.rot w) 1
  high : gap (A.rot w) 1 ≤ 1/10
  pos : 1 ≤ m
  period : m ≤ n^2
  rotation : gap (A.rot w ^ m) 1 ≤ tau P 1700

variable (A : Action J E) (w : List J) {n P m : ℕ}

set_option maxRecDepth 8192 in
def spun (i : Index J P) := conjugated A w i.val
set_option maxRecDepth 8192 in
def rotor (i : Index J P) := A.rot (spun A w i)
set_option maxRecDepth 8192 in
def average (m : ℕ) (i : Index J P) := cycle (rotor A w i) m
set_option maxRecDepth 8192 in
def translate (m : ℕ) (i : Index J P) := center A (spun A w i) m

namespace Source
variable {A w} (s : Source A w n P m)
include s

set_option maxRecDepth 8192 in
lemma len (i : Index J P) : (spun A w i).length ≤ 4*P := by
  rw [spun,conjugated_length]
  have hi := i.property
  have hw := s.short
  omega

set_option maxRecDepth 8192 in
lemma valid (i : Index J P) :
    2*((spun A w i).length*m+1) ≤ (P^4)^10 ∧
    (spun A w i).length ≤ 2*(P^4)^3 ∧
    ((spun A w i).length:ℝ)*m*P ≤ (P:ℝ)^5 :=
  permitted s.large s.size (s.len i) s.period

set_option maxRecDepth 8192 in
lemma near (i : Index J P) : gap (rotor A w i) 1 ≤ 1/10 := by
  have h := conjugated_gap A w i.val 1
  rw [pow_one,pow_one] at h
  exact h.trans_le s.high

set_option maxRecDepth 8192 in
lemma near_power (i : Index J P) : gap ((rotor A w i)^m) 1 ≤ tau P 1650 :=
  (conjugated_gap A w i.val m).trans_le (s.rotation.trans (mono s.large (by decide)))

set_option maxRecDepth 8192 in
lemma swap_power (i j : Index J P) {a b : ℕ} (ha : a < m) (hb : b < m) :
    gap ((rotor A w i)^a * (rotor A w j)^b)
      ((rotor A w j)^b * (rotor A w i)^a) ≤ tau P 1650 := by
  refine (commute_powers _ _ a b).trans ?_
  have h := s.commute _ _ (s.len i) (s.len j) (s.near i) (s.near j)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a:ℝ)*b)).trans
    (Scale.commute s.large s.size (ha.le.trans s.period) (hb.le.trans s.period))

set_option maxRecDepth 8192 in
lemma contracts (i : Index J P) : Shrinks (average A w m i) := cycle_shrinks _ s.pos

set_option maxRecDepth 8192 in
lemma stable (i : Index J P) : Stable (average A w m i) (tau P 1600) :=
  cycle_stable _ s.pos ((s.near_power i).trans (mono s.large (by decide)))

set_option maxRecDepth 8192 in
lemma swaps (i j : Index J P) : Swaps (average A w m i) (average A w m j) (tau P 1600) :=
  cycle_swaps _ _ s.pos s.pos (fun _ ha _ hb =>
    (s.swap_power i j ha hb).trans (mono s.large (by decide)))

set_option maxRecDepth 8192 in
lemma centers (i : Index J P) : ‖translate A w m i‖ ≤ (P:ℝ)^5 :=
  (center_bound A _ s.pos (Nat.cast_nonneg _) s.jump).trans (s.valid i).2.2

set_option maxRecDepth 24576 in
lemma averaged_translation (i : Index J P) :
    ‖average A w m i (translate A w m i)‖ ≤ tau P 700 := by
  have hl : (repeatWord (spun A w i) m).length ≤ (P^4)^10 := by
    rw [repeat_length]
    have ha := (s.valid i).1
    omega
  have hx : gap (A.rot (repeatWord (spun A w i) m)) 1 < cutoff n := by
    rw [show A.rot (repeatWord (spun A w i) m) = (rotor A w i)^m from
      repeat_eval A.letter _ _]
    have he := positive s.large 1600
    linarith only [s.near_power i,separation s.large s.degree s.size,he]
  have h := (A.equation_twenty_eight s.powers hl hx).2
  apply center_small A (spun A w i) s.pos
  linarith only [h,drift s.large,error_nonneg (P^4)]

set_option maxRecDepth 8192 in
lemma centers_swap (i j : Index J P) :
    ‖translate A w m i + average A w m i (translate A w m j) -
      (translate A w m j + average A w m j (translate A w m i))‖ ≤ tau P 700 := by
  have hP := s.size.trans (le_self_pow₀ ((by decide : 1 ≤ 100).trans s.large) (by decide : 4 ≠ 0))
  exact (centers_swaps A s.degree hP s.powers _ _ (s.valid i).2.1 (s.valid j).2.1
    (s.near i) (s.near j) s.pos s.period s.pos s.period).trans (drift s.large)

end Source
end
end HexRotation

end

section

namespace Hexagon.Sparse

set_option maxRecDepth 8192 in
theorem absorb {n r a b E M D B C : ℝ} (hn : 100 ≤ n) (_hr : 0 ≤ r)
    (hu : r+3 ≤ n/10^60) (hm : 0 ≤ M) (hd : 0 ≤ D) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ha : n^2*(a^2+b^2)+n*(2*a*b) ≤ 2*M+2*E)
    (he : E ≤ 61*D + 30/n*C + 60*(r+3)/n*M + 2*B + 20*(r+3)*n*(a^2+b^2)) :
    E ≤ 200*D + 100/n*C + M/10^55 + 4*B := by
  have hn' : 0 < n := by linarith only [hn]
  have hs : 0 ≤ n*(a^2+b^2) := by positivity
  have hl : n^2*(a^2+b^2) ≤ 4*(M+E) := by
    linarith only [ha,mul_nonneg hn'.le (sq_nonneg (a+b)),
      mul_le_mul_of_nonneg_right hn hs,hs]
  have hq : (r+3)*n*(a^2+b^2) ≤ 4*(M+E)/10^60 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hs]
  have hx : 60*(r+3)/n ≤ 60/10^60 := by
    rw [div_le_iff₀ hn']
    linarith only [hu]
  have ht : 0 ≤ C/n := div_nonneg hc hn'.le
  rw [div_mul_eq_mul_div, mul_div_assoc] at he
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [he,hq,mul_le_mul_of_nonneg_right hx hm,ht,hm,hd,hb]

end Hexagon.Sparse

end

section

namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxRecDepth 8192 in
lemma column (x z : V) (a b : ℝ) :
    ∑ i, ∑ j, model a b i j x z ^ 2 ≤ 2*(a^2+b^2) := by
  have he (i j : V) : model a b i j x z = model a b x z i j := by
    simp only [model,eq_comm (a:=i),eq_comm (a:=j),and_comm]
  have hx := act_model a b (model a b x z) x z
  simp only [he,sq]
  rw [← act,hx]
  by_cases h : x = z
  · subst z
    simp [model]
    linarith only [sq_nonneg (a-b)]
  simp [model,h]
  linarith only [sq_nonneg a,sq_nonneg b]

set_option maxRecDepth 8192 in
lemma bad_model {r : ℕ} (X : Tuple V r) (a b : ℝ) :
    (∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ)
      else ∑ i, ∑ j, Observe.model a b i j x z ^ 2) ≤
      10*((r:ℝ)+3)*Fintype.card V*(a^2+b^2) := by
  let C := 2*(a^2+b^2)
  have hp : 0 ≤ C := by unfold C; positivity
  let f (x : V) := if x ∈ univ.map X then C else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> first | exact hp | exact le_rfl
  have ht : ∑ x, f x = r*C := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_map,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hx (x) (h : x ∈ Set.range X) : f x = C := by
    obtain ⟨i,rfl⟩ := h
    exact ite_eq_left (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  refine le_trans (b := ∑ x, ∑ z, (f x + f z + if z = x then C else 0)) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
    split
    · split <;> linarith only [hp,hf x,hf z]
    rename_i hh
    refine (column x z a b).trans ?_
    change C ≤ _
    by_cases hz : z = x
    · rw [ite_eq_left hz]
      linarith only [hf x,hf z]
    rw [ite_eq_right hz,add_zero]
    by_cases hy : x ∈ Set.range X
    · rw [hx x hy]
      exact le_add_of_nonneg_right (hf z)
    have hy' : z ∈ Set.range X := by
      by_contra hn
      exact hh ⟨Ne.symm hz,hy,hn⟩
    rw [hx z hy']
    exact le_add_of_nonneg_left (hf x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,ht]
  unfold C
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]

end
end Hexagon.Sparse

end

section

namespace Hexagon.Start
open Real
noncomputable section

set_option maxRecDepth 8192 in
def rounds (q : ℝ) := ⌈32000*q^2⌉₊

set_option maxRecDepth 8192 in
lemma rounds_pos {q : ℝ} (hq : 1 ≤ q) : 1 ≤ rounds q :=
  Nat.ceil_pos.mpr (by
    have : 0 < q := by linarith
    positivity)

set_option maxRecDepth 8192 in
lemma rounds_rate {q : ℝ} (hq : 1 ≤ q) :
    let c := 1-(1/(4*q))^2/100
    0 ≤ c ∧ c^(rounds q) ≤ 1/16 := by
  intro c
  have hq0 : 0 < q := by linarith
  have he : c = 1 - 1/(1600*q^2) := by unfold c; ring
  rw [he]
  have hd : 1 ≤ 1600*q^2 := by nlinarith
  have h : 0 ≤ 1-1/(1600*q^2) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd)
  refine ⟨h,?_⟩
  calc
    _ ≤ exp (-(1/(1600*q^2)))^rounds q := by
      apply pow_le_pow_left₀ h
      linarith only [Real.add_one_le_exp (-(1/(1600*q^2)))]
    _ ≤ exp (-20) := by
      rw [← exp_nat_mul,exp_le_exp,mul_neg,mul_one_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
      exact le_trans (by ring_nf; exact le_rfl) (Nat.le_ceil (32000*q^2))
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 20])

set_option maxRecDepth 8192 in
def scale (L : ℝ) (k : ℕ) : ℝ := 1+L/k
set_option maxRecDepth 8192 in
def price (C L : ℝ) (k : ℕ) : ℝ := C*(scale L k)^40
set_option maxRecDepth 8192 in
def bin (D k : ℕ) : ℝ := Nat.choose (2*D+k) k
set_option maxRecDepth 8192 in
def tariff (C : ℝ) (D k : ℕ) : ℝ := k*log (64000*C^2)+80*log (bin D k)

set_option maxRecDepth 8192 in
lemma price_ge {C L : ℝ} (hc : 1 ≤ C) (hl : 0 ≤ L) (k : ℕ) : 1 ≤ price C L k := by
  have hm : 1 ≤ scale L k := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hm)

set_option maxRecDepth 8192 in
lemma bin_ge (D k : ℕ) : 1 ≤ bin D k := by
  unfold bin
  exact_mod_cast Nat.choose_pos (show k ≤ 2*D+k by omega)

set_option maxRecDepth 8192 in
lemma tariff_nonneg {C : ℝ} (hc : 1 ≤ C) (D k : ℕ) : 0 ≤ tariff C D k := add_nonneg (mul_nonneg (by positivity) (log_nonneg (by nlinarith)))
    (mul_nonneg (by norm_num) (log_nonneg (bin_ge D k)))

set_option maxRecDepth 8192 in
lemma tariff_step {C L : ℝ} {D k : ℕ} (hc : 1 ≤ C) (hl : 0 ≤ L)
    (hd : L ≤ D) (hk : 1 ≤ k) :
    tariff C D k + log (rounds (price C L k)) ≤ tariff C D (k+1) := by
  let q := price C L k
  have hq : 1 ≤ q := price_ge hc hl _
  have hcp : 0 < C := by linarith
  have hb : 0 < bin D k := zero_lt_one.trans_le (bin_ge _ _)
  have hm : 0 < scale L k := by unfold scale; positivity
  have ht : 0 < (rounds q:ℝ) := Nat.cast_pos.mpr (rounds_pos hq)
  have h₁ : log (rounds q) ≤ log (64000*C^2)+80*log (scale L k) := by
    have hr : (rounds q:ℝ) ≤ 64000*C^2*(scale L k)^80 := by
      refine le_trans (Nat.ceil_lt_add_one (show 0 ≤ 32000*q^2 by positivity)).le ?_
      rw [show 64000*C^2*(scale L k)^80 = 64000*q^2 by unfold q price; ring]
      nlinarith
    have hh := log_le_log ht hr
    rw [log_mul (by positivity) (by positivity),log_pow] at hh
    norm_num at hh
    exact hh
  have h₂ : log (scale L k)+log (bin D k) ≤ log (bin D (k+1)) := by
    rw [← log_mul hm.ne' hb.ne']
    apply log_le_log (by positivity)
    have he : ((2:ℝ)*D+k+1)*bin D k = bin D (k+1)*(k+1:ℝ) := by
      unfold bin
      rw [← Nat.add_assoc]
      exact_mod_cast Nat.add_one_mul_choose_eq (2*D+k) k
    have hkp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (k:ℝ)+1)).mp
    rw [← he,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hb.le
    unfold scale
    have hk0 : 0 < (k:ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hk0.le, mul_le_mul_of_nonneg_left hkp hl]
  unfold tariff
  push_cast
  change (k:ℝ)*_+_+log (rounds q) ≤ _
  linarith only [h₁,h₂]

set_option maxRecDepth 8192 in
lemma tariff_end (C : ℝ) (D : ℕ) :
    tariff C D D ≤ (log (64000*C^2)+240)*D := by
  have hl : log (bin D D) ≤ log ((2:ℝ)^(2*D+D)) :=
    log_le_log (zero_lt_one.trans_le (bin_ge _ _))
      (by unfold bin; exact_mod_cast Nat.choose_le_two_pow (2*D+D) D)
  rw [log_pow] at hl
  push_cast at hl
  have hb : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold tariff
  linarith only [hl,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) D)]

end
end Hexagon.Start

end

section

namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}

set_option maxRecDepth 8192 in
def Expands (p : Prob V) (k : ℕ) : Prop :=
  ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
    1/4 * E.card ≤ boundary p E

set_option maxRecDepth 8192 in
def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g)/2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,(StepBridge.ident V).total]; norm_num

set_option maxRecDepth 8192 in
lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause,StepBridge.ident,he,hw])

set_option maxRecDepth 8192 in
lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f)/2 := by
  simp only [Prob.E,pause,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
  simp [StepBridge.ident,ite_mul,add_comm]

set_option maxRecDepth 8192 in
def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))

set_option maxRecDepth 8192 in
lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum,Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul,p.total,one_mul]

set_option maxRecDepth 8192 in
theorem iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤ c * ∑ x, (f x)^2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t*R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x)^2) ≤ c^t * ∑ x, (f x)^2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move,Prob.E,StepBridge.ident,ite_mul,onTuple_one]
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨(pause p).thenP u,(pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x)))/2 := by
      simp only [move,Prob.E_thenP,pause_mean,onTuple_mul,onTuple_one]
    simp only [he']
    rw [pow_succ',mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)

set_option maxRecDepth 8192 in
lemma exit_lower (p : Prob V) (E : Finset (Tuple V k)) :
    (∑ x ∈ E, (1 - move p (bit E) x)) ≤ boundary p E := by
  have he (x : Tuple V k) : 1 - move p (bit E) x =
      ∑ g, p.w g * (1 - bit E (onTuple k g x)) := by
    simp only [move,Prob.E,mul_sub,mul_one,sum_sub_distrib,p.total]
  simp only [he]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (f:=fun x => |bit E x - bit E (onTuple k g x)|) fun _ _ _ => abs_nonneg _)
  exact sum_le_sum fun x hx => by rw [show bit E x = 1 by simp [bit,hx]]; exact le_abs_self _

set_option maxRecDepth 8192 in
lemma seed_expands (p : Prob V)
    (hm : ∀ x y : Tuple V k, 1/(2*(Fintype.card (Tuple V k):ℝ)) ≤ p.imageMass x y) :
    Expands p k := by
  intro E hd
  refine le_trans ?_ (exit_lower p E)
  rw [show (1:ℝ)/4 * E.card = ∑ _x ∈ E, (1:ℝ)/4 by simp [mul_comm]]
  refine sum_le_sum fun x _ => ?_
  let K : ℝ := Fintype.card (Tuple V k)
  have hk : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hd' : 2*(E.card:ℝ) ≤ K := by unfold K; exact_mod_cast hd
  let f (y : Tuple V k) := 1 - bit E y
  have hf : ∑ y, f y = K - E.card := by
    simp [f,K,bit,sum_sub_distrib]
  have hl := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_right
    (hm x y) (show 0 ≤ f y by unfold f bit; split <;> norm_num)
  rw [← mul_sum,hf,← p.E_image x f] at hl
  unfold f at hl
  rw [p.E_sub,p.E_const] at hl
  refine le_trans ?_ hl
  change 1/4 ≤ 1/(2*K)*(K-E.card)
  field_simp
  linarith only [hd']

set_option maxRecDepth 8192 in
theorem expands_of_contract (p : Prob V)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x)^2) ≤ 1/16 * ∑ x, (f x)^2) :
    Expands p k := by
  intro E hd
  by_cases h : E.Nonempty
  · let K : ℝ := Fintype.card (Tuple V k)
    have hK : 0 < K := Nat.cast_pos.mpr (lt_of_lt_of_le (card_pos.mpr h) (card_le_univ E))
    have hd' : 2*(E.card:ℝ) ≤ K := by unfold K; exact_mod_cast hd
    let a := E.card/K
    have ha : K*a = E.card := by unfold a; field_simp
    have ha' : a ≤ 1/2 := by unfold a; field_simp; linarith only [hd']
    have ha₀ : 0 ≤ a := by unfold a; positivity
    let f (x : Tuple V k) := bit E x - a
    have hb : ∑ x, bit E x = (E.card:ℝ) := by simp [bit]
    have hb' : ∑ x, bit E x ^ 2 = (E.card:ℝ) := by simp [bit,ite_pow]
    have hf : ∑ x, f x = 0 := by
      simp only [f,sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul]
      exact sub_eq_zero.mpr ha.symm
    have hs : (∑ x, f x ^ 2) ≤ (E.card:ℝ) := by
      simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,hb',← sum_mul,← mul_sum,hb,
        sum_const,card_univ,nsmul_eq_mul]
      change E.card - 2*(E.card:ℝ)*a+K*a^2 ≤ (E.card:ℝ)
      linarith only [congrArg (· * a) ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) ha₀]
    have hl : (∑ x ∈ E, (move p f x)^2) ≤ 1/16 * E.card :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)).trans
        ((he f hf).trans (by gcongr))
    have hu := sum_le_sum (s:=E) fun x _ =>
      (show 3/8 - 2*(move p f x)^2 ≤ 1 - move p (bit E) x by
        have eq : move p f x = move p (bit E) x - a := by
          unfold f move; rw [Prob.E_sub,Prob.E_const]
        linarith only [eq,ha',sq_nonneg (4*move p f x-1)])
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
    exact le_trans (by linarith only [hl,hu]) (exit_lower p E)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using boundary_nonneg p (∅ : Finset (Tuple V k))

end
end Hexagon.Start

end

end BabaiDiameter
