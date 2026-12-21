import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.SmallBalls
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.InitialSteps
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.TupleLaws
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.PrefixMixing
import Mathlib.Data.Finset.Sort
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Support
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Chebyshev

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/OrderAndGeneration.lean.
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

namespace Four
open Finset Equiv Law Five
universe u
noncomputable section

structure Scheme (V : Type u) where
  I : Type u
  K : Type
  [indices : Fintype I]
  [labels : Fintype K]
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  P : I → K → V
  R : (K → V) → Finset V
  U : I → Finset V
  W : I → Perm V → Finset V
  decode : ∀ i g, W i g = R (g ∘ P i)
  action : ∀ g, ∃ e : I ≃ I, ∀ i, w (e i) = w i ∧ W i g = U (e i)

instance schemeIndices {V : Type u} (S : Scheme V) : Fintype S.I := S.indices
instance schemeLabels {V : Type u} (S : Scheme V) : Fintype S.K := S.labels

namespace Scheme
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma distribution (S : Scheme V) (g : Perm V) (f : Finset V → ℝ) :
    ∑ i, S.w i * f (S.W i g) = ∑ i, S.w i * f (S.U i) := by
  obtain ⟨e,he⟩ := S.action g
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [(he i).1,(he i).2]

def first (hn : 0 < Fintype.card V) : Scheme V where
  I := V
  K := Unit
  w _ := (Fintype.card V:ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hp : (Fintype.card V:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]
  P x _ := x
  R y := {y ()}
  U x := {x}
  W x g := {g x}
  decode _ _ := rfl
  action g := ⟨g,fun _ => ⟨rfl,rfl⟩⟩

def transport (S : Scheme V) (p : Prob V) :=
  ∑ i, S.w i * p.E (fun g => setChange (S.U i) (S.W i g) g)

def deficit (S : Scheme V) (t : ℝ) :=
  ∑ i, S.w i * max (t - ((S.U i).card:ℝ)) 0

def marginal (S : Scheme V) (x : V) := ∑ i, S.w i * bit (S.U i) x

theorem first_transport (hn : 0 < Fintype.card V) (p : Prob V) :
    (first hn).transport p = 0 := by
  have h (g : Perm V) (x : V) : setChange {x} {g x} g = 0 := by
    simp [setChange,bit,g.injective.eq_iff]
  simp [transport,first,h,Prob.E]

theorem first_marginal (hn : 0 < Fintype.card V) (x : V) :
    (first hn).marginal x = (Fintype.card V:ℝ)⁻¹ := by
  simp [marginal,first,bit,mul_ite]
  exact fun h => (h (mem_univ _)).elim

end Scheme
end
end Four

end

section

namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def expandSet (U : Finset V) (A B : Finset (V × V)) : Finset V :=
  univ.filter fun x => 0 < incoming A U 1 x + incoming B U 1 x

theorem mem_expandSet (x : V) (U : Finset V) (A B : Finset (V × V)) :
    x ∈ expandSet U A B ↔ 0 < incoming A U 1 x + incoming B U 1 x := by simp [expandSet]

theorem expand_occupied (x : V) (U : Finset V) (A B : Finset (V × V)) :
    bit (expandSet U A B) x ≤ (incoming A U 1 x:ℝ) + incoming B U 1 x := by
  unfold bit
  split
  · rename_i h
    exact_mod_cast (show 1 ≤ incoming A U 1 x + incoming B U 1 x from (mem_expandSet _ _ _ _).mp h)
  · positivity

lemma occupied_diff (a b c d : ℕ) :
    |(if 0 < a+b then (1:ℝ) else 0) - (if 0 < c+d then 1 else 0)| ≤
      |(a:ℝ)-c| + |(b:ℝ)-d| := by
  split_ifs with h k k
  · rw [sub_self,abs_zero]
    positivity
  · have hu : (1:ℝ) + (c+d) ≤ a+b := by exact_mod_cast (show 1+(c+d) ≤ a+b by omega)
    rw [sub_zero,abs_one]
    linarith only [hu,le_abs_self ((a:ℝ)-c),le_abs_self ((b:ℝ)-d)]
  · have hu : (1:ℝ) + (a+b) ≤ c+d := by exact_mod_cast (show 1+(a+b) ≤ c+d by omega)
    rw [zero_sub,abs_neg,abs_one]
    linarith only [hu,neg_le_abs ((a:ℝ)-c),neg_le_abs ((b:ℝ)-d)]
  · rw [sub_self,abs_zero]
    positivity

theorem change_expandSet (A B C R : Finset (V × V)) (U W : Finset V)
    (g : Perm V) {D : ℝ} (hc : rowBound C D) (hr : rowBound R D) :
    setChange (expandSet U A B) (expandSet W C R) g ≤
      ((∑ z ∈ U, rowChange A C g z) + D * setChange U W g) +
      ((∑ z ∈ U, rowChange B R g z) + D * setChange U W g) := by
  have single (F G : Finset (V × V)) (hg : rowBound G D) :
      (∑ x, |(incoming F U 1 x:ℝ)-incoming G W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange F G g z) + D * setChange U W g := by
    have hz (z : V) : rowChange F F 1 z = 0 := by simp [rowChange]
    simpa only [hz,sum_const_zero,zero_add] using change_counts F F G U W 1 g hg
  refine le_trans ?_ (add_le_add (single A C hc) (single B R hr))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [bit,mem_expandSet]
  exact occupied_diff _ _ _ _

end
end Four

end

section

namespace Four.Scale
open Finset Five Law
noncomputable section
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

def drawOne (w : I → ℝ) (p : I × J) := w p.1 * (Fintype.card J:ℝ)⁻¹

def drawTwo (w : I → ℝ) (p : I × J × J) := w p.1 * ((Fintype.card J:ℝ)⁻¹)^2

lemma drawOne_eq (w : I → ℝ) (F : I → J → ℝ) :
    (∑ p : I × J, drawOne w p * F p.1 p.2) =
      (Fintype.card J:ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j := by
  rw [Fintype.sum_prod_type,sum_comm (f := fun j i => w i * F i j),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawOne]
  rw [← mul_sum,← mul_sum]
  ring

lemma drawTwo_eq (w : I → ℝ) (F : I → J → ℝ) (hj : 0 < Fintype.card J) :
    (∑ p : I × J × J, drawTwo w p * (F p.1 p.2.1 + F p.1 p.2.2)) =
      2*((Fintype.card J:ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j) := by
  rw [Fintype.sum_prod_type,sum_comm (f := fun j i => w i * F i j),mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawTwo]
  rw [← mul_sum,← mul_sum,Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hj' : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  field_simp
  ring

theorem drawOne_total (w : I → ℝ) (ht : ∑ i, w i = 1) (hj : 0 < Fintype.card J) :
    ∑ p : I × J, drawOne w p = 1 := by
  have hj' : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  simpa only [mul_one,ht,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hj'.ne'] using
    drawOne_eq w (fun _ (_j : J) => 1)

theorem drawTwo_total (w : I → ℝ) (ht : ∑ i, w i = 1) (hj : 0 < Fintype.card J) :
    ∑ p : I × J × J, drawTwo w p = 1 := by
  have hj' : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  have hh := drawTwo_eq w (fun _ _ => 1) hj
  simp only [mul_one,ht,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hj'.ne',
    mul_add,sum_add_distrib] at hh
  linarith only [hh]

theorem mean_mask {r : ℝ} (w : I → ℝ) (U : I → Finset V)
    (hm : ∀ x, ∑ i, w i * bit (U i) x ≤ r) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, w i * ∑ x ∈ U i, f x) ≤ r * ∑ x, f x := by
  have he (i : I) : (∑ x ∈ U i, f x) = ∑ x, bit (U i) x * f x := by
    unfold bit
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (hf x)

theorem mean_E (w : I → ℝ) (ρ : Prob V) (f : I → Equiv.Perm V → ℝ) :
    (∑ i, w i * ρ.E (f i)) = ρ.E (fun g => ∑ i, w i * f i g) := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma E_mono (ρ : Prob V) {f h : Equiv.Perm V → ℝ} (hf : ∀ g, f g ≤ h g) :
    ρ.E f ≤ ρ.E h := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hf g) (ρ.nonneg g)

lemma E_add (ρ : Prob V) (f h : Equiv.Perm V → ℝ) :
    ρ.E (fun g => f g + h g) = ρ.E f + ρ.E h := by
  simp only [Prob.E,mul_add,sum_add_distrib]

end
end Four.Scale

end

section

namespace Four.Scale
open Finset Law Five LowDegree Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {D r η a : ℝ}

def expandU (U : I → Finset V) (A : Tuple V 5 → Finset (V × V))
    (p : I × Tuple V 5 × Tuple V 5) : Finset V :=
  expandSet (U p.1) (A p.2.1) (A p.2.2)

def expandW (W : I → Perm V → Finset V) (A : Tuple V 5 → Finset (V × V))
    (p : I × Tuple V 5 × Tuple V 5) (g : Perm V) : Finset V :=
  expandSet (W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2))

variable (w : I → ℝ) (U : I → Finset V) (W : I → Perm V → Finset V)
  (A : Tuple V 5 → Finset (V × V))

end
end Four.Scale

end

section

namespace Four.Scale
open Finset Law Five LowDegree Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {q r η a : ℝ}

def interU (U : I → Finset V) (D : Tuple V 6 → Finset V)
    (p : I × Tuple V 6) : Finset V := U p.1 ∩ D p.2

def interW (W : I → Perm V → Finset V) (D : Tuple V 6 → Finset V)
    (p : I × Tuple V 6) (g : Perm V) : Finset V :=
  W p.1 g ∩ D (onTuple 6 g p.2)

variable (w : I → ℝ) (U : I → Finset V) (W : I → Perm V → Finset V)
    (D : Tuple V 6 → Finset V)

end
end Four.Scale

end

section

namespace Four.Scheme
open Finset Equiv LowDegree Law Scale Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def expand (S : Scheme V) (A : Family V) (hn : 0 < Fintype.card (Tuple V 5)) : Scheme V where
  I := S.I × Tuple V 5 × Tuple V 5
  K := S.K ⊕ Fin 5 ⊕ Fin 5
  w := drawTwo S.w
  nn p := mul_nonneg (S.nn p.1) (sq_nonneg _)
  total := drawTwo_total S.w S.total hn
  P p := Sum.elim (S.P p.1) (Sum.elim p.2.1 p.2.2)
  R Y := expandSet (S.R (Y ∘ Sum.inl))
    (lookupGraph A (Y ∘ Sum.inr ∘ Sum.inl)) (lookupGraph A (Y ∘ Sum.inr ∘ Sum.inr))
  U := expandU S.U A
  W := expandW S.W A
  decode p g := by
    change expandSet (S.W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2)) =
      expandSet (S.R (g ∘ S.P p.1)) (lookupGraph A (g ∘ p.2.1)) (lookupGraph A (g ∘ p.2.2))
    rw [S.decode,lookup_image,lookup_image]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr ((onTuple 5 g).prodCongr (onTuple 5 g)),fun p => ?_⟩
    constructor
    · unfold drawTwo
      exact congrArg (fun c => c * ((Fintype.card (Tuple V 5):ℝ)⁻¹)^2) (he p.1).1
    · unfold expandW
      rw [(he p.1).2]
      rfl

def lookupSet (D : Tuple V 6 → Finset V) (Z : Fin 6 → V) : Finset V :=
  if h : Function.Injective Z then D ⟨Z,h⟩ else ∅

omit [Fintype V] in
lemma lookupSet_image (D : Tuple V 6 → Finset V) (Z : Tuple V 6) (g : Perm V) :
    lookupSet D (g ∘ Z) = D (onTuple 6 g Z) := by
  unfold lookupSet
  rw [dite_eq_left (g.injective.comp Z.injective)]
  rfl

def inter (S : Scheme V) (D : Tuple V 6 → Finset V)
    (hn : 0 < Fintype.card (Tuple V 6)) : Scheme V where
  I := S.I × Tuple V 6
  K := S.K ⊕ Fin 6
  w := drawOne S.w
  nn p := mul_nonneg (S.nn p.1) (by positivity)
  total := drawOne_total S.w S.total hn
  P p := Sum.elim (S.P p.1) p.2
  R Y := S.R (Y ∘ Sum.inl) ∩ lookupSet D (Y ∘ Sum.inr)
  U := interU S.U D
  W := interW S.W D
  decode p g := by
    change S.W p.1 g ∩ D (onTuple 6 g p.2) =
      S.R (g ∘ S.P p.1) ∩ lookupSet D (g ∘ p.2)
    rw [S.decode,lookupSet_image]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr (onTuple 6 g),fun p => ?_⟩
    constructor
    · unfold drawOne
      exact congrArg (fun c => c * (Fintype.card (Tuple V 6):ℝ)⁻¹) (he p.1).1
    · unfold interW
      rw [(he p.1).2]
      rfl

end
end Four.Scheme

end

section

namespace Four
open Finset Law Equiv Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma change_nn (U W : Finset V) (g : Perm V) : 0 ≤ setChange U W g :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem deficit_diff (U W : Finset V) (t : ℝ) :
    max (t - (W.card:ℝ)) 0 ≤ max (t - (U.card:ℝ)) 0 + setChange U W 1 := by
  have he (S : Finset V) : (∑ x, bit S x) = (S.card:ℝ) := by
    unfold bit
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  have hc : (U.card:ℝ) - W.card ≤ setChange U W 1 := by
    rw [← he,← he,← sum_sub_distrib]
    exact sum_le_sum fun x _ => le_abs_self _
  exact max_le (by linarith only [hc,le_max_left (t - (U.card:ℝ)) 0])
    (add_nonneg (le_max_right _ _) (change_nn _ _ _))

theorem change_map (U W : Finset V) (g : Perm V) :
    setChange (U.map g.toEmbedding) W 1 = setChange U W g := by
  unfold setChange
  rw [← Equiv.sum_comp g (fun x => |bit (U.map g.toEmbedding) x - bit W ((1:Perm V) x)|)]
  refine sum_congr rfl fun x _ => ?_
  have hx : g x ∈ U.map g.toEmbedding ↔ x ∈ U := by
    change g.toEmbedding x ∈ U.map g.toEmbedding ↔ x ∈ U
    simp
  simp only [bit,hx,Perm.one_apply]
  rfl

theorem expand_diff (U W : Finset V) (A B : Finset (V × V)) (g : Perm V)
    (t : ℝ) {D : ℝ} (ha : rowBound A D) (hb : rowBound B D) :
    max (t - ((expandSet W A B).card:ℝ)) 0 ≤
      max (t - ((expandSet (U.map g.toEmbedding) A B).card:ℝ)) 0 + 2*D*setChange U W g := by
  refine (deficit_diff _ _ t).trans (add_le_add le_rfl ?_)
  have h := change_expandSet A B A B (U.map g.toEmbedding) W 1 ha hb
  have he (C : Finset (V × V)) (z : V) : rowChange C C 1 z = 0 := by
    simp [rowChange]
  simp only [he,sum_const_zero,zero_add,change_map] at h
  linarith only [h]

end
end Four

end

section

namespace Four
open Finset Equiv Law Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def interRisk (D : Tuple V 6 → Finset V) (t : ℝ) (U : Finset V) :=
  (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ Z, max (t - ((U ∩ D Z).card:ℝ)) 0

def expandRisk (A : Family V) (t : ℝ) (U : Finset V) :=
  ((Fintype.card (Tuple V 5):ℝ)⁻¹)^2 *
    ∑ Z, ∑ Y, max (t - ((expandSet U (A Z) (A Y)).card:ℝ)) 0

end
end Four

end

section

namespace Four
open Real

noncomputable def repetitions (L : ℝ) : ℕ := ⌈4*10^95*L⌉₊

end Four

end

section

namespace Four.Scale
open Finset Real
noncomputable section

def B : ℝ := 1000000000000

def Apart (x y : ℝ) : Prop := 16*x ≤ 9*y ∨ 16*y ≤ 9*x

def Packed (A : Finset ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Apart x y

def charge (n x : ℝ) : ℝ := 20*x/n + if B ≤ x then 3/√x else 0

variable {n : ℝ} {A : Finset ℝ}

end
end Four.Scale

end

section

namespace Four.Scale
open Finset Real
noncomputable section

inductive Reach (n d δ : ℝ) : ℕ → ℝ → ℝ → Prop
  | start : Reach n d δ 0 1 0
  | expand {i : ℕ} {t b : ℝ} :
      Reach n d δ i t b → t*d/n < 1/(2*B) →
      Reach n d δ (i+1) (2*d*t) (b + 10*δ + 20*(2*d*t)/n)
  | intersect {i : ℕ} {t b : ℝ} :
      Reach n d δ i t b → B < t*d/n →
      Reach n d δ (i+1) (t*d/n) (b + 10*δ + 3/√(t*d/n))

variable {n d δ t b x y r : ℝ} {i : ℕ} {A : Finset ℝ}

def Link (n d x y : ℝ) : Prop := y = 2*d*x ∨ y = x*d/n

structure Path (n d δ : ℝ) (i : ℕ) (t b : ℝ) (A : Finset ℝ) : Prop where
  here : t ∈ A
  count : A.card = i+1
  box : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n/B
  packed : Packed A
  prev : ∀ y ∈ A, y = 1 ∨ ∃ x ∈ A, x ≠ t ∧ Link n d x y
  paid : b ≤ (i:ℝ)*(10*δ) + ∑ x ∈ A, charge n x

end
end Four.Scale

end

section

namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V]

structure FamilyChange (A : Family V) (D : Tuple V 6 → Finset V) (ρ : Prob V)
    (d ε : ℝ) : Prop where
  edges : ∑ z, rowMean A ρ z ≤ ε*(Fintype.card V:ℝ)*d
  points : (Fintype.card (Tuple V 6):ℝ)⁻¹ *
    ∑ W, ρ.E (fun g => setChange (D W) (D (onTuple 6 g W)) g) ≤ ε*d

structure RegularFamily (A : Family V) (D : Tuple V 6 → Finset V) (σ ν : Prob V)
    (d a ε : ℝ) : Prop where
  lower : 16/9 ≤ 2*d
  upper : d ≤ (Fintype.card V:ℝ)
  cap_pos : 1 ≤ (1+a)*d
  cap_upper : (1+a)*d ≤ 0.52*((Fintype.card V:ℝ)-1)
  loopless : ∀ Z x, (x,x) ∉ A Z
  row : ∀ Z, rowBound (A Z) ((1+a)*d)
  indegree : ∀ Z x, ((univ.filter (fun z => (z,x) ∈ A Z)).card:ℝ) ≤ (1+a)*d
  column : ∀ Z x, ∑ z, bit (A Z) (z,x) ≤ (1+a)*d
  size : ∀ W, ((D W).card:ℝ) ≤ (1+a)*d
  mean_row : ∀ x, (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, ∑ y, bit (A Z) (x,y)) ≤ (1+a)*d
  mean_column : ∀ x, (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, ∑ y, bit (A Z) (y,x)) ≤ (1+a)*d
  pair : ∀ x y, (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, bit (A Z) (x,y)) ≤
    (1+a)*d / ((Fintype.card V:ℝ)-1)
  incidence : ∀ x, (Fintype.card (Tuple V 6):ℝ)⁻¹ * (∑ W, bit (D W) x) ≤
    (1+a)*d / Fintype.card V
  edges : (1-ε)*((Fintype.card V:ℝ)-5)*d ≤
    (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, ((A Z).card:ℝ)
  points : (1-ε)*d ≤ (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ W, ((D W).card:ℝ)
  sigma : FamilyChange A D σ d ε
  nu : FamilyChange A D ν d ε

end Four

end

section

namespace Four
open Finset Law Five LowDegree
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t : ℝ}

def eta (n : ℕ) : ℝ := Real.log n ^ (-35:ℝ)
def slack (n : ℕ) : ℝ := Real.log n ^ (-10:ℝ)

end
end Four

end

section

namespace Four
open Finset Equiv Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def pointRate (n i : ℕ) (t : ℝ) := (1+slack n)^i*t/(n:ℝ)
def lossRate (n i : ℕ) (t : ℝ) := (i:ℝ)*eta n*(1+slack n)^i*t

structure Built (S : Scheme V) (σ ν : Prob V) (i : ℕ) (t b : ℝ) : Prop where
  labels : Fintype.card S.K ≤ 1 + 10*i
  point : ∀ x, S.marginal x ≤ pointRate (Fintype.card V) i t
  source : S.transport σ ≤ lossRate (Fintype.card V) i t
  target : S.transport ν ≤ lossRate (Fintype.card V) i t
  deficit : S.deficit t ≤ b*t

variable {n i : ℕ} {t d : ℝ}

end
end Four

end

section

namespace Four
open Finset Law Equiv LowDegree Five Scale
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Scheme V}
    {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t b : ℝ}

def ExpansionEstimate (A : Family V) (σ : Prob V) (d t : ℝ) : Prop :=
  ∀ U : Finset V, σ.E (fun g => expandRisk A (2*d*t) (U.map g.toEmbedding)) ≤
    2*d*max (t-U.card) 0 +
      (8*slack (Fintype.card V) + 20*(2*d*t)/(Fintype.card V:ℝ))*(2*d*t)

def IntersectionEstimate (D : Tuple V 6 → Finset V) (σ : Prob V) (d t : ℝ) : Prop :=
  let n : ℝ := Fintype.card V
  ∀ U : Finset V, σ.E (fun g => interRisk D (t*d/n) (U.map g.toEmbedding)) ≤
    d/n*max (t-U.card) 0 + (8*slack (Fintype.card V) + 3/Real.sqrt (t*d/n))*(t*d/n)

end
end Four

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {e : ℝ}
  {k : ℕ}

def LocalOn (S : Finset V) (F : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h

theorem err_of_close (hc : Five.Close σ k e) : σ.Err k e := by
  rw [err_iff]
  intro x
  let n := Fintype.card (Tuple V k)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => e) ?_) ?_
  · intro y _
    change (n:ℝ) * |σ.imageMass x y - (n:ℝ)⁻¹| ≤ e
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,mul_inv_cancel₀ hn.ne']
    exact hc x y
  · rw [sum_const,card_univ,nsmul_eq_mul]

theorem local_transfer (hσ : σ.Err k e) {S : Finset V} (hs : S.card ≤ k)
    (hn : k ≤ Fintype.card V) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E F - (unif V).E F| ≤ e := by
  let a := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Tuple V S.card := a.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun y : Tuple V S.card => ExtendTuples.extend x y
  have eqn : (fun g : Perm V => F (p (onTuple S.card g x))) = F := by
    funext g
    refine hF _ _ fun z hz => ?_
    obtain ⟨i,hi⟩ := a.surjective ⟨z,hz⟩
    have hx : x i = z := congrArg Subtype.val hi
    rw [← hx]
    exact hp _ i
  have h := hσ.mono hs hn x (fun y => F (p y)) fun _ => hb _
  rwa [eqn] at h

theorem e_sum {I : Type*} (p : Prob V) (A : Finset I) (f : I → Perm V → ℝ) :
    p.E (fun g => ∑ i ∈ A, f i g) = ∑ i ∈ A, p.E (f i) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]

theorem e_mono (p : Prob V) {F G : Perm V → ℝ} (h : ∀ g, F g ≤ G g) :
    p.E F ≤ p.E G :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

theorem e_nn (p : Prob V) {F : Perm V → ℝ} (h : ∀ g, 0 ≤ F g) : 0 ≤ p.E F :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (h g)

theorem e_right (p : Perm V) (F : Perm V → ℝ) :
    (unif V).E (fun g => F (g*p)) = (unif V).E F := by
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun g => rfl

theorem expand (p : Prob V) (U : Finset V) (F : Perm V → ℝ)
    (f : V → Perm V → ℝ) (r : ℕ) :
    p.E (fun g => F g * (∑ z ∈ U, f z g)^(r+1)) =
      ∑ z ∈ U, p.E (fun g => (F g * f z g) * (∑ w ∈ U, f w g)^r) := by
  rw [← e_sum p U (fun z g => (F g * f z g) * (∑ w ∈ U, f w g)^r)]
  refine congrArg p.E (funext fun g => ?_)
  rw [← sum_mul,← mul_sum,pow_succ']
  ring

omit [Fintype V] in
theorem local_product {S : Finset V} {F G : Perm V → ℝ} {z : V}
    (hF : LocalOn S F) (hG : LocalOn (insert z S) G) :
    LocalOn (insert z S) (fun g => F g * G g) := by
  intro g h hh
  change F g * G g = F h * G h
  rw [hF g h (fun a ha => hh a (mem_insert_of_mem ha)), hG g h hh]

theorem transfer (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E (fun g => F g * (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => F g * (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  induction r generalizing S F with
  | zero =>
    simpa only [pow_zero,mul_one,one_mul] using local_transfer hσ hsize hn F hF hb
  | succ r ih =>
    rw [expand,expand,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun _ => (U.card:ℝ)^r * e) ?_) ?_
    · intro z _
      apply ih (S := insert z S) _ _ _ (local_product hF (hl z))
      · intro g
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hf z g)).trans (hb g)
      · have h := card_insert_le z S
        omega
      · intro w g h hh
        apply hl w g h
        intro i hi
        apply hh
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hi)
    · rw [sum_const,nsmul_eq_mul,pow_succ',mul_assoc]

theorem transfer_power (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) :
    |σ.E (fun g => (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  simpa only [one_mul] using transfer hσ hn U f hf r hsize hl
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)

end
end Four.Dist

end

section

namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {U S T : Finset V}
  {D B : ℝ} {F : Perm V → ℝ} {X : V → Perm V → ℝ}

def Covariant (T : Finset V) (X : V → Perm V → ℝ) : Prop :=
  ∀ (p : Perm V), (∀ v ∈ T, p v = v) → ∀ z g, X z (g*p) = X (p z) g

end
end Four.Dist

end

section

namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {U T : Finset V}
  {X : V → Perm V → ℝ} {a b z w : V}

def cross (X : V → Perm V → ℝ) (z w : V) :=
  (unif V).E (fun g => X z g * X w g)

end
end Four.Dist

end

section

namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y z : V} {D : ℝ}

def edge (A : Finset (V × V)) (v w : V) : ℝ := if (v,w) ∈ A then 1 else 0

def degree (A : Finset (V × V)) (v : V) : ℝ := ∑ w, edge A v w

def score (A : Finset (V × V)) (x y z : V) (g : Perm V) :=
  edge A (g z) (g x) - edge A (g z) (g y)

set_option maxRecDepth 8192 in
def count (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z,h x) ∈ A then 1 else 0

end
end Four.Dist

end

section

namespace Four
open Finset Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t : ℝ}

structure TargetSet (S : Scheme V) (ν : Prob V) (d t : ℝ) : Prop where
  pos : 1 ≤ t
  small : t ≤ (Fintype.card V:ℝ)/Scale.B
  lower : (Fintype.card V:ℝ)/(2*10^12) ≤ t*d
  upper : t*d ≤ 10^12*(Fintype.card V:ℝ)
  labels : (Fintype.card S.K:ℝ) ≤ 41*Real.log (Fintype.card V)
  point : ∀ x, S.marginal x ≤ (1001/1000)*t/(Fintype.card V:ℝ)
  error : S.transport ν ≤ 8*Real.log (Fintype.card V)*eta (Fintype.card V)*t
  deficit : S.deficit t ≤ t/1000

end
end Four

end

section

namespace Four
open Finset Five
noncomputable section

variable {X I Y : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y]

def slices (F : X ↪ I × Y) (E : Finset X) (i : I) : Finset Y :=
  univ.filter (fun y => (i,y) ∈ E.map F)

end
end Four

end

section

namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def pre5 : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
def pre6 : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)
def pre6' : Fin 6 ↪ Fin 7 where
  toFun i := ⟨if i.val < 5 then i.val else 6,by split <;> omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change (if i.val < 5 then i.val else 6) = (if j.val < 5 then j.val else 6) at h
    apply Fin.ext
    split_ifs at h <;> omega

def graphMap : Tuple V 7 ↪ Tuple V 5 × (V × V) where
  toFun x := (pre5.trans x,x 5,x 6)
  inj' := by
    intro x y h
    change (pre5.trans x,x 5,x 6) = (pre5.trans y,y 5,y 6) at h
    obtain ⟨h₀,hxy⟩ := Prod.mk.inj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 5)
    · exact DFunLike.congr_fun h₀ (1 : Fin 5)
    · exact DFunLike.congr_fun h₀ (2 : Fin 5)
    · exact DFunLike.congr_fun h₀ (3 : Fin 5)
    · exact DFunLike.congr_fun h₀ (4 : Fin 5)
    · exact h₁
    · exact h₂

def graphs (E : Finset (Tuple V 7)) : Tuple V 5 → Finset (V × V) := slices graphMap E

def completionMap : Tuple V 7 ↪ Tuple V 6 × V where
  toFun x := (pre6.trans x,x 6)
  inj' := by
    intro x y h
    change (pre6.trans x,x 6) = (pre6.trans y,y 6) at h
    obtain ⟨h₀,hxy⟩ := Prod.mk.inj h
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 6)
    · exact DFunLike.congr_fun h₀ (1 : Fin 6)
    · exact DFunLike.congr_fun h₀ (2 : Fin 6)
    · exact DFunLike.congr_fun h₀ (3 : Fin 6)
    · exact DFunLike.congr_fun h₀ (4 : Fin 6)
    · exact DFunLike.congr_fun h₀ (5 : Fin 6)
    · exact hxy

def completions (E : Finset (Tuple V 7)) : Tuple V 6 → Finset V := slices completionMap E

end
end Four

end

section

namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Tuple V 7)} {D : ℝ}

def SixCap (E : Finset (Tuple V 7)) (D : ℝ) : Prop :=
  ∀ (i : Fin 6 ↪ Fin 7) (x : Tuple V 6),
    ((E.filter (fun z => i.trans z = x)).card:ℝ) ≤ D

end
end Four

end

section

namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def lastTwo : Fin 2 ↪ Fin 7 where
  toFun i := ⟨5+i.val,by omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change 5+i.val = 5+j.val at h
    omega

def orderedPair (x y : V) (h : x ≠ y) : Tuple V 2 where
  toFun j := if j = 0 then x else y
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

end
end Four

end

section

namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem bit_sum {X : Type*} [Fintype X] [DecidableEq X] (E : Finset X) :
    (∑ x, bit E x) = E.card := by
  simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem trim_change {E F : Finset (Tuple V k)} (h : F ⊆ E) (g : Equiv.Perm V) :
    changeSum F g ≤ changeSum E g + 2 * ((E.card:ℝ) - F.card) := by
  let D (x : Tuple V k) := bit E x - bit F x
  have hp (x) : 0 ≤ D x := by
    by_cases hx : x ∈ F
    · simp [D,bit,hx,h hx]
    · unfold D bit
      simp only [hx,↓reduceIte,sub_zero]
      split <;> norm_num
  have hd : (∑ x, D x) = (E.card:ℝ) - F.card := by
    unfold D
    rw [sum_sub_distrib,bit_sum,bit_sum]
  have ha (x y) : |bit F x - bit F y| ≤ |bit E x - bit E y| + (D x + D y) := by
    have hh := abs_le.mp (le_refl |bit E x - bit E y|)
    have hx := hp x
    have hy := hp y
    unfold D at hx hy ⊢
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,hx,hy]
  have hu := sum_le_sum (s := univ) fun x _ => ha x (onTuple k g x)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (onTuple k g) D,hd,← two_mul] at hu
  exact hu

theorem trim_boundary {E F : Finset (Tuple V k)} (h : F ⊆ E) (ρ : Prob V) :
    boundary ρ F ≤ boundary ρ E + 2 * ((E.card:ℝ) - F.card) := by
  have hu := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (trim_change h g) (ρ.nonneg g)
  simp only [mul_add,sum_add_distrib,← sum_mul,ρ.total,one_mul] at hu
  exact hu

end Four

end

section

namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} {σ : Prob V} {δ a b : ℝ}

def heavy (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) : Finset (Tuple V r) :=
  univ.filter fun x => (1+a)*E.card/Fintype.card (Tuple V r) <
    ((E.filter fun z => i.trans z = x).card:ℝ)

def discard (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) :=
  E.filter fun z => i.trans z ∈ heavy E a i

abbrev ProjSeven := Σ r : Fin 7, Fin r.val ↪ Fin 7

def trimOut (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) :=
  univ.biUnion (fun p : ProjSeven => discard E a p.2)

def trim (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) := E \ trimOut E a

end
end Four

end

section

namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V]

def completionScale (E : Finset (Tuple V 7)) : ℝ := E.card / (Fintype.card (Tuple V 6):ℝ)

end
end Four

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}

theorem one_sample (f : V → ℝ) (z : V) :
    (unif V).E (fun g => f (g z)) = (Fintype.card V:ℝ)⁻¹ * ∑ v, f v := by
  have hz : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he (w : V) : (unif V).E (fun g => f (g w)) = (unif V).E (fun g => f (g z)) := by
    rw [← e_right (swap z w) (fun g => f (g z))]
    simp only [Perm.mul_apply,swap_apply_left]
  have h : (Fintype.card V:ℝ) * (unif V).E (fun g => f (g z)) = ∑ v, f v := by
    calc
      _ = ∑ w, (unif V).E (fun g => f (g w)) := by
        simp_rw [he]
        rw [sum_const,card_univ,nsmul_eq_mul]
      _ = (unif V).E (fun g => ∑ w, f (g w)) := (e_sum _ _ (fun w g => f (g w))).symm
      _ = _ := by simp only [Equiv.sum_comp _ f,E_const]
  rw [← h,inv_mul_cancel_left₀ hz.ne']

theorem sample_mean (U : Finset V) (f : V → ℝ) :
    (unif V).E (fun g => ∑ z ∈ U, f (g z)) =
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v) := by
  rw [e_sum _ U (fun z g => f (g z))]
  simp only [one_sample f,sum_const,nsmul_eq_mul]

theorem offdiag (f : V → ℝ) (hf : ∑ z, f z = 0) {z w : V} (hzw : z ≠ w) :
    (unif V).E (fun g => f (g z)*f (g w)) ≤ 0 := by
  let c (v : V) := (unif V).E (fun g => f (g z)*f (g v))
  have he : ∑ v, c v = 0 := by
    unfold c
    rw [← e_sum _ univ (fun v g => f (g z)*f (g v))]
    simp only [← mul_sum,Equiv.sum_comp _ f,hf,mul_zero,E_const]
  by_contra! hp
  change 0 < c w at hp
  have hc (v : V) : 0 ≤ c v := by
    by_cases hv : v = z
    · subst v
      exact e_nn _ fun _ => mul_self_nonneg _
    · have hh : swap w v z = z := swap_apply_of_ne_of_ne hzw (Ne.symm hv)
      have h : c v = c w := by
        unfold c
        rw [← e_right (swap w v) (fun g => f (g z)*f (g w))]
        simp only [Perm.mul_apply,hh,swap_apply_left]
      exact h.symm ▸ hp.le
  exact hp.not_ge ((single_le_sum (fun v _ => hc v) (mem_univ w)).trans_eq he)

lemma sample_sq_zero (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (unif V).E (fun g => (∑ z ∈ U, f (g z))^2) ≤
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2) := by
  have he (z : V) (hz : z ∈ U) :
      (∑ w ∈ U, (unif V).E (fun g => f (g z)*f (g w))) ≤
        (Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2 := by
    refine le_trans (b := ∑ w ∈ U, if z = w then
      (unif V).E (fun g => f (g z)^2) else 0) ?_ ?_
    · refine sum_le_sum fun w _ => ?_
      split
      · rename_i h
        subst w
        simp only [sq,le_refl]
      · rename_i h
        exact offdiag f hf h
    · rw [sum_ite_eq_of_mem U z (fun _ => (unif V).E (fun g => f (g z)^2)) hz,
        one_sample (fun v => f v^2) z]
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul] at hh
  refine le_trans ?_ hh
  have hrow (z : V) : (∑ w ∈ U, (unif V).E (fun g => f (g z)*f (g w))) =
      (unif V).E (fun g => ∑ w ∈ U, f (g z)*f (g w)) :=
    (e_sum _ U (fun w g => f (g z)*f (g w))).symm
  simp_rw [hrow]
  rw [← e_sum _ U (fun z g => ∑ w ∈ U, f (g z) * f (g w))]
  exact le_of_eq (congrArg (unif V).E (funext fun g => by rw [sq,sum_mul]; simp only [mul_sum]))

theorem sample_variance (U : Finset V) (f : V → ℝ) (m : ℝ)
    (hm : (Fintype.card V:ℝ)*m = ∑ v, f v) :
    (unif V).E (fun g => ((∑ z ∈ U, f (g z)) - U.card*m)^2) ≤
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2) := by
  let F := fun z => f z - m
  have hF : ∑ z, F z = 0 := by
    unfold F
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hm,sub_self]
  have hs : ∑ z, F z ^ 2 ≤ ∑ z, f z ^ 2 := by
    simp only [F,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,nsmul_eq_mul,card_univ,← hm]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (sq_nonneg m)]
  have he := sample_sq_zero U F hF
  simp only [F,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) (Nat.cast_nonneg _))

end
end Four.Dist

end

section

namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}

theorem sample_transfer (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) {r : ℕ} (hr : r ≤ 2) :
    |σ.E (fun g => (∑ z ∈ U, f (g z))^r) -
      (unif V).E (fun g => (∑ z ∈ U, f (g z))^r)| ≤ 1/(Fintype.card V:ℝ)^2 := by
  let X := fun z (g : Perm V) => f (g z)
  have hl (z : V) : LocalOn (insert z ∅) (X z) :=
    fun g h he => congrArg f (he z (mem_insert_self _ _))
  have ht := transfer_power (err_of_close hσ) (by omega) U X
    (fun z g => hf (g z)) r (S := ∅) (by rw [card_empty]; omega) hl
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp : (0:ℝ) < Fintype.card V := zero_lt_one.trans_le hn'
  refine ht.trans ?_
  calc
    _ ≤ (Fintype.card V:ℝ)^r * (Fintype.card V:ℝ)^(-50:ℝ) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) _) (by positivity)
    _ ≤ (Fintype.card V:ℝ)^(-(2:ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn'
      linarith only [show (r:ℝ) ≤ 2 by exact_mod_cast hr]
    _ = _ := by rw [Real.rpow_neg hp.le,Real.rpow_two,one_div]

theorem samples (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    let m := (Fintype.card V:ℝ)⁻¹ * ∑ v, f v
    let v := (Fintype.card V:ℝ)⁻¹ * ∑ v, f v ^ 2
    let a := (U.card:ℝ)*m
    let X := fun g : Perm V => ∑ z ∈ U, f (g z)
    let e := 1/(Fintype.card V:ℝ)^2
    a - e ≤ σ.E X ∧ σ.E (fun g => X g^2) ≤ a^2 + U.card*v + e ∧
      σ.E (fun g => (X g - a)^2) ≤ U.card*v + e := by
  intro m v a X e
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hm : (Fintype.card V:ℝ)*m = ∑ z, f z := mul_inv_cancel_left₀ hn'.ne' _
  have hb : 0 ≤ m := mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
  have hb' : m ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [hm,mul_one]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) (fun z _ => hf' z))
  have hvar : (unif V).E (fun g => (X g - a)^2) ≤ U.card*v := sample_variance U f m hm
  have hmean : (unif V).E X = a := sample_mean U f
  have hsquare : (unif V).E (fun g => X g^2) ≤ a^2 + U.card*v := by
    have he : (unif V).E (fun g => (X g - a)^2) =
        (unif V).E (fun g => X g^2) - a^2 := by
      have h (g : Perm V) : (X g - a)^2 = X g^2 - (2*a*X g - a^2) := by ring
      simp only [h,E_sub,E_mul,E_const,hmean]
      ring
    linarith only [he,hvar]
  have hunit (z : V) : |f z| ≤ 1 := (abs_of_nonneg (hf _)).trans_le (hf' z)
  have ht₁ := sample_transfer hn hσ U f hunit (r := 1) (by decide)
  simp only [pow_one] at ht₁
  have ht₂ := sample_transfer hn hσ U f hunit (r := 2) le_rfl
  have ht₃ := sample_transfer hn hσ U (fun z => f z - m)
    (fun z => abs_le.mpr (by constructor <;> linarith only [hf z,hf' z,hb,hb'])) (r := 2) le_rfl
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht₃
  change |σ.E X - (unif V).E X| ≤ e at ht₁
  change |σ.E (fun g => X g^2) - (unif V).E (fun g => X g^2)| ≤ e at ht₂
  change |σ.E (fun g => (X g - a)^2) - (unif V).E (fun g => (X g - a)^2)| ≤ e at ht₃
  exact ⟨by linarith only [(abs_le.mp ht₁).1,hmean],
    by linarith only [(abs_le.mp ht₂).2,hsquare],
    by linarith only [(abs_le.mp ht₃).2,hvar]⟩

end
end Four.Dist

end

section

namespace Four.Grow
open Finset Law Law.Prob LowDegree Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
  {A B : Finset (V × V)} {D : ℝ}

def column (A B : Finset (V × V)) (x z : V) : ℝ :=
  (bit A (z,x) + bit B (z,x))/2

def col (A : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z,x)

def common (A B : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z,x)*bit B (z,x)

omit [Fintype V] in
lemma col_unit (A B : Finset (V × V)) (x z : V) :
    0 ≤ column A B x z ∧ column A B x z ≤ 1 := by
  unfold column bit
  split_ifs <;> norm_num

lemma col_sum (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z = (col A x + col B x)/2 := by
  simp only [column,col,← sum_div,sum_add_distrib]

lemma col_square (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z ^ 2 = (col A x + col B x + 2*common A B x)/4 := by
  have he (z : V) : column A B x z ^ 2 =
      (bit A (z,x) + bit B (z,x) + 2*(bit A (z,x)*bit B (z,x)))/4 := by
    unfold column bit
    split_ifs <;> norm_num
  simp only [he,col,common,← sum_div,sum_add_distrib,← mul_sum]

omit [Fintype V] in
lemma incoming_map (A : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    (incoming A (S.map g.toEmbedding) 1 x:ℝ) = ∑ z ∈ S, bit A (g z,x) := by
  simp only [incoming,sum_map,Perm.one_apply,Equiv.toEmbedding_apply,bit,Nat.cast_sum]
  exact sum_congr rfl fun z _ => by by_cases hz : (g z,x) ∈ A <;> simp [hz]

lemma occupied (A B : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    let X := ∑ z ∈ S, column A B x (g z)
    3 * X - 2 * X^2 ≤ bit (expandSet (S.map g.toEmbedding) A B) x := by
  intro X
  let J := incoming A (S.map g.toEmbedding) 1 x + incoming B (S.map g.toEmbedding) 1 x
  have he : (J:ℝ) = 2*X := by
    unfold J X column
    rw [Nat.cast_add,incoming_map,incoming_map,← sum_div,sum_add_distrib]
    ring
  unfold bit
  split
  · rename_i h
    have hp : 0 < J := (mem_expandSet _ _ _ _).mp h
    by_cases h1 : J = 1
    · rw [h1,Nat.cast_one] at he
      rw [show X = 1/2 by linarith only [he]]
      norm_num
    · have hx : 1 ≤ X := by
        linarith only [he,show (2:ℝ) ≤ J by exact_mod_cast (show 2 ≤ J by omega)]
      nlinarith only [hx]
  · rename_i h
    have hz : J = 0 := Nat.eq_zero_of_not_pos (fun hJ => h ((mem_expandSet _ _ _ _).mpr hJ))
    rw [hz,Nat.cast_zero] at he
    rw [show X = 0 by linarith only [he]]
    norm_num

theorem one_column (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Finset V) (x : V) (ha : col A x ≤ D) (hb : col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    r*(col A x + col B x) - r*common A B x - (2*(r*D)^2 + 5*(1/n^2)) ≤
      σ.E (fun g => bit (expandSet (S.map g.toEmbedding) A B) x) := by
  intro n r
  let X (g : Perm V) := ∑ z ∈ S, column A B x (g z)
  let m := (S.card:ℝ) * (n⁻¹ * ∑ z, column A B x z)
  have hr : 0 ≤ r := by unfold r n; positivity
  have he : m = r*((col A x + col B x)/2) := by unfold m r; rw [col_sum,div_eq_mul_inv (S.card:ℝ) n,mul_assoc]
  have hp : 0 ≤ m := by
    unfold m n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun z _ => (col_unit A B x z).1))
  have hu : m^2 ≤ (r*D)^2 := by
    apply pow_le_pow_left₀ hp
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) hr
  have hh : (S.card:ℝ) * (n⁻¹ * ∑ z, column A B x z ^ 2) =
      r*((col A x + col B x + 2*common A B x)/4) := by
    unfold r
    rw [col_square,div_eq_mul_inv (S.card:ℝ) n,mul_assoc]
  obtain ⟨h₁,h₂,_⟩ := Dist.samples hn hσ S (column A B x)
    (fun z => (col_unit A B x z).1) (fun z => (col_unit A B x z).2)
  change m - 1/n^2 ≤ σ.E X at h₁
  change σ.E (fun g => X g ^ 2) ≤ m^2 + (S.card:ℝ) *
    (n⁻¹ * ∑ z, column A B x z ^ 2) + 1/n^2 at h₂
  rw [hh] at h₂
  refine le_trans (b := σ.E (fun g => 3*X g - 2*X g^2)) ?_
    (Dist.e_mono _ fun g => occupied A B S g x)
  rw [E_sub,E_mul,E_mul]
  linarith only [he,hu,h₁,h₂]

end
end Four.Grow

end

section

namespace Four.Grow
open Finset Law Law.Prob LowDegree Five
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d a ε : ℝ}

def mean (f : I → ℝ) := (Fintype.card I:ℝ)⁻¹ * ∑ i, f i

lemma all_edges (G : Finset (V × V)) : (∑ x, ∑ z, bit G (z,x)) = (G.card:ℝ) := by
  have h : (∑ z, bit G z) = (G.card:ℝ) := by
    unfold bit
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type_right] at h
  exact h

def overlap (G H : Finset (V × V)) := ∑ x, ∑ z, bit G (z,x)*bit H (z,x)

end
end Four.Grow

end

section

namespace Four.Grow
open Finset Law Law.Prob Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
  {A B : Finset (V × V)} {D d t : ℝ} {S U : Finset V}

lemma bit_card (U : Finset V) : (∑ x, bit U x) = (U.card:ℝ) := by
  unfold bit
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem expected_size (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Finset V) (ha : ∀ x, col A x ≤ D) (hb : ∀ x, col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    r*((A.card:ℝ) + B.card) - r*overlap A B - n*(2*(r*D)^2 + 5*(1/n^2)) ≤
      σ.E (fun g => ((expandSet (S.map g.toEmbedding) A B).card:ℝ)) := by
  intro n r
  have h := sum_le_sum (s := univ) fun x _ => one_column hn hσ S x (ha x) (hb x)
  rw [← Dist.e_sum σ univ
    (fun x g => bit (expandSet (S.map g.toEmbedding) A B) x)] at h
  simp only [bit_card,sum_sub_distrib,← mul_sum,sum_add_distrib,
    col,all_edges,sum_const,card_univ,nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold r n common overlap
  ring

end
end Four.Grow

end

section

namespace Seventeen
open Finset Equiv WordBall
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def configs (A : Finset (Perm X)) (U F : Finset X) (R : ℕ) : Finset (↥U → X) :=
  ((ball A R).filter fun g => ∀ z ∈ F, g z = z).image fun g u => g u

def degree (U : Finset X) (M : Finset (↥U → X)) (x : X) :=
  (M.filter fun f => x ∈ univ.image f).card

variable {A : Finset (Perm X)} {U F V : Finset X} {R W : ℕ}

lemma mem_configs {f : ↥U → X} :
    f ∈ configs A U F R ↔ ∃ g ∈ ball A R, (∀ z ∈ F, g z = z) ∧ (fun u : ↥U => g u) = f := by
  simp only [configs,mem_image,mem_filter,and_assoc]

omit [Fintype X] in
lemma incidence (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X) :
    (∑ x ∈ Z, degree U M x) = ∑ f ∈ M, (Z ∩ univ.image f).card := by
  calc
    _ = ∑ x ∈ Z, ∑ f ∈ M, if x ∈ univ.image f then 1 else 0 := by
      simp [degree]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,sum_const]
      simp

omit [Fintype X] in
lemma degree_lower (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X)
    {d : ℕ} (hd : ∀ x ∈ Z, d ≤ degree U M x) :
    Z.card * d ≤ U.card * M.card := by
  calc
    _ = ∑ _x ∈ Z, d := by simp
    _ ≤ ∑ x ∈ Z, degree U M x := sum_le_sum hd
    _ ≤ ∑ _f ∈ M, U.card := by
      rw [incidence]
      refine sum_le_sum fun f _ => ?_
      exact (card_le_card inter_subset_right).trans
        (card_image_le.trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype X] in
lemma degree_upper (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X)
    (hhit : ∀ f ∈ M, (Z ∩ univ.image f).Nonempty)
    {d : ℕ} (hd : ∀ x ∈ Z, degree U M x ≤ d) :
    M.card ≤ Z.card * d := by
  calc
    _ = ∑ _f ∈ M, 1 := by simp
    _ ≤ ∑ x ∈ Z, degree U M x := by
      rw [incidence]
      exact sum_le_sum fun f hf => card_pos.mpr (hhit f hf)
    _ ≤ ∑ _x ∈ Z, d := sum_le_sum hd
    _ = _ := by simp

lemma degree_step (U : Finset X) (R : ℕ) {x y : X}
    {a : Perm X} (ha : a ∈ ball A W) (hfix : ∀ z ∈ F, a z = z) (hxy : a x = y) :
    degree U (configs A U F R) x ≤ degree U (configs A U F (W+R)) y := by
  unfold degree
  refine card_le_card_of_injOn (fun f : ↥U → X => a ∘ f) ?_ ?_
  · intro f hf
    obtain ⟨hf,hx⟩ := mem_filter.mp hf
    obtain ⟨g,hg,hg',rfl⟩ := mem_configs.mp hf
    refine mem_filter.mpr ⟨mem_configs.mpr ⟨a*g,mul_mem ha hg,?_,rfl⟩,?_⟩
    · intro z hz
      rw [Perm.mul_apply,hg' z hz,hfix z hz]
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u,hu,(congrArg a hu').trans hxy⟩
  · exact fun _ _ _ _ he => funext fun u => a.injective (congrFun he u)

omit [Fintype X] [DecidableEq X] in
lemma avoids_fixed {g : Perm X} (hfix : ∀ z ∈ F, g z = z) {x : X}
    (hx : x ∉ F) : g x ∉ F := by
  intro h
  exact hx ((g.injective (hfix (g x) h)) ▸ h)

lemma config_hits (hU : ∀ x ∈ U, x ∉ F)
    (hh : ∀ g ∈ ball A R, (∀ z ∈ F, g z = z) → ∃ x ∈ U, g x ∈ V) :
    ∀ f ∈ configs A U F R, ((V \ F) ∩ univ.image f).Nonempty := by
  intro f hf
  obtain ⟨g,hg,hg',rfl⟩ := mem_configs.mp hf
  obtain ⟨x,hx,hv⟩ := hh g hg hg'
  exact ⟨g x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv,avoids_fixed hg' (hU x hx)⟩,
    mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩⟩

end
end Seventeen

end

section

namespace Seventeen
open Finset Equiv WordBall
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {W k : ℕ}

lemma degree_start (A : Finset (Perm X)) (hu : 0 < U.card) (hU : ∀ x ∈ U, x ∉ F) :
    ∃ x ∉ F, 1 ≤ degree U (configs A U F 0) x := by
  obtain ⟨x,hx⟩ := card_pos.mp hu
  refine ⟨x,hU x hx,card_pos.mpr ?_⟩
  refine ⟨(fun u : ↥U => (u.val:X)),mem_filter.mpr ⟨?_,?_⟩⟩
  · exact mem_configs.mpr ⟨1,one_mem A _,fun _ _ => rfl,rfl⟩
  · exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩

end Seventeen

end

section

namespace Seventeen
open Real

noncomputable def steps (u n : ℕ) := 1 + ⌈(u:ℝ)*log n/log 2⌉₊

end Seventeen

end

section

namespace Seventeen
open Finset Equiv WordBall LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ}

def Routes (A : Finset (Perm X)) (k W : ℕ) : Prop :=
  ∀ x y : Tuple X k, ∃ g ∈ ball A W, onTuple k g x = y

theorem Routes.realize (h : Routes A k W) (hk : k ≤ Fintype.card X) (hF : F.card ≤ k)
    (g : Perm X) : ∃ a ∈ ball A W, ∀ z ∈ F, a z = g z := by
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ F) hF
    (by rwa [card_univ] : k ≤ (univ : Finset X).card)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  let x : Tuple X k := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨a,ha,he⟩ := h x (onTuple k g x)
  refine ⟨a,ha,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hT hz⟩
  have hu : a (e i).val = g (e i).val := DFunLike.congr_fun he i
  rwa [hi] at hu

theorem Routes.pin (h : Routes A k W) (hk : k ≤ Fintype.card X) (hF : F.card < k) :
    ∀ x ∉ F, ∀ y ∉ F, ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y := by
  intro x hx y hy
  obtain ⟨g,hg,he⟩ := h.realize hk
    ((card_insert_le x F).trans hF) (swap x y)
  refine ⟨g,hg,fun z hz => ?_,(he x (mem_insert_self _ _)).trans (swap_apply_left _ _)⟩
  exact (he z (mem_insert_of_mem hz)).trans
    (swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz)))

theorem Routes.succ (h : Routes A k W)
    (hm : ∀ F : Finset X, F.card = k → ∀ x ∉ F, ∀ y ∉ F, x ≠ y →
      ∃ g ∈ ball A R, (∀ z ∈ F, g z = z) ∧ g x = y) :
    Routes A (k+1) (W+R) := by
  intro x y
  let p := (Fin.succEmb k).trans x
  let q := (Fin.succEmb k).trans y
  obtain ⟨a,ha,he⟩ := h p q
  have hu (i : Fin k) : a (x i.succ) = y i.succ := DFunLike.congr_fun he i
  let F := univ.image q
  have hc : F.card = k := by unfold F; rw [card_image_of_injective _ q.injective,card_univ,Fintype.card_fin]
  have hx : a (x 0) ∉ F := by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    exact Fin.succ_ne_zero i (x.injective (a.injective ((hu i).trans hi)))
  have hy : y 0 ∉ F := by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    exact Fin.succ_ne_zero i (y.injective hi)
  have hb : ∃ b ∈ ball A R, (∀ z ∈ F, b z = z) ∧ b (a (x 0)) = y 0 := by
    by_cases hf : a (x 0) = y 0
    · exact ⟨1,one_mem _ _,fun _ _ => rfl,hf⟩
    · exact hm F hc _ hx _ hy hf
  obtain ⟨b,hb,hfix,h₀⟩ := hb
  rw [Nat.add_comm]
  refine ⟨b*a,mul_mem hb ha,Function.Embedding.ext ?_⟩
  intro i
  change b (a (x i)) = y i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i =>
    rw [hu i]
    exact hfix _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

omit [Fintype X] in
theorem pair_map {x y u v : X}
    (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y) (hu : u ∉ U) (hv : v ∉ U)
    (huv : u ≠ v) (hsize : F.card ≤ U.card) :
    ∃ p : Perm X, p x = u ∧ p y = v ∧ ∀ z ∈ F, p z ∈ U := by
  classical
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hsize
  obtain ⟨p,hp⟩ := Perm.exists_map_finset_eq F T he.symm
  have hz (z : X) (h : z ∈ F) : p z ∈ U := ht (hp ▸ mem_map.mpr ⟨z,h,rfl⟩)
  let q := swap (p x) u * p
  have hq : q x = u := swap_apply_left _ _
  have hqz (z : X) (h : z ∈ F) : q z ∈ U := by
    change swap (p x) u (p z) ∈ U
    rw [swap_apply_of_ne_of_ne (fun h' : p z = p x => hx (p.injective h' ▸ h))
      (fun h' : p z = u => hu (h' ▸ hz z h))]
    exact hz z h
  refine ⟨swap (q y) v * q,?_,swap_apply_left _ _,?_⟩
  · change swap (q y) v (q x) = u
    rw [swap_apply_of_ne_of_ne (fun h => hxy (q.injective h)) (fun h => huv (hq.symm.trans h)),hq]
  · intro z h
    change swap (q y) v (q z) ∈ U
    rw [swap_apply_of_ne_of_ne (fun h' : q z = q y => hy (q.injective h' ▸ h))
      (fun h' : q z = v => hv (h' ▸ hqz z h))]
    exact hqz z h

end Seventeen

end

section

namespace Seventeen
open Finset Equiv WordBall
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ} {x y x₀ y₀ : X}

noncomputable def positionLength (n W : ℕ) : ℕ := (1+⌊8*Real.log n⌋₊)*W

end Seventeen

end

section

namespace Seventeen
open Finset WordBall LowDegree Sixteen Equiv Real

noncomputable def factor (n : ℕ) : ℕ := 4 + 2*⌊8*log n⌋₊

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U V : Finset X} {k K W R : ℕ} {x₀ y₀ : X}

lemma Routes.mono (h : Routes A k W) (hr : W ≤ R) : Routes A k R := by
  intro x y
  obtain ⟨g,hg,he⟩ := h x y
  exact ⟨g,ball_mono hr hg,he⟩

end Seventeen

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem power_fixes (h : Perm V) (x : V) (m : ℕ) :
    (h^m) x = x ↔ orderOf (h.cycleOf x) ∣ m := by
  rw [← h.cycleOf_pow_apply_self x m,orderOf_dvd_iff_pow_eq_one]
  by_cases hx : h x = x
  · simp [(h.cycleOf_eq_one_iff).mpr hx]
  · exact ((h.isCycle_cycleOf hx).pow_eq_one_iff'
      (show h.cycleOf x x ≠ x by rwa [h.cycleOf_apply_self])).symm

theorem period_le (h : Perm V) (x : V) : orderOf (h.cycleOf x) ≤ Fintype.card V := by
  by_cases hx : h x = x
  · rw [(h.cycleOf_eq_one_iff).mpr hx,orderOf_one]
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  · rw [(h.isCycle_cycleOf hx).orderOf]
    exact card_le_univ _

theorem period_dvd (h : Perm V) (x : V) : orderOf (h.cycleOf x) ∣ orderOf h :=
  h.orderOf_cycleOf_dvd_orderOf x

theorem period_class (h : Perm V) (m : ℕ) (x : V) (hx : x ∉ (h^m).support) :
    orderOf (h.cycleOf x) ≤
      ((((h^m).support)ᶜ).filter fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)).card := by
  by_cases he : h x = x
  · have hmem : x ∈ (((h^m).support)ᶜ).filter
        (fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)) :=
      mem_filter.mpr ⟨mem_compl.mpr hx,rfl⟩
    exact le_trans (by rw [(h.cycleOf_eq_one_iff).mpr he,orderOf_one] : orderOf (h.cycleOf x) ≤ 1)
      (card_pos.mpr ⟨x,hmem⟩)
  · refine (h.isCycle_cycleOf he).orderOf.le.trans (card_le_card ?_)
    intro y hy
    have hy' := (Perm.mem_support_cycleOf_iff.mp hy).1.cycleOf_eq
    have hd := (power_fixes h x m).mp (Perm.notMem_support.mp hx)
    have hdy : orderOf (h.cycleOf y) ∣ m := by rw [← hy']; exact hd
    exact mem_filter.mpr ⟨mem_compl.mpr (Perm.notMem_support.mpr
      ((power_fixes h y m).mpr hdy)),congrArg orderOf hy'.symm⟩

end Seventeen

end

end BabaiDiameter
