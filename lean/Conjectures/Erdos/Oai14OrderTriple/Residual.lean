import Conjectures.Erdos.Oai14OrderTriple.LiveRows
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Isolate two distinguished coordinates inside a finite set.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
abbrev Others (a b : I) := {i : I // i ≠ a ∧ i ≠ b}
abbrev PairRest (a b : I) := (Unit ⊕ Unit) ⊕ Others a b

def pairIndex (hab : a ≠ b) : PairRest a b ≃ I where
  toFun := Sum.elim (Sum.elim (fun _ => a) (fun _ => b)) Subtype.val
  invFun i := if hi : i = a then .inl (.inl ()) else if hj : i = b then .inl (.inr ())
    else .inr ⟨i,hi,hj⟩
  left_inv := by
    rintro ((_ | _) | ⟨i,hi,hj⟩) <;> simp [*,Ne.symm hab]
  right_inv := by intro i; by_cases hi : i = a <;> by_cases hj : i = b <;> simp_all

def groupPair (K : Type) [Field K] (f : Ω → I → ℕ) (a b : I) :=
  ((scalar K Unit (fun ω => f ω a)).plus (scalar K Unit (fun ω => f ω b))).plus
    (Space.plain K (fun ω (i : Others a b) => f ω i.val))

def Same.groupPair (K : Type) [Field K] (f : Ω → I → ℕ) (hab : a ≠ b) :
    Same (Exchange.groupPair K f a b) (Space.plain K f) where
  e := pairIndex hab
  ord := by rintro _ ((_ | _)|_) <;> rfl
  face := by
    intro ω i j
    change fromBlocks (fromBlocks 1 0 0 1) 0 0 1 i j =
      (1 : Matrix I I K) (pairIndex hab i) (pairIndex hab j)
    rw [fromBlocks_one,fromBlocks_one]
    simp [Matrix.one_apply]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Composing inside a tied left summand while keeping the right summand fixed.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
variable {y₀ y₁ : I ⊕ J → ℤ}
def Step.tied {X : Space K Ω U} {L L' : Space K Ω I} {W : Space K Ω J}
    (A : Step X (L.plus W) y₀ D) (B : Step L L' (fun i => y₁ (.inl i)) E)
    (he : 0 ≤ E) (hc : (Fintype.card (I ⊕ J):ℝ) ≤ exp w)
    (hy : ∀ i j, y₀ (.inl i) = y₀ (.inl j)) (hm : ∀ i j, y₁ i ≤ y₁ j → y₀ i ≤ y₀ j) :
    Step X (L'.plus W) y₁ (D+E+w) := by
  have hu : Sum.elim (fun i => y₁ (.inl i)) (fun j => y₁ (.inr j)) = y₁ := by
    funext i; cases i <;> rfl
  let R := (B.pair (Step.refl W (fun j => y₁ (.inr j)) he)).stamp y₁
    (by rw [hu]; exact fun _ _ h => h)
  refine A.refine R hc ?_
  intro ω i j k l hij hk hl
  have h₁ : y₀ i = y₀ k := by
    rcases i with i|i <;> rcases k with k|k
    · exact hy i k
    · exact (hk rfl).elim
    · exact (hk rfl).elim
    exact congrArg _ (show (Sum.inr i : I ⊕ J) = _ from
      congrArg Sum.inr (of_not_not fun h => hk (one_apply_ne h)))
  have h₂ : y₀ l = y₀ j := by
    rcases l with l|l <;> rcases j with j|j
    · exact hy l j
    · exact (hl rfl).elim
    · exact (hl rfl).elim
    exact congrArg _ (show (Sum.inr l : I ⊕ J) = _ from
      congrArg Sum.inr (of_not_not fun h => hl (one_apply_ne h)))
  rw [← h₁,h₂]
  exact hm _ _ hij

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A min and max operation on any two tied coordinates.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
def Step.orderPair (A : Step Y (Space.plain K f) s D)
    (he : 0 ≤ E) (hc : (Fintype.card I:ℝ) ≤ exp w)
    (hs : s a = s b) (ht : t a < t b) (hm : ∀ i j, t i ≤ t j → s i ≤ s j)
    (ha : ∀ ω, f' ω a = min (f ω a) (f ω b))
    (hb : ∀ ω, f' ω b = max (f ω a) (f ω b))
    (hf : ∀ ω k, k ≠ a → k ≠ b → f' ω k = f ω k) :
    Step Y (Space.plain K f') t (D+E+w) := by
  have hab : a ≠ b := ne_of_apply_ne t ht.ne
  let e := pairIndex hab
  let Z : Step Y (groupPair K f a b) (s ∘ e) D :=
    A.pull (Same.refl _) (Same.groupPair K f hab) (fun _ _ h => h)
  let W := (Step.compare K Unit he ha hb).stamp (fun i => t (e (.inl i))) (by
    rintro (i|i) (j|j) h
    · exact le_rfl
    · exact zero_le_one
    · exact (ht.not_ge h).elim
    exact le_rfl)
  have hc' : (Fintype.card (PairRest a b):ℝ) ≤ exp w := by rw [Fintype.card_congr e]; exact hc
  let Z' : Step Y (groupPair K f' a b) (t ∘ e) (D+E+w) := by
    have hrest : (fun ω (i : Others a b) => f' ω i.val) =
        (fun ω (i : Others a b) => f ω i.val) :=
      funext fun ω => funext fun i => hf _ _ i.property.1 i.property.2
    unfold groupPair
    rw [hrest]
    exact Z.tied W he hc' (by rintro (i|i) (j|j); exact rfl; exact hs; exact hs.symm; exact rfl)
      (fun i j h => hm _ _ h)
  apply Z'.pull (Same.refl _) (Same.groupPair K f' hab).symm
  intro i j hij
  change t (e (e.symm i)) ≤ t (e (e.symm j))
  rwa [e.apply_symm_apply,e.apply_symm_apply]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A family with one exceptional entry per slot, either above or below the common value.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
variable {lo hi : Ω → ℕ} {owner : Ω → I} {r₀ j : I} {L : Finset I} {side : Bool}
def markedOne (lo hi : Ω → ℕ) (owner : Ω → I) (ω : Ω) (i : I) :=
  if i = owner ω then hi ω else lo ω
def gatherAt (owner : Ω → I) (r₀ : I) (L : Finset I) (ω : Ω) :=
  if owner ω ∈ L then r₀ else owner ω

def respects (side : Bool) (lo hi : Ω → ℕ) :=
  if side then ∀ ω, lo ω ≤ hi ω else ∀ ω, hi ω ≤ lo ω

def earlier (side : Bool) (r₀ j : I) := if side then j else r₀
def later (side : Bool) (r₀ j : I) := if side then r₀ else j

omit [Fintype I] in
lemma rare_same (ω : Ω) (k : I) (h₁ : k ≠ earlier side r₀ j) (h₂ : k ≠ later side r₀ j) :
    markedOne lo hi (gatherAt owner r₀ (insert j L)) ω k =
    markedOne lo hi (gatherAt owner r₀ L) ω k := by
  have h : k ≠ r₀ ∧ k ≠ j := by cases side <;> simp_all [earlier,later]
  by_cases he : owner ω = j
  · by_cases hl : j ∈ L <;> simp [markedOne,gatherAt,he,hl,h.1,h.2]
  unfold markedOne
  rw [show gatherAt owner r₀ (insert j L) ω = gatherAt owner r₀ L ω by simp [gatherAt,he]]

omit [Fintype I] in
lemma rare_move (hn : r₀ ≠ j) (hs : respects side lo hi) (ω : Ω) :
    let a := earlier side r₀ j
    let b := later side r₀ j
    let f := markedOne lo hi (gatherAt owner r₀ L) ω
    let f' := markedOne lo hi (gatherAt owner r₀ (insert j L)) ω
    f' a = min (f a) (f b) ∧ f' b = max (f a) (f b) := by
  by_cases he : owner ω = j
  · by_cases hl : j ∈ L <;> cases side <;> simp [respects] at hs <;>
      simp [earlier,later,markedOne,gatherAt,he,hl,hn,hn.symm,
        min_eq_left (hs ω),min_eq_right (hs ω),max_eq_left (hs ω),max_eq_right (hs ω)]
  have hne : j ≠ gatherAt owner r₀ L ω := by unfold gatherAt; split <;> exact Ne.symm (by assumption)
  have heq : gatherAt owner r₀ (insert j L) ω = gatherAt owner r₀ L ω := by simp [gatherAt,he]
  cases side <;> simp [respects] at hs <;>
    simp only [earlier,later,Bool.false_eq_true,ite_false,ite_true,markedOne,heq,hne] <;>
    split <;> simp [hs ω]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Fold the exceptional coordinate into a fixed distinguished one.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
variable {lo hi : Ω → ℕ} {owner : Ω → I} {r₀ j : I} {L : Finset I} {side : Bool}
def splitLabel (s : I → ℤ) (side : Bool) (j i : I) :=
  2*s i + if i = j then (if side then -1 else 1) else 0

omit [Fintype I] in
lemma split_mono (s : I → ℤ) (side : Bool) (j : I) :
    ∀ i k, splitLabel s side j i ≤ splitLabel s side j k → s i ≤ s k := by
  intro i k h
  unfold splitLabel at h
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> split_ifs at h <;> omega

lemma sort_subset (K : Type) [Field K] [NumberField K] (hc : (Fintype.card I:ℝ) ≤ exp w)
    (r₀ : I) (owner : Ω → I) (hs : respects side lo hi) (L : Finset I) (hr : r₀ ∉ L) :
    ∃ s : I → ℤ, (∀ i, i ∉ L → s i = 0) ∧
      Nonempty (Step (Space.plain K (markedOne lo hi owner))
        (Space.plain K (markedOne lo hi (gatherAt owner r₀ L))) s (L.card*w)) := by
  induction L using Finset.induction_on with
  | empty =>
    have h : gatherAt owner r₀ ∅ = owner := by funext ω; simp [gatherAt]
    rw [h]
    exact ⟨0,fun _ _ => rfl,⟨Step.refl _ _ (by simp)⟩⟩
  | @insert j L hj ih =>
    rw [mem_insert,not_or] at hr
    obtain ⟨s,hs₀,⟨A⟩⟩ := ih hr.2
    refine ⟨splitLabel s side j,?_,?_⟩
    · intro i hi
      rw [mem_insert,not_or] at hi
      simp [splitLabel,hi.1,hs₀ i hi.2]
    have h := rare_move (owner:=owner) (L:=L) hr.1 hs
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨(A.orderPair (a:=earlier side r₀ j) (b:=later side r₀ j)
      (E:=0) le_rfl hc ?_ ?_ (split_mono s side j)
      (fun ω => (h ω).1) (fun ω => (h ω).2) (fun ω k => rare_same ω k)).weaken (by simp)⟩
    · cases side <;> simp [earlier,later,hs₀ _ hj,hs₀ _ hr.2]
    cases side <;> simp [earlier,later,splitLabel,hs₀ _ hj,hs₀ _ hr.2,hr.1]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Concentrate exceptions in a predetermined coordinate for every slot at once.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
variable {lo hi : Ω → ℕ} {owner : Ω → I} {r₀ j : I} {L : Finset I} {side : Bool}
lemma arrange_rare (K : Type) [Field K] [NumberField K] (r₀ : I) (owner : Ω → I)
    (hs : respects side lo hi)
    (hw : 0 ≤ w) (hc : (Fintype.card I:ℝ) ≤ exp w) (hD : Fintype.card I * w ≤ D) :
    ∃ s : I → ℤ,
      Nonempty (Step (Space.plain K (markedOne lo hi owner))
        (Space.plain K (markedOne lo hi (fun _ => r₀))) s D) := by
  obtain ⟨s,_,⟨A⟩⟩ := sort_subset K hc r₀ owner hs (univ.erase r₀) (notMem_erase _ _)
  have he : gatherAt owner r₀ (univ.erase r₀) = fun _ => r₀ := by
    funext ω; by_cases h : owner ω = r₀ <;> simp [gatherAt,h]
  rw [he] at A
  exact ⟨s,⟨A.weaken ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hw).trans hD)⟩⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Run independent sorts on each fibre of a quotient and transport the result back.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {a b : I} {f f' h : Ω → I → ℕ} {s t : I → ℤ}
variable {lo hi : Ω → ℕ} {owner : Ω → I} {r₀ j : I} {L : Finset I} {side : Bool}
abbrev PartOf (χ : I → J) (u : J) := {i : I // χ i = u}
def insidePart (f : Ω → I → ℕ) (χ : I → J) (u : J) (ω : Ω) (i : PartOf χ u) := f ω i

def putBack (χ : I → J) : (Σ u, PartOf χ u) ≃ I where
  toFun p := p.snd.val
  invFun i := ⟨χ i,⟨i,rfl⟩⟩
  left_inv := by rintro ⟨u,⟨i,hi⟩⟩; subst u; rfl
  right_inv _ := rfl

def Same.inside (K : Type) [Field K] (f : Ω → I → ℕ) (χ : I → J) :
    Same (Space.family fun u => Space.plain K (insidePart f χ u)) (Space.plain K f) where
  e := putBack χ
  ord _ _ := rfl
  face := by
    intro ω i j
    let P := Σ u, PartOf χ u
    have he := congrArg (fun A : Matrix P P K => A i j)
      (blockDiagonal'_one (m':=fun u => PartOf χ u))
    exact he.trans (by simp [Space.plain,Matrix.one_apply])

lemma sort_by_part (K : Type) [Field K] [NumberField K] (χ : I → J)
    (h : ∀ u, ∃ t : PartOf χ u → ℤ, Nonempty (Step (Space.plain K (insidePart f χ u))
      (Space.plain K (insidePart f' χ u)) t D)) :
    ∃ t : I → ℤ, Nonempty (Step (Space.plain K f) (Space.plain K f') t D) := by
  choose t B using h
  let A := Step.many (fun u => (B u).some)
  exact ⟨whole t ∘ (putBack χ).symm,
    ⟨A.pull (Same.inside _ _ _).symm (Same.inside _ _ _).symm (fun _ _ h => h)⟩⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Allocate exactly the dyadic copies of the binary core, leaving the other subtree for carries.
-/
noncomputable section
namespace OrderTriple.Realization
open OrderTriple.Tree Real Finset
open scoped Classical
def complete : ℕ → Layout
  | 0 => .tip
  | d+1 => .join (complete d) (complete d)

lemma complete_card (d : ℕ) : Fintype.card (complete d).Loc = 2^d := by
  induction d with
  | zero => change Fintype.card Unit = _; simp
  | succ d ih =>
    change Fintype.card ((complete d).Loc ⊕ (complete d).Loc) = _
    rw [Fintype.card_sum,ih,pow_succ,mul_two]

lemma complete_depth (d : ℕ) (i : (complete d).Loc) : (complete d).depth i = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (complete d).Loc ⊕ (complete d).Loc at i
    cases i with
    | inl i => exact congrArg (·+1) (ih i)
    | inr i => exact congrArg (·+1) (ih i)

def comb : ℕ → Layout
  | 0 => .tip
  | k+1 => .join .tip (comb k)

lemma comb_card (k : ℕ) : Fintype.card (comb k).Loc = k+1 := by
  induction k with
  | zero => change Fintype.card Unit = _; simp
  | succ k ih =>
    change Fintype.card (Unit ⊕ (comb k).Loc) = _
    rw [Fintype.card_sum,ih,Fintype.card_unit,add_comm]

def plant (T : Layout) : ℕ → Layout
  | 0 => T
  | d+1 => .join (complete d) (plant T d)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
An explicit leaf indexing with the prescribed block of equal shares.
-/
noncomputable section
namespace OrderTriple.Realization
open OrderTriple.Tree Real Finset
open scoped Classical
variable {I : Type} [Fintype I] {T : Layout} {Z d : ℕ}
omit [Fintype I] in
lemma planted (e : I ≃ T.Loc) (d : ℕ) :
    ∃ a : (Fin (2^d-1) ⊕ I) ≃ (plant T d).Loc,
      ∀ i, (plant T d).depth (a (.inl i)) = d := by
  induction d with
  | zero =>
    let a : (Fin (2^0-1) ⊕ I) ≃ (plant T 0).Loc :=
      (Equiv.emptySum (Fin 0) I).trans e
    exact ⟨a,fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨r,hr⟩ := ih
    let a := Fintype.equivOfCardEq (α:=Fin (2^(d+1)-1))
      (β:=(complete d).Loc ⊕ Fin (2^d-1)) (by
        rw [Fintype.card_sum,complete_card,Fintype.card_fin,Fintype.card_fin,pow_succ]
        have h : 0 < 2^d := by positivity
        omega)
    let g := ((Equiv.sumCongr a (Equiv.refl I)).trans (Equiv.sumAssoc ..)).trans
        (Equiv.sumCongr (Equiv.refl _) r)
    refine ⟨g,?_⟩
    intro i
    change (Layout.join (complete d) (plant T d)).depth ((Equiv.sumCongr (Equiv.refl (complete d).Loc) r)
      ((Equiv.sumAssoc (complete d).Loc (Fin (2^d-1)) I) (.inl (a i)))) = _
    cases a i with
    | inl j => exact congrArg (·+1) (complete_depth d j)
    | inr k => exact congrArg (·+1) (hr k)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Reserve one subtree for a finite index set and all remaining leaves for binary boosts.
-/
noncomputable section
namespace OrderTriple.Realization
open OrderTriple.Tree Real Finset
open scoped Classical
variable {I : Type} [Fintype I] {T : Layout} {Z d : ℕ}
structure LeafMap (Z : ℕ) (I : Type) where
  tree : Layout
  addr : (Fin Z ⊕ I) ≃ tree.Loc
  weight : ∀ i : Fin Z, tree.share (addr (.inl i)) = 1/((Z:ℝ)+1)

lemma leaf_count (L : LeafMap Z I) :
    Fintype.card L.tree.Loc = Z + Fintype.card I := by
  rw [← Fintype.card_congr L.addr,Fintype.card_sum,Fintype.card_fin]

lemma leaf_map (I : Type) [Fintype I] [Nonempty I] (d : ℕ) :
    Nonempty (LeafMap (2^d-1) I) := by
  let T := comb (Fintype.card I - 1)
  have h : Fintype.card I = Fintype.card T.Loc := by
    unfold T; rw [comb_card,Nat.sub_add_cancel Fintype.card_pos]
  obtain ⟨e,he⟩ := planted (Fintype.equivOfCardEq h) d
  refine ⟨⟨_,e,fun i => ?_⟩⟩
  rw [Layout.share,he,div_pow,one_pow]
  have ht : 1 ≤ (2:ℕ)^d := Nat.succ_le_of_lt (by positivity)
  rw [Nat.cast_sub ht,Nat.cast_pow,Nat.cast_one,sub_add_cancel]
  norm_num

end OrderTriple.Realization
end
