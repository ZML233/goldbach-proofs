import Conjectures.Erdos.Oai14OrderTriple.Calibration
import Conjectures.Erdos.Oai14OrderTriple.Discrepancy

/-
SPDX-License-Identifier: Apache-2.0
Selection over finite priming histories, with a reserve offset for each future column.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
structure Act (K S A : Type) [Field K] [NumberField K] where
  sym : A → S
  mat : Matrix A A (𝓞 K)
  depth : A → ℝ
  score : A → ℝ

structure History (K S J : Type) [Field K] [NumberField K] where
  word : J → ℕ → S
  count : J → ℕ
  mat : Matrix J J (𝓞 K)
  depth : J → ℝ
  score : J → ℝ

structure Menu (K S A : Type) [Field K] [NumberField K] where
  defaultSym : S
  reserve : A → ℕ
  allowed : ℕ → Act K S A → Prop

def History.root (K : Type) [Field K] [NumberField K] (s : S) : History K S Unit where
  word _ _ := s
  count _ := 0
  mat := 1
  depth := 0
  score := 0

def post (f : ℕ → S) (l : ℕ) (s : S) : ℕ → S := Function.update f l s

def History.attach (X : History K S J) (r : A → ℕ) (l : ℕ) (a : Act K S A) :
    History K S (J × A) where
  word y := post (X.word y.1) l (a.sym y.2)
  count := paired X.count r
  mat := X.mat ⊗ₖ a.mat
  depth := paired X.depth a.depth
  score := paired X.score a.score

inductive Built (U : Menu K S A) :
    ℕ → {J : Type} → [Fintype J] → [Nonempty J] → [DecidableEq J] → History K S J → Prop
  | root : Built U 0 (History.root K U.defaultSym)
  | step [Fintype A] [Nonempty A] [DecidableEq A] {l : ℕ} {J : Type}
      [Fintype J] [Nonempty J] [DecidableEq J] {X : History K S J} {a : Act K S A} :
      Built U l X → U.allowed l a → Built U (l+1) (X.attach U.reserve l a)

structure Office (K S : Type) [Field K] [NumberField K] (q : ℕ) (I : Sector) where
  C : PriceSystem K
  panel : ℕ → (ℕ → S) → ℕ → Panel K q I
  rent : ℕ → (ℕ → S) → ℕ → ℝ
  base : ℝ
  reserve : ℝ
  floor : ℝ
  top : ℝ

namespace Office
variable (O : Office K S q I)
def raw (o : ℕ) := O.base-o*O.reserve
def net (o m : ℕ) := finrank ℚ K*(O.raw o-log m)
def desk (l o : ℕ) (X : History K S J) := fun j => O.panel l (X.word j) (o+X.count j)
def quote (l o m : ℕ) (X : History K S J) :=
  fun j => O.rent l (X.word j) (o+X.count j) + q*I.mass*(O.top*(finrank ℚ K*log m))

def value (l o m : ℕ) (X : History K S J) :=
  gap O.C (O.desk l o X) m O.top X.mat (O.quote l o m X)
    (raised (O.net o m) X.score) (raised O.floor X.depth)

end Office

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Unused positions contribute an identity tensor factor and adjust the available width.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}

namespace Office
variable (O : Office K S q I)

def penalty (o : ℕ) := -(finrank ℚ K * (o:ℝ)*O.reserve)

def pad (X : History K S J) (r : R → ℕ) : History K S (J × R) where
  word y := X.word y.1
  count := paired X.count r
  mat := X.mat ⊗ₖ (1 : Matrix R R (𝓞 K))
  depth y := X.depth y.1
  score := paired X.score (O.penalty ∘ r)

lemma net_add (o m k : ℕ) : O.net (o+k) m = O.net o m + O.penalty k := by
  simp only [net,raw,penalty,Nat.cast_add]
  ring

lemma value_pad (pr : Profiles) (l o m : ℕ) (X : History K S J) (r : R → ℕ) :
    O.value l o m (O.pad X r) = 𝔼 i, O.value l (o+r i) m X := by
  unfold value
  rw [show (O.pad X r).mat = X.mat ⊗ₖ (1 : Matrix R R (𝓞 K)) from rfl,gap_split pr]
  refine expect_congr rfl fun i _ => ?_
  have hc (j : J) : o + (O.pad X r).count (j,i) = o+r i+X.count j := by
    simp only [pad,paired]
    omega
  have he : slice (O.desk l o (O.pad X r)) i = O.desk l (o+r i) X := by
    funext j
    simp only [slice,desk,hc]
    rfl
  rw [he]
  congr 1
  · funext j
    simp only [quote,hc]
    rfl
  · funext j
    simp only [raised,pad,paired,Function.comp_apply,O.net_add]
    ring

def idle (r : A → ℕ) (sym : A → S) [DecidableEq A] : Act K S A :=
  ⟨sym,1,0,O.penalty ∘ r⟩
end Office

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Move a newly activated factor past all the remaining identity factors.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}

def exchange (J R A : Type) : (J × R) × A ≃ (J × A) × R where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)

lemma Office.transposed (O : Office K S q I) (l o m : ℕ) (X : History K S J)
    (r : R → ℕ) (s : A → ℕ) (a : Act K S A) :
    O.value (l+1) o m ((O.pad X r).attach s l a) =
      O.value (l+1) o m (O.pad (X.attach s l a) r) := by
  have he (x : (J × R) × A) :
      ((O.pad X r).attach s l a).count x =
        (O.pad (X.attach s l a) r).count (exchange J R A x) := by
    simp only [exchange,Equiv.coe_fn_mk,pad,History.attach,paired]
    omega
  unfold value
  apply gap_congr _ (exchange J R A)
  · intro x
    simp only [desk,he]
    rfl
  · rintro ⟨⟨j,i⟩,k⟩ ⟨⟨j',i'⟩,k'⟩
    simp only [History.attach,pad,exchange,Equiv.coe_fn_mk,Matrix.kronecker_apply]
    ring
  · intro x
    simp only [quote,he]
    rfl
  · intro x
    simp only [History.attach,pad,exchange,Equiv.coe_fn_mk,raised,paired]
    ring
  · intro x; rfl

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Unchosen letters sample only a reserve count. Expose the next such letter as a separate factor.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}

def stockpile (δ : A → ℕ) (k : ℕ) (w : Fin k → A) := ∑ i, δ (w i)

omit [Fintype A] in
lemma stockpile_bound {δ : A → ℕ} (h : ∀ i, δ i ≤ 1) (w : Fin k → A) :
    stockpile δ k w ≤ k := by
  simpa [stockpile] using sum_le_sum (s:=univ) (fun i _ => h (w i))

lemma tail_average (δ : A → ℕ) (k : ℕ) (f : ℕ → ℝ) :
    (𝔼 w, f (stockpile δ (k+1) w)) = 𝔼 w, 𝔼 i, f (stockpile δ k w + δ i) := by
  rw [expect_comm]
  symm
  refine Eq.trans ?_ (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => A))
    (fun p => f (stockpile δ k p.2 + δ p.1)) (fun w => f (stockpile δ (k+1) w)) ?_)
  · rw [← univ_product_univ,expect_product]
  rintro ⟨a,y⟩
  simp only [stockpile,Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [add_comm]

lemma Office.next_value [DecidableEq A] (pr : Profiles) (O : Office K S q I) (X : History K S J)
    (r : A → ℕ) (a : Act K S A) (m l k : ℕ) :
    O.value (l+1) 0 m ((O.pad X (stockpile r k)).attach r l a) =
      𝔼 w, O.value (l+1) (stockpile r k w) m (X.attach r l a) := by
  rw [O.transposed,O.value_pad pr]
  simp only [zero_add]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A common new symbol has no depth increment in the basic extension.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}

def History.record (X : History K S J) (l : ℕ) (s : S) : History K S J :=
  { X with word := fun j => post (X.word j) l s }

namespace Office
variable (O : Office K S q I)
lemma idle_split [DecidableEq A] (pr : Profiles) (X : History K S J)
    (l o m : ℕ) (δ : A → ℕ) (sym : A → S) :
    O.value (l+1) o m (X.attach δ l (O.idle δ sym)) =
      𝔼 i, O.value (l+1) (o+δ i) m (X.record l (sym i)) := by
  unfold value
  rw [show (X.attach δ l (O.idle δ sym)).mat = X.mat ⊗ₖ (1 : Matrix A A (𝓞 K))
    from rfl,gap_split pr]
  refine expect_congr rfl fun i _ => ?_
  have hc (j : J) : o+(X.attach δ l (O.idle δ sym)).count (j,i) =
      o+δ i+(X.record l (sym i)).count j := by
    simp only [History.attach,History.record,paired]
    omega
  have he : slice (O.desk (l+1) o (X.attach δ l (O.idle δ sym))) i =
      O.desk (l+1) (o+δ i) (X.record l (sym i)) := by
    funext j
    simp only [slice,desk,hc]
    rfl
  rw [he]
  congr 1
  · funext j
    simp only [quote,hc]
    rfl
  · funext j
    simp only [raised,History.attach,History.record,idle,paired,Function.comp_apply,O.net_add]
    ring
  · funext j
    simp only [raised,History.attach,History.record,idle,paired,Pi.zero_apply,add_zero]

end Office

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Average the discrepancy over prefixes and over the reserve counts of inactive letters.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {N F : ℕ} [Nonempty A] [DecidableEq A] [NeZero F]
  {μ : Fin F → ℕ} {b c τ : ℝ}

lemma expect_move [Nonempty J] {f g : J → ℝ}
    (h : ∀ j, f j ≤ g j + ε) : (𝔼 j, f j) ≤ (𝔼 j, g j) + ε := by
  have hh := expect_le_expect (s:=univ) (f:=f) (g:=fun j => g j + ε) (fun j _ => h j)
  rwa [expect_add_distrib,Fintype.expect_const] at hh

namespace Office
variable (O : Office K S q I) (U : Menu K S A) (μ : Fin F → ℕ)

def potential (l k : ℕ) (X : History K S J) :=
  𝔼 i : Fin F, 𝔼 w, O.value l (stockpile U.reserve k w) (μ i) X

def extension (l k : ℕ) (X : History K S J) (a : Act K S A) :=
  𝔼 i : Fin F, O.value (l+1) 0 (μ i) ((O.pad X (stockpile U.reserve k)).attach U.reserve l a)

omit [Nonempty A] [NeZero F] in
lemma extend_eq (pr : Profiles) (X : History K S J) (a : Act K S A) :
    O.extension U μ l k X a = O.potential U μ (l+1) k (X.attach U.reserve l a) :=
  by
    unfold extension potential
    refine expect_congr rfl fun i _ => ?_
    exact O.next_value pr X U.reserve a (μ i) l k

omit [NeZero F] in
lemma idle_point (pr : Profiles) (sym : A → S)
    (hf : ∀ i, U.reserve i ≤ 1)
    (h : ∀ o ≤ k+1, ∀ i,
      O.value l o m X ≤ O.value (l+1) o m (X.record l (sym i)) + ε) :
    (𝔼 w, O.value l (stockpile U.reserve (k+1) w) m X) ≤
      O.value (l+1) 0 m ((O.pad X (stockpile U.reserve k)).attach U.reserve l
        (O.idle U.reserve sym)) + ε := by
  rw [O.next_value pr,tail_average U.reserve k (fun o => O.value l o m X)]
  simp only [O.idle_split pr]
  exact expect_move fun w => expect_move fun i =>
    h _ (Nat.add_le_add (stockpile_bound hf w) (hf i)) i

end Office

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Data used for selecting one stage before the next matrix and candidate are specified.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {N F : ℕ} [Nonempty A] [DecidableEq A] [NeZero F]
  {μ : Fin F → ℕ} {b c τ : ℝ}

structure Contest (O : Office K S q I) (U : Menu K S A) (μ : Fin F → ℕ)
    (N : ℕ) (b c ε : ℝ) : Prop where
  reserve (i : A) : U.reserve i ≤ 1
  initial (o : ℕ) (i : Fin F) : o ≤ N → b ≤ O.value 0 o (μ i) (History.root K U.defaultSym)
  terminal {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {X : History K S J} :
    Built U N X → ∀ i, O.value N 0 (μ i) X ≤ c
  gain {l o : ℕ} {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
    {X : History K S J} {a : Act K S A} :
    l < N → Built U l X → U.allowed l a → l+o ≤ N → ∀ i j,
      O.value l o (μ i) X ≤ O.value (l+1) o (μ i) (X.record l (a.sym j)) + ε

structure Selected (O : Office K S q I) (U : Menu K S A) (μ : Fin F → ℕ)
    (N : ℕ) (ε : ℝ) where
  l : ℕ
  k : ℕ
  size : l+1+k = N
  idx : Type
  [fin : Fintype idx]
  [ne : Nonempty idx]
  [dec : DecidableEq idx]
  history : History K S idx
  built : Built U l history
  chosen (a : Act K S A) : U.allowed l a →
    O.extension U μ l k history a ≤
      O.extension U μ l k history (O.idle U.reserve a.sym) + ε

namespace Contest

omit [DecidableEq A] in
lemma begin (h : Contest O U μ N b c ε) :
    b ≤ O.potential U μ 0 N (History.root K U.defaultSym) :=
  le_expect univ_nonempty fun i _ => le_expect univ_nonempty fun w _ =>
    h.initial _ i (stockpile_bound h.reserve w)

omit [DecidableEq A] in
lemma finish [Nonempty J] [DecidableEq J] (h : Contest O U μ N b c ε)
    (hx : Built U N X) : O.potential U μ N 0 X ≤ c := by
  refine expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun w _ => ?_
  simpa [stockpile] using h.terminal hx i

lemma retained [Nonempty J] [DecidableEq J] (h : Contest O U μ N b c ε)
    (pr : Profiles) (hs : l+1+k = N) (hx : Built U l X) (ha : U.allowed l a) :
    O.potential U μ l (k+1) X ≤ O.extension U μ l k X (O.idle U.reserve a.sym) + ε :=
  expect_move fun i => O.idle_point U pr _ h.reserve fun o ho j =>
    h.gain (by omega) hx ha (by omega) i j

end Contest

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Termination of strict discrepancy increases gives simultaneous control of all extensions.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {N F : ℕ} [Nonempty A] [DecidableEq A] [NeZero F]
  {μ : Fin F → ℕ} {b c τ : ℝ}

lemma Contest.select (h : Contest O U μ N b c ε) (pr : Profiles)
    (ht : c < b + N*τ) : Nonempty (Selected O U μ N (τ+ε)) := by
  by_contra hc
  have go (l : ℕ) (hl : l ≤ N) :
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (_ : DecidableEq J)
        (X : History K S J), Built U l X ∧ b+l*τ ≤ O.potential U μ l (N-l) X := by
    induction l with
    | zero =>
      refine ⟨Unit,inferInstance,inferInstance,inferInstance,_,Built.root,?_⟩
      simpa using h.begin
    | succ l ih =>
      obtain ⟨J,_,_,_,X,hx,hv⟩ := ih (by omega)
      let k := N-(l+1)
      have hs : l+1+k = N := by dsimp [k]; omega
      have hn : ¬ ∀ a, U.allowed l a →
          O.extension U μ l k X a ≤ O.extension U μ l k X (O.idle U.reserve a.sym) + (τ+ε) :=
        fun f => hc ⟨{l:=l,k:=k,size:=hs,idx:=J,history:=X,built:=hx,chosen:=f}⟩
      push Not at hn
      obtain ⟨a,ha,he⟩ := hn
      rw [O.extend_eq U μ pr X a] at he
      have hp := h.retained pr hs hx ha
      rw [show N-l = k+1 by omega] at hv
      refine ⟨J × A,inferInstance,inferInstance,inferInstance,X.attach U.reserve l a,
        hx.step ha,?_⟩
      change b + (↑(l+1) : ℝ)*τ ≤ O.potential U μ (l+1) k (X.attach U.reserve l a)
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [he,hp,hv]
  obtain ⟨J,_,_,_,X,hx,hv⟩ := go N le_rfl
  rw [Nat.sub_self] at hv
  exact ht.not_ge (hv.trans (h.finish hx))

namespace Selected
variable (s : Selected O U μ N ε)
instance : Fintype s.idx := s.fin
instance : Nonempty s.idx := s.ne
instance : DecidableEq s.idx := s.dec

abbrev index := s.idx × (Fin s.k → A)
def priming : History K S s.index := O.pad s.history (stockpile U.reserve s.k)

omit [Nonempty A] [NeZero F] in
lemma comparison {a : Act K S A} (ha : U.allowed s.l a) :
    (𝔼 i, O.value (s.l+1) 0 (μ i) (s.priming.attach U.reserve s.l a)) ≤
    (𝔼 i, O.value (s.l+1) 0 (μ i)
      (s.priming.attach U.reserve s.l (O.idle U.reserve a.sym))) + ε :=
  s.chosen a ha

end Selected

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A balanced factor changes the tensor predictor only by its own row increments.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {N F : ℕ} [Nonempty A] [DecidableEq A] [NeZero F]
  {μ : Fin F → ℕ} {b c τ : ℝ}

def Act.equalMean (a : Act K S A) (O : Office K S q I) (δ : A → ℕ) :=
  (𝔼 i, a.score i) = 𝔼 i, O.penalty (δ i)

def Act.forecast (a : Act K S A) (b : ℝ) :=
  ∑ i, a.depth i * (b + a.score i)

omit [DecidableEq A] [Nonempty A] in
lemma Act.forecast_avg [Nonempty J] (a : Act K S A) (w : J → ℝ) (b : ℝ) :
    (𝔼 j, 𝔼 i, a.depth i * (b+w j+a.score i)) =
      a.forecast (b+𝔼 j, w j) / Fintype.card A := by
  rw [expect_comm,forecast,← Fintype.expect_eq_sum_div_card]
  refine expect_congr rfl fun i _ => ?_
  simp only [← Finset.mul_expect,expect_add_distrib,Fintype.expect_const]

lemma Act.change_avg [Nonempty J] {δ : A → ℕ}
    (ha : a.equalMean O δ) (X : History K S J) (l m : ℕ) :
    (𝔼 j, raised O.floor (X.attach δ l a).depth j *
      raised (O.net 0 m) (X.attach δ l a).score j) =
    (𝔼 j, raised O.floor (X.attach δ l (O.idle δ a.sym)).depth j *
      raised (O.net 0 m) (X.attach δ l (O.idle δ a.sym)).score j) +
    a.forecast (O.net 0 m + 𝔼 j, X.score j) / Fintype.card A := by
  rw [← forecast_avg]
  simp only [← univ_product_univ,expect_product,History.attach,Office.idle,raised,paired,
    Pi.zero_apply,Function.comp_apply,add_zero]
  rw [← expect_add_distrib]
  refine expect_congr rfl fun j _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [← add_assoc,add_mul,← add_assoc]
  unfold equalMean at ha
  simp only [expect_add_distrib,← Finset.mul_expect,Fintype.expect_const,ha]
  ring

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Subtract the unchanged prior and base price to compare the measured and predicted increments.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {N F : ℕ} [Nonempty A] [DecidableEq A] [NeZero F]
  {μ : Fin F → ℕ} {b c τ : ℝ}

def Office.fee (O : Office K S q I) (l m : ℕ) (X : History K S J) :=
  O.C.C.cost (survey (O.desk l 0 X) m O.top X.mat (raised O.floor X.depth))

def Office.increase (O : Office K S q I) (X : History K S J) (l m : ℕ)
    (δ : A → ℕ) (a : Act K S A) :=
  (O.fee (l+1) m (X.attach δ l a) -
    O.fee (l+1) m (X.attach δ l (O.idle δ a.sym))) / (q*I.mass*Fintype.card J)

lemma Office.delta [Nonempty J] [NeZero q] {δ : A → ℕ}
    (ha : a.equalMean O δ) (X : History K S J) (l m : ℕ) :
    O.increase X l m δ a - a.forecast (O.net 0 m + 𝔼 j, X.score j) =
      Fintype.card A *
      (O.value (l+1) 0 m (X.attach δ l a) -
        O.value (l+1) 0 m (X.attach δ l (O.idle δ a.sym))) := by
  have he : O.quote (l+1) 0 m (X.attach δ l (O.idle δ a.sym)) =
      O.quote (l+1) 0 m (X.attach δ l a) := rfl
  simp only [Office.value,gap,balance,measure,he,Act.change_avg ha X l m,
    Fintype.card_prod,Nat.cast_mul,Office.increase,Office.fee]
  have hi := I.mass_pos
  have hj : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hl : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

omit [NeZero F] in
lemma Selected.upper [NeZero q] (s : Selected O U μ N ε)
    (ha : U.allowed s.l a) (he : a.equalMean O U.reserve) :
    (𝔼 i, (O.increase s.priming s.l (μ i) U.reserve a -
      a.forecast (O.net 0 (μ i) + 𝔼 j, s.priming.score j))) ≤ Fintype.card A * ε := by
  simp only [Office.delta he,← Finset.mul_expect,expect_sub_distrib]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (s.comparison ha)) (Nat.cast_nonneg _)

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
An abstract specification of the geometry and the local data at each level.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
  {Y : RowData K J} {L : Register K J α} {V : RowData K A} {M : Register K A β}
  {v : FinPlace K} {g : Rate} {B : ℝ}

structure Press (K S : Type) [Field K] [NumberField K] where
  v : FinPlace K
  n : ℕ
  pos : 0 < n
  size : ℕ → S → ℝ
  region : ℕ → Arc → Prop
  marks : ℕ → S → Arc → Gal(K/ℚ) → ℕ → Prop
  separated {a b : ℕ} {E F : Arc} : a < b → region a E → region b F →
    ¬ Overlaps v.resPrime E F

def Press.gain (P : Press K S) (l : ℕ) (w : ℕ → S) :=
  ∑ a ∈ range l, P.size a (w a)

lemma Press.next (P : Press K S) (l : ℕ) (w : ℕ → S) (s : S) :
    P.gain (l+1) (post w l s) = P.gain l w + P.size l s := by
  simp only [gain,sum_range_succ,post,Function.update_self]
  exact congrArg (· + P.size l s) (sum_congr rfl fun _ ha =>
    by rw [Function.update_of_ne (mem_range.mp ha).ne])

structure Authorized (P : Press K S) (O : Office K S q I) (r : A → ℕ)
    (g : Rate) (B : ℝ) (l : ℕ) (a : Act K S A) (Y : RowData K A) (M : Register K A β)
    [DecidableEq A] : Prop where
  bool (i : A) : r i ≤ 1
  equal : a.equalMean O r
  valid : Y.Valid
  mat : Y.mat = a.mat
  depth : Y.depth = a.depth
  height (i : A) : a.depth i ∈ Set.Icc 0 (g.r 1)
  size (i : A) : Y.size i = -(r i : ℝ)*O.reserve + P.size l (a.sym i)
  price : slope Y M P.n = a.score
  bound (i : A) (σ) : |Y.len σ i| ≤ B
  legal : Legal P.v.resPrime M.arc
  applies : M.Applies P.v P.n Y
  region (x : β) : P.region l (M.arc x)
  marked (x : β) (σ) (k : ℕ) (i : A) : M.tag x σ k i → P.marks l (a.sym i) (M.arc x) σ k

structure Carries (P : Press K S) (O : Office K S q I) (g : Rate) (B : ℝ) (l k : ℕ)
    (X : History K S J) (Y : RowData K J) (L : Register K J α) [Nonempty J] [DecidableEq J] :
    Prop where
  counts (j : J) : X.count j ≤ l+k
  valid : Y.Valid
  mat : Y.mat = X.mat
  depth : Y.depth = X.depth
  height (j : J) : X.depth j ∈ Set.Icc 0 (l*g.r 1)
  size (j : J) : Y.size j = -(X.count j : ℝ)*O.reserve + P.gain l (X.word j)
  price : slope Y L P.n = X.score
  average : (𝔼 j, X.score j) = 𝔼 j, O.penalty (X.count j)
  bound (j : J) (σ) : |Y.len σ j| ≤ (l+k : ℕ)*B
  narrow : Narrow g l X.depth
  legal : Legal P.v.resPrime L.arc
  applies : L.Applies P.v P.n Y
  region (x : α) : ∃ i < l, P.region i (L.arc x)
  marked (x : α) (σ) (k : ℕ) (j : J) : L.tag x σ k j →
    ∃ i < l, P.marks i (X.word j i) (L.arc x) σ k

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A family of packets with equal decrements in raw width.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}

structure Ladder (V : Terrace F Z G Y ρ L ξ ν m₀) where
  u : ℕ → ℕ
  rich (o : ℕ) : V.Rich (u o)
  base : ℝ
  reserve : ℝ
  raw (o : ℕ) : o ≤ m₀ → S.baseWidth (u o) = base - o*reserve
  C : PriceSystem K
  floor : ℝ
  top : ℝ

namespace Ladder
variable {V} (R : Ladder V)
def unit (l : ℕ) (x : ℕ → Pick ν n) (o : ℕ) :=
  V.packet x (R.rich o) (min_le_right l m₀)
def office : Office K (Pick ν n) q I where
  C := R.C
  panel l x o := (R.unit l x o).panel
  rent l x o := (R.unit l x o).rent
  base := R.base
  reserve := R.reserve
  floor := R.floor
  top := R.top

lemma unit_eq (hl : l ≤ m₀) (x : ℕ → Pick ν n) (o : ℕ) :
    R.unit l x o = V.packet x (R.rich o) hl := by
  unfold unit
  simp only [min_eq_left hl]

omit [NeZero q] in
lemma run_post (V : Terrace F Z G Y ρ L ξ ν m₀) (x : ℕ → Pick ν n) (s : Pick ν n)
    (ha : a ≤ l) : V.run (post x l s) a = V.run x a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [run,run,ih (by omega),post,Function.update_of_ne (Nat.lt_of_succ_le ha).ne]

omit [NeZero q] in
lemma build_eq {c c' : Load K T q} (hc : Suited c F) (hc' : Suited c' F)
    (he : c = c') : hc.build = hc'.build := by subst c; rfl

lemma unit_post (hl : l ≤ m₀) (x : ℕ → Pick ν n) (s : Pick ν n) (o : ℕ) :
    R.unit l (post x l s) o = R.unit l x o := by
  rw [R.unit_eq hl,R.unit_eq hl]
  apply build_eq
  rw [product,product,run_post V x s le_rfl]
end Ladder

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Locate all the usable marker layers and compute the normalized size of a step.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)

omit [NeZero q]
def region (l : ℕ) (E : Arc) := l < m₀ ∧
  Lands Z (blocks T K α n ν (V.level l)) (blocks T K α n ν (V.level l+1)) E

lemma region_disjoint (ha : a < j) (h₁ : V.region a E) (h₂ : V.region j E') :
    ¬ Overlaps p₀ E E' := by
  have hl : V.level j + 1 ≤ V.level a := by
    have hj := h₂.1
    unfold level
    omega
  exact fun h => (h₂.2.mono le_rfl (blocks_mono hl)).before h₁.2 h.symm

def marked (l : ℕ) (s : Pick ν n) (E : Arc) (σ : Gal(K/ℚ)) (k : ℕ) :=
  ∃ y : T.Loc → ℕ, (∑ i, y i) = k+1 ∧
    ∀ i, y i = 0 ∨ (y i = 1 ∧ E ∈ V.slab (V.level l) s (i,σ))

def press (hv : v₀.resPrime = p₀) : Press K (Pick ν n) where
  v := v₀
  n := Fintype.card T.Loc
  pos := Fintype.card_pos
  size l s := (∑ i, amount (V.slab (V.level l) s) i) / finrank ℚ K
  region := V.region
  marks := V.marked
  separated := by
    intro a j E E' h h₁ h₂
    rw [hv]
    exact V.region_disjoint h h₁ h₂

lemma press_gain (x : ℕ → Pick ν n) (l : ℕ) :
    finrank ℚ K * (V.press hv).gain l x = ∑ i, amount (V.bands x l) i := by
  induction l with
  | zero => simp [Press.gain,bands,amount]
  | succ a ih =>
    have hp : (finrank ℚ K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    unfold Press.gain at ih ⊢
    rw [sum_range_succ,mul_add,ih,bands]
    simp only [amount_add,sum_add_distrib,press,mul_div_cancel₀ _ hp]

lemma retained (x : ℕ → Pick ν n) (ha : a < l) {σ : Gal(K/ℚ)}
    (he : E ∈ V.slab (V.level a) (x a) (i,σ)) : E ∈ V.bands x l (i,σ) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [bands,Pi.add_apply,Multiset.mem_add]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with h|h
    · subst l; exact Or.inr he
    · exact Or.inl (ih h)

end Terrace

end OrderTriple.Placement
end
