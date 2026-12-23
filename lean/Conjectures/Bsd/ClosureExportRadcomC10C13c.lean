import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC06Ext2
import Conjectures.Bsd.ClosureExportRadcomC10C13
import Conjectures.Bsd.ClosureExportRadcomC10C13b

/-!
BSD desk C10C13c: continuation of C10C13b toward StageA.

Carrier: closedness of a linear inequality under all positive perturbations
(source C04/Diagonal/Mesh.lean:42, le_of_mult_eps; inlined Mathlib-only).

Exported pieces:
* Stack.unique / Stack.single / Stack.plus (Cat/Stack/Plus.lean) over the
  C02 Sheet.Stack;
* Ob.colsStack / Ob.cols / Ob.Col / oneCol / colsCol / columnShell
  (C09/Chart/Column.lean) with Col.total / inc / pr / plus / rebase / asWord;
* Chart.lat / Chart.single / Chart.rebase / Chart.unword
  (C11/World/Word.lean);
* Words with Words.letter; Quat data interface (C11/World/Probe.lean);
* generic GridBase and the word coordinate / label equivalences of
  C11/Word/Equiv.lean (unary / rename / split / append / pair / group).

Blocked and disclosed in REPORT_c10c13c.md: Grid / Reindex / IsProd /
WordGrid (need Ob.Hom ring + Algebra KB End, the EC torsion Gamma and
Selector), reTen / splitTen / wordRename / wordSplit (need Tensor.Weave),
Quat.probe / words / letter (need combine / HMat.quad), Raw (QEuler, Beta,
Law), StageA.
-/

noncomputable section

open scoped Classical BigOperators

namespace Conjectures.Bsd

/-- Closedness of a linear inequality under all positive perturbations
(source C04/Diagonal/Mesh.lean:42, le_of_mult_eps). -/
theorem ClosureExportRadcomC10C13c (x y C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  by_contra hxy
  have hlt : y < x := lt_of_not_ge hxy
  have hx0 : 0 < x - y := sub_pos.mpr hlt
  have hε : 0 < (x - y) / (2 * (|C| + 1)) := by positivity
  have hh := h _ hε
  have hb : C * ((x - y) / (2 * (|C| + 1))) ≤ (x - y) / 2 := by
    have h1 : C * ((x - y) / (2 * (|C| + 1))) ≤ |C| * ((x - y) / (2 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : |C| * ((x - y) / (2 * (|C| + 1))) ≤ (x - y) / 2 := by
      have he : |C| * ((x - y) / (2 * (|C| + 1))) = (|C| * (x - y)) / (2 * (|C| + 1)) := by ring
      rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg C, hx0]
    linarith
  linarith

end Conjectures.Bsd

/-! ### C02 stack layer: singleton and binary sum (Cat/Stack/Plus.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03

namespace Stack

variable {C : Sheet} {ι κ : Type*}

/-- Singleton stack: only the Unique index. -/
def unique (ι : Type*) [Unique ι] (X : C.Ob) : C.Stack ι :=
  letI := Fintype.ofFinite ι
  ofElem (fun _ => X) X (fun _ => X.id) (fun _ => X.id)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun i j x => by
      rw [if_pos (Subsingleton.elim i j)]
      exact C.pr_self X (C.pr_mem X x))
    (fun x => by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact C.pr_self X (C.pr_mem X x))

/-- Stack on a single object, indexed by Unit. -/
def single (X : C.Ob) : C.Stack Unit := unique Unit X

variable [Unique ι] (X : C.Ob)

@[simp] theorem unique_total : (unique ι X).total = X := rfl
@[simp] theorem unique_part : (unique ι X).part = fun _ => X := rfl
@[simp] theorem unique_inc : (unique ι X).inc = fun _ => X.id := rfl
@[simp] theorem unique_pr : (unique ι X).pr = fun _ => X.id := rfl

@[simp] theorem single_total : (single X).total = X := rfl
@[simp] theorem single_part : (single X).part = fun _ => X := rfl
@[simp] theorem single_inc : (single X).inc = fun _ => X.id := rfl
@[simp] theorem single_pr : (single X).pr = fun _ => X.id := rfl

end Stack

/-! ### Binary sum of stacks -/

namespace Stack

open Arr

variable {C : Sheet} {ι κ : Type*}

private theorem fst_inl (X Y : C.Ob) (y : C.El) : C.fst X Y (C.inl X Y y) = C.pr X y := by
  have h := C.fst_pair X Y y 0
  simpa using h

private theorem fst_inr (X Y : C.Ob) (y : C.El) : C.fst X Y (C.inr X Y y) = 0 := by
  have h := C.fst_pair X Y 0 y
  simpa using h

private theorem snd_inl (X Y : C.Ob) (x : C.El) : C.snd X Y (C.inl X Y x) = 0 := by
  have h := C.snd_pair X Y x 0
  simpa using h

private theorem snd_inr (X Y : C.Ob) (y : C.El) : C.snd X Y (C.inr X Y y) = C.pr Y y := by
  have h := C.snd_pair X Y 0 y
  simpa using h

variable [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

/-- Binary sum of stacks. -/
def plus : C.Stack (ι ⊕ κ) :=
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  ofElem (Sum.elim s.part t.part) (s.total.plus t.total)
    (Sum.elim (fun i => Arr.comp (s.total.inl t.total) (s.inc i))
      (fun j => Arr.comp (s.total.inr t.total) (t.inc j)))
    (Sum.elim (fun i => Arr.comp (s.pr i) (s.total.fst t.total))
      (fun j => Arr.comp (t.pr j) (s.total.snd t.total)))
    (fun i => by cases i with
      | inl i => exact ⟨(s.inc_on i).src, rfl⟩
      | inr j => exact ⟨(t.inc_on j).src, rfl⟩)
    (fun i => by cases i with
      | inl i => exact ⟨rfl, (s.pr_on i).tgt⟩
      | inr j => exact ⟨rfl, (t.pr_on j).tgt⟩)
    (fun i j x => by
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          show s.pr i (C.fst s.total t.total (C.inl s.total t.total (s.inc j x))) = _
          rw [fst_inl]
          have hmem : (s.inc j) x ∈ C.fiber s.total := by
            have h := C.tgt_rule (s.inc j).good x
            rwa [(s.inc_on j).tgt] at h
          rw [C.pr_self s.total hmem, s.pr_inc_apply i j x]
          simp
        | inr j =>
          show s.pr i (C.fst s.total t.total (C.inr s.total t.total (t.inc j x))) = _
          rw [fst_inr]
          have hzero : s.pr i 0 = 0 := map_zero (Arr.run (s.pr i))
          rw [hzero, if_neg (by simp)]
      | inr i =>
        cases j with
        | inl j =>
          show t.pr i (C.snd s.total t.total (C.inl s.total t.total (s.inc j x))) = _
          rw [snd_inl]
          have hzero : t.pr i 0 = 0 := map_zero (Arr.run (t.pr i))
          rw [hzero, if_neg (by simp)]
        | inr j =>
          show t.pr i (C.snd s.total t.total (C.inr s.total t.total (t.inc j x))) = _
          rw [snd_inr]
          have hmem : (t.inc j) x ∈ C.fiber t.total := by
            have h := C.tgt_rule (t.inc j).good x
            rwa [(t.inc_on j).tgt] at h
          rw [C.pr_self t.total hmem, t.pr_inc_apply i j x]
          simp)
    (fun x => by
      rw [Fintype.sum_sum_type]
      change (∑ i : ι, C.inl s.total t.total (s.inc i (s.pr i (C.fst s.total t.total x))))
          + (∑ j : κ, C.inr s.total t.total (t.inc j (t.pr j (C.snd s.total t.total x))))
          = (s.total.plus t.total).id x
      have h1 : (∑ i : ι, C.inl s.total t.total (s.inc i (s.pr i (C.fst s.total t.total x))))
          = C.inl s.total t.total (s.total.id (C.fst s.total t.total x)) := by
        rw [← map_sum (C.inl s.total t.total)
          (fun i => s.inc i (s.pr i (C.fst s.total t.total x))) Finset.univ, s.sum_inc_pr_apply]
      have h2 : (∑ j : κ, C.inr s.total t.total (t.inc j (t.pr j (C.snd s.total t.total x))))
          = C.inr s.total t.total (t.total.id (C.snd s.total t.total x)) := by
        rw [← map_sum (C.inr s.total t.total)
          (fun j => t.inc j (t.pr j (C.snd s.total t.total x))) Finset.univ, t.sum_inc_pr_apply]
      rw [h1, h2]
      have hf : s.total.id (C.fst s.total t.total x) = C.fst s.total t.total x :=
        C.pr_self s.total (C.tgt_rule (s.total.fst t.total).good x)
      have hs2 : t.total.id (C.snd s.total t.total x) = C.snd s.total t.total x :=
        C.pr_self t.total (C.tgt_rule (s.total.snd t.total).good x)
      rw [hf, hs2]
      exact C.pair_fst_snd s.total t.total x)

@[simp] theorem plus_total : (s.plus t).total = s.total.plus t.total := rfl
@[simp] theorem plus_part : (s.plus t).part = Sum.elim s.part t.part := rfl
@[simp] theorem plus_inc :
    (s.plus t).inc = Sum.elim (fun i => Arr.comp (s.total.inl t.total) (s.inc i))
      (fun j => Arr.comp (s.total.inr t.total) (t.inc j)) := rfl
@[simp] theorem plus_pr :
    (s.plus t).pr = Sum.elim (fun i => Arr.comp (s.pr i) (s.total.fst t.total))
      (fun j => Arr.comp (t.pr j) (s.total.snd t.total)) := rfl

end Stack

end Conjectures.Bsd.SeedC03.Sheet

/-! ### Columns and the column shell (C09/Chart/Column.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC10C13b

namespace Ob

variable {C : Sheet} {G : Sheet}

/-- Stack structure of a finite column object. -/
def colsStack (X : C.Ob) (ι : Type*) [Finite ι] : C.Stack ι := stack fun _ => X

/-- Object of columns indexed by ι with values in X. -/
def cols (X : C.Ob) (ι : Type*) [Finite ι] : C.Ob := (X.colsStack ι).total

@[simp] theorem colsStack_total (X : C.Ob) (ι : Type*) [Finite ι] :
    (X.colsStack ι).total = X.cols ι := rfl

/-- Finite column frame on X: a finite index set with a stack presentation. -/
structure Col (X : G.Ob) where
  I : Type
  [finite : Finite I]
  stack : G.Stack I
  part (i) : stack.part i = X

instance colFinite {G : Sheet} {X : G.Ob} (A : X.Col) : Finite A.I := A.finite

namespace Col

variable {X : G.Ob}

/-- Total object of a column frame. -/
abbrev total (A : X.Col) : G.Ob := A.stack.total

/-- Inclusion of a column. -/
abbrev inc (A : X.Col) : A.I → G.Arr := A.stack.inc

/-- Projection onto a column. -/
abbrev pr (A : X.Col) : A.I → G.Arr := A.stack.pr

lemma inc_on (A : X.Col) (i : A.I) : Arr.On (A.inc i) X A.total :=
  ⟨(A.stack.inc_on i).src.trans (A.part i), (A.stack.inc_on i).tgt⟩

lemma pr_on (A : X.Col) (i : A.I) : Arr.On (A.pr i) A.total X :=
  ⟨(A.stack.pr_on i).src, (A.stack.pr_on i).tgt.trans (A.part i)⟩

/-- Sum of two column frames. -/
def plus (A B : X.Col) : X.Col where
  I := A.I ⊕ B.I
  stack := A.stack.plus B.stack
  part := fun
    | .inl i => A.part i
    | .inr i => B.part i

@[simp] lemma plus_total (A B : X.Col) : (A.plus B).total = A.total.plus B.total := rfl

/-- Rebase a column frame along an equality of objects. -/
def rebase {W X : G.Ob} (h : W = X) (A : W.Col) : X.Col where
  I := A.I
  stack := A.stack
  part i := (A.part i).trans h

/-- Reinterpret a column frame on the unary word as a frame on the letter. -/
def asWord {C : Sheet} [C.Tensor] {W : C.Ob} (A : W.Col) : (W.word Unit).Col :=
  A.rebase W.word_unary.symm

end Col

variable (X : G.Ob)

/-- Single-column frame. -/
def oneCol : X.Col where
  I := Unit
  stack := Stack.single X
  part _ := rfl

/-- Frame with all columns equal to X. -/
def colsCol (ι : Type) [Finite ι] : X.Col where
  I := ι
  stack := X.colsStack ι
  part _ := rfl

/-- The shell of column frames of X. -/
abbrev columnShell : Shell G where
  F := X.Col
  Ok _ := True
  η := fun A => A.total
  plus := fun A B => A.plus B
  ok_plus _ _ := trivial
  eta_plus _ _ := rfl

@[simp] lemma oneCol_total : X.oneCol.total = X := rfl
@[simp] lemma oneCol_inc (i : Unit) : X.oneCol.inc i = X.id := rfl
@[simp] lemma oneCol_pr (i : Unit) : X.oneCol.pr i = X.id := rfl

@[simp] lemma colsCol_total (ι : Type) [Finite ι] : (X.colsCol ι).total = X.cols ι := rfl

variable {X}

@[simp] lemma columnShell_eta (A : X.Col) : X.columnShell.η A = A.total := rfl
@[simp] lemma columnShell_plus (A B : X.Col) : X.columnShell.plus A B = A.plus B := rfl

end Ob

end Conjectures.Bsd.SeedC03.Sheet

/-! ### Chart restrictions and column rebasing (C11/World/Word.lean) -/

namespace Conjectures.Bsd.SeedC10C13b

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob

namespace Chart

variable {G : Sheet} {C : Sheet} {S : Shell G} {V : Type*} {W X : C.Ob}

/-- Degree on the cut lattice at an object. -/
abbrev lat (c : Chart S V) (A : S.F) : Deg (Lat (S.η A)) V :=
  (c.D A).comap Subtype.val

/-- Restriction of a column chart to the single-column frame. -/
abbrev single (c : Chart W.columnShell V) : Deg (Lat W) V :=
  c.lat W.oneCol

/-- Rebase a column chart along an equality of objects. -/
def rebase (h : W = X) (c : Chart W.columnShell V) : Chart X.columnShell V where
  D A := c.D (A.rebase h.symm)

/-- Reinterpret a chart on the unary word as a chart on the letter. -/
def unword [C.Tensor] (c : Chart (W.word Unit).columnShell V) :
    Chart W.columnShell V :=
  c.rebase W.word_unary

theorem unword_D [C.Tensor] (c : Chart (W.word Unit).columnShell V) (A : W.Col) :
    c.unword.D A = c.D A.asWord := rfl

end Chart

end Conjectures.Bsd.SeedC10C13b

/-! ### Words and Quat data interface (C11/World/Word.lean, Probe.lean) -/

namespace Conjectures.Bsd.SeedC10C13c

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC10C13b

/-- Basic scalar-data API on columns of words. -/
structure Words {C : Sheet} [C.Tensor] (W : C.Ob) (U : Type) where
  chart {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (I → U) → Chart (W.word I).columnShell ℝ

namespace Words

variable {C : Sheet} [C.Tensor] {W : C.Ob} {U : Type}

/-- Unary specialization. -/
def letter (w : Words W U) (u : U) : Chart W.columnShell ℝ :=
  (w.chart (fun _ : Unit => u)).unword

end Words

/-- Matrix-valued quaternion chart data on arbitrary words. -/
structure Quat {C : Sheet} [C.Tensor] (W : C.Ob) (σ : Type) where
  chart (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart (W.word I).columnShell (HMat (I × σ))

/-- Joint indexing set: lane first, then torsion parameter tuple.
(Generic form; source fixes Γ := C11EC.Γ = aux.tors.) -/
abbrev GridBase (Γ I Λ : Type) := Λ × (I → Γ)

end Conjectures.Bsd.SeedC10C13c

/-! ### Word coordinate and label equivalences (C11/Word/Equiv.lean) -/

namespace Conjectures.Bsd.SeedC10C13c

namespace Word

variable {I J K : Type*}

section Rename
variable (e : J ≃ I) (α : Type*)

def renameCoord : J × α ≃ I × α := e.prodCongr (.refl α)

def renameLabel : (I → α) ≃ (J → α) := e.symm.arrowCongr (.refl α)

theorem renameCoord_apply (p : J × α) :
    renameCoord e α p = (e p.1, p.2) := rfl
@[simp] theorem renameLabel_apply (l : I → α) (j : J) :
    renameLabel e α l j = l (e j) := rfl

theorem renameCoord_symm : (renameCoord e α).symm = renameCoord e.symm α := rfl
theorem renameLabel_symm : (renameLabel e α).symm = renameLabel e.symm α := rfl

end Rename

section Unary
variable (α : Type*)

def unaryCoord : α ≃ Unit × α := (Equiv.uniqueProd α Unit).symm

def unaryLabel : (Unit → α) ≃ α := Equiv.funUnique Unit α

theorem unaryCoord_apply (x : α) : unaryCoord α x = ((), x) := rfl
theorem unaryLabel_apply (l : Unit → α) : unaryLabel α l = l () := rfl

theorem unaryCoord_symm_apply (p : Unit × α) : (unaryCoord α).symm p = p.2 := rfl
theorem unaryLabel_symm_apply (x : α) (i) : (unaryLabel α).symm x i = x := rfl

end Unary

section Split
variable (e : J ⊕ K ≃ I) (α : Type*)

def splitCoord : (J × α) ⊕ (K × α) ≃ I × α :=
  (Equiv.sumProdDistrib J K α).symm.trans (renameCoord e α)

def splitLabel : (I → α) ≃ (J → α) × (K → α) :=
  (renameLabel e α).trans (Equiv.sumArrowEquivProdArrow J K α)

theorem splitCoord_inl (p : J × α) :
    splitCoord e α (.inl p) = (e (.inl p.1), p.2) := rfl
theorem splitCoord_inr (p : K × α) :
    splitCoord e α (.inr p) = (e (.inr p.1), p.2) := rfl
@[simp] theorem splitLabel_fst (l : I → α) (j : J) :
    (splitLabel e α l).1 j = l (e (.inl j)) := rfl
@[simp] theorem splitLabel_snd (l : I → α) (k : K) :
    (splitLabel e α l).2 k = l (e (.inr k)) := rfl

@[simp] theorem splitLabel_symm_inl (l : (J → α) × (K → α)) (j : J) :
    (splitLabel e α).symm l (e (.inl j)) = l.1 j :=
  congrArg (fun p => p.1 j) ((splitLabel e α).apply_symm_apply l)
@[simp] theorem splitLabel_symm_inr (l : (J → α) × (K → α)) (k : K) :
    (splitLabel e α).symm l (e (.inr k)) = l.2 k :=
  congrArg (fun p => p.2 k) ((splitLabel e α).apply_symm_apply l)

end Split

section Append
variable (e : J ⊕ Unit ≃ I) (α : Type*)

def appendCoord : (J × α) ⊕ α ≃ I × α :=
  (Equiv.sumCongr (.refl _) (unaryCoord α)).trans (splitCoord e α)

def appendLabel : (I → α) ≃ (J → α) × α :=
  (splitLabel e α).trans (Equiv.prodCongr (.refl _) (unaryLabel α))

theorem appendCoord_inl (p : J × α) :
    appendCoord e α (.inl p) = (e (.inl p.1), p.2) := rfl
theorem appendCoord_inr (x : α) :
    appendCoord e α (.inr x) = (e (.inr ()), x) := rfl
@[simp] theorem appendLabel_fst (l : I → α) (j : J) :
    (appendLabel e α l).1 j = l (e (.inl j)) := rfl
@[simp] theorem appendLabel_snd (l : I → α) :
    (appendLabel e α l).2 = l (e (.inr ())) := rfl

@[simp] theorem appendLabel_symm_inl (l : (J → α) × α) (j : J) :
    (appendLabel e α).symm l (e (.inl j)) = l.1 j :=
  congrArg (fun p => p.1 j) ((appendLabel e α).apply_symm_apply l)
@[simp] theorem appendLabel_symm_inr (l : (J → α) × α) :
    (appendLabel e α).symm l (e (.inr ())) = l.2 :=
  congrArg (fun p => p.2) ((appendLabel e α).apply_symm_apply l)

end Append

section Pair
variable (e : Unit ⊕ Unit ≃ I) (α : Type*)

def pairCoord : α ⊕ α ≃ I × α :=
  (Equiv.sumCongr (unaryCoord α) (unaryCoord α)).trans (splitCoord e α)

def pairLabel : (I → α) ≃ α × α :=
  (splitLabel e α).trans (Equiv.prodCongr (unaryLabel α) (unaryLabel α))

theorem pairCoord_inl (x : α) : pairCoord e α (.inl x) = (e (.inl ()), x) := rfl
theorem pairCoord_inr (x : α) : pairCoord e α (.inr x) = (e (.inr ()), x) := rfl
@[simp] theorem pairLabel_fst (l : I → α) : (pairLabel e α l).1 = l (e (.inl ())) := rfl
@[simp] theorem pairLabel_snd (l : I → α) : (pairLabel e α l).2 = l (e (.inr ())) := rfl

@[simp] theorem pairLabel_symm_inl (l : α × α) :
    (pairLabel e α).symm l (e (.inl ())) = l.1 :=
  congrArg (fun p => p.1) ((pairLabel e α).apply_symm_apply l)
@[simp] theorem pairLabel_symm_inr (l : α × α) :
    (pairLabel e α).symm l (e (.inr ())) = l.2 :=
  congrArg (fun p => p.2) ((pairLabel e α).apply_symm_apply l)

end Pair

section Group
variable (e : J × K ≃ I) (α : Type*)

def groupCoord : (J × (K × α)) ≃ I × α :=
  (Equiv.prodAssoc J K α).symm.trans (Equiv.prodCongr e (.refl α))

def groupLabel : (I → α) ≃ (J → K → α) :=
  (renameLabel e α).trans (Equiv.curry J K α)

theorem groupCoord_apply (p : J × (K × α)) :
    groupCoord e α p = (e (p.1, p.2.1), p.2.2) := rfl
@[simp] theorem groupLabel_apply (l : I → α) (j : J) (k : K) :
    groupLabel e α l j k = l (e (j, k)) := rfl

theorem groupCoord_symm_apply (p : I × α) :
    (groupCoord e α).symm p = ((e.symm p.1).1, (e.symm p.1).2, p.2) := rfl
@[simp] theorem groupLabel_symm_apply (l : J → K → α) (i : I) :
    (groupLabel e α).symm l i = l (e.symm i).1 (e.symm i).2 := rfl

end Group

end Word

end Conjectures.Bsd.SeedC10C13c
