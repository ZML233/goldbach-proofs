import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13d
import Conjectures.Bsd.ClosureExportRadcomC10C13c
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC06Ext10
import Conjectures.Bsd.ClosureExportRadcomC06Ext8

/-!
BSD desk C10C13e: Weave / tensor permutations and the Word-with-Integral layer.

Carrier: triangle_step (source C04/Diagonal/Mesh.lean:71), inlined
Mathlib-only: a one-dimensional integrated step estimate for
(y - x) * max (t - x) 0 minus half the difference of squared hinges.

Exported pieces:
* List.ten / Finset.ten, Arr.pick / Arr.into / Arr.inv (total choices as in
  Cat/Sub.lean), Route, weave with typing, Weave structure with group and
  canonical Weave.of (Cat/Weave/Defs.lean, Cat/Tensor/Perm.lean);
* Ob.reTen / splitTen / groupTen / groupTen' with source/target and typing
  lemmas;
* Ob.wordRename / wordSplit / wordGroup with typing lemmas (C11/World/Word.lean);
* Chart.Rational / pole / Integral / Tight / Isom and Chart.Columns, Chart.row
  (C09/Chart/Defs.lean, C09/Chart/Column.lean);
* Grid.Integral and its rebase lemma; WordGrid.Valid; WordGrid.Integral with
  Valid.integral; GridRich definition (C11/WordGrid/Defs.lean, Integral.lean).

Blocked and disclosed in REPORT_c10c13e.md: Weave.Good / Hom / zip / IsRect /
rect, Route completeness and weave.iso, Arr.inv inverse laws, Chart.repart /
Columns laws, WordGrid.Valid constructors (unary/rename/split/append/pair/group
witnesses), Grid.Integral.repart, WordGrid.Integral.pull/group, and any
existence of a WordGrid / GridRich witness (UP / ultrafilter layer).
-/

noncomputable section

open scoped Classical BigOperators
open Set Topology

namespace Conjectures.Bsd

/-- Hinge-squared step bound (source C04/Diagonal/Mesh.lean:71,
triangle_step, inlined Mathlib-only). -/
theorem ClosureExportRadcomC10C13e {x y t : ℝ} (h : x ≤ y) :
    (y - x) * max (t - x) 0 -
      ((max (t - x) 0)^2 - (max (t - y) 0)^2) / 2 ≤ (y - x)^2 / 2 := by
  rcases le_total (t - x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith : t - y ≤ 0)]
    linear_combination sq_nonneg (y - x) / 2
  rw [max_eq_left hx]
  rcases le_total (t - y) 0 with hy | hy
  · rw [max_eq_right hy]
    linear_combination sq_nonneg (t - y) / 2
  rw [max_eq_left hy]
  linear_combination

end Conjectures.Bsd

/-! ### Ordered products over lists and finite sets -/

namespace List

variable {ι κ A : Type*} [Monoid A]

/-- Product along a list in its given order. -/
def ten (l : List ι) (X : ι → A) : A := (l.map X).prod

@[simp] theorem ten_nil (X : ι → A) : ([] : List ι).ten X = 1 := rfl

@[simp] theorem ten_cons (i : ι) (l : List ι) (X : ι → A) :
    (i :: l).ten X = X i * l.ten X := by
  rw [ten, List.map_cons, List.prod_cons, ten]

@[simp] theorem ten_append (l m : List ι) (X : ι → A) :
    (l ++ m).ten X = l.ten X * m.ten X := by
  rw [ten, List.map_append, List.prod_append, ten, ten]

@[simp] theorem ten_map (l : List κ) (f : κ → ι) (X : ι → A) :
    (l.map f).ten X = l.ten (fun k => X (f k)) := by
  rw [ten, List.map_map]
  rfl

@[simp] theorem ten_flatMap (l : List κ) (f : κ → List ι) (X : ι → A) :
    (l.flatMap f).ten X = l.ten (fun k => (f k).ten X) := by
  induction l with
  | nil => simp [ten]
  | cons k l ih => simp [List.flatMap_cons, ten_cons, ten_append, ih]

@[simp] theorem ten_one (l : List ι) : l.ten (fun _ => (1 : A)) = 1 := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ten_cons, ih]

theorem ten_congr {l : List ι} {X Y : ι → A} (h : ∀ i ∈ l, X i = Y i) :
    l.ten X = l.ten Y := by
  rw [ten, ten, List.map_congr_left h]

end List

namespace Finset

variable {ι A : Type*} [Monoid A]

/-- Product over a finite set in the order of its list presentation. -/
abbrev ten (s : Finset ι) (f : ι → A) : A := List.ten s.toList f

@[simp] theorem ten_toList (s : Finset ι) (X : ι → A) : s.toList.ten X = s.ten X := rfl

@[simp] theorem ten_empty (f : ι → A) : (∅ : Finset ι).ten f = 1 := by
  rw [ten, Finset.toList_empty, List.ten_nil]

@[simp] theorem ten_singleton (i : ι) (f : ι → A) : ({i} : Finset ι).ten f = f i := by
  rw [ten, Finset.toList_singleton, List.ten_cons, List.ten_nil, mul_one]

@[simp] theorem ten_one (s : Finset ι) : s.ten (fun _ => (1 : A)) = 1 :=
  List.ten_one s.toList

end Finset

/-! ### Weave, Route, and tensor permutations (Cat/Weave/Defs.lean, Cat/Tensor/Perm.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι κ ν : Type*}

namespace Arr

/-- Choose the unique arrow of the indicated type satisfying P if unique,
otherwise return zero (source Cat/Sub.lean:15). -/
def pick (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃! f : C.Arr, Arr.On f X Y ∧ P f then h.exists.choose else X.zero Y

theorem pick_on (X Y : C.Ob) (P : C.Arr → Prop) : Arr.On (pick X Y P) X Y := by
  unfold pick
  split
  next h => exact h.exists.choose_spec.1
  exact ⟨rfl, rfl⟩

theorem pick_spec {X Y : C.Ob} {P : C.Arr → Prop}
    (h : ∃! f : C.Arr, Arr.On f X Y ∧ P f) : P (pick X Y P) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.exists.choose_spec.2

/-- Factor f through the source of i: solve i.comp g = f (source Cat/Sub.lean:31). -/
def into (f i : C.Arr) : C.Arr :=
  pick f.src i.src (fun g => Arr.comp i g = f)

/-- Inverse candidate when f is iso; a total choice, possibly zero. -/
def inv (f : C.Arr) : C.Arr :=
  into f.tgt.id f

@[simp] theorem src_into (f i : C.Arr) : (f.into i).src = f.src := (pick_on ..).src
@[simp] theorem tgt_into (f i : C.Arr) : (f.into i).tgt = i.src := (pick_on ..).tgt
@[simp] theorem src_inv (f : C.Arr) : f.inv.src = f.tgt := by
  unfold inv
  exact (src_into f.tgt.id f).trans rfl

@[simp] theorem tgt_inv (f : C.Arr) : f.inv.tgt = f.src := by
  unfold inv
  exact tgt_into f.tgt.id f

end Arr

/-- Permutation arrows generated by block swaps. -/
inductive Route (X : ι → C.Ob) : List ι → List ι → C.Arr → Prop
  | id (l) : Route X l l (l.ten X).id
  | swap (l k) : Route X (l ++ k) (k ++ l) ((l.ten X).swap (k.ten X))
  | mul {l k l' k' a b} :
      Route X l l' a → Route X k k' b → Route X (l ++ k) (l' ++ k') (a * b)
  | comp {l k m a b} : Route X k m b → Route X l k a → Route X l m (b.comp a)

/-- Canonical permutation arrow between list words. -/
def weave (X : ι → C.Ob) (l k : List ι) : C.Arr :=
  pick (l.ten X) (k.ten X) (Route X l k)

theorem weave_on (X : ι → C.Ob) (l k : List ι) :
    Arr.On (weave X l k) (l.ten X) (k.ten X) :=
  pick_on ..

@[simp] theorem src_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).src = l.ten X := (weave_on X l k).src

@[simp] theorem tgt_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).tgt = k.ten X := (weave_on X l k).tgt

/-- A family of tensor products in a Sheet, one for every finite subset of
labels, with assembly arrows for disjoint unions. -/
structure Weave (C : Sheet) (ι : Type*) where
  obj (s : Finset ι) : C.Ob
  unit : C.Arr
  mul (s t : Finset ι) : C.Arr

namespace Weave

open scoped Classical

/-- Grouping of slots into disjoint blocks; subsumes relabeling. -/
def group (S : C.Weave ι) (f : κ → Finset ι) : C.Weave κ where
  obj s := S.obj (s.biUnion f)
  unit := S.unit
  mul s t := S.mul (s.biUnion f) (t.biUnion f)

variable (X : ι → C.Ob)

/-- Canonical Weave on slots X. -/
def of : C.Weave ι where
  obj s := s.ten X
  unit := 1
  mul s t := weave X (s.toList ++ t.toList) (s ∪ t).toList

@[simp] theorem of_obj (s : Finset ι) : (of X).obj s = s.ten X := rfl

@[simp] theorem of_unit : (of X).unit = 1 := rfl

theorem of_mul [DecidableEq ι] (s t : Finset ι) :
    (of X).mul s t = weave X (s.toList ++ t.toList) (s ∪ t).toList := by
  unfold of
  dsimp
  congr
  exact Subsingleton.elim _ _

end Weave

namespace Ob

open Finset

variable [Fintype ι] [Fintype κ]
variable (X : ι → C.Ob)

/-- Relabeling of tensor products over all labels of a finite type. -/
def reTen (e : κ ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.map e)

/-- Splitting a label type into two blocks. -/
def splitTen [Fintype ν] (e : κ ⊕ ν ≃ ι) : C.Arr :=
  weave X univ.toList
    (univ.toList.map (fun i => e (.inl i)) ++ univ.toList.map (fun j => e (.inr j)))

/-- Grouping a label type into a product. -/
def groupTen [Fintype ν] (e : κ × ν ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e (i,j))

variable {τ : κ → Type*} [∀ i, Fintype (τ i)]

/-- Grouping a sigma label type. -/
def groupTen' (e : (Σ i : κ, τ i) ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e ⟨i,j⟩)

variable [Fintype ν]

@[simp] theorem src_reTen (e : κ ≃ ι) :
    (reTen X e).src = univ.ten X := by
  rw [reTen, src_weave]

@[simp] theorem tgt_reTen (e : κ ≃ ι) :
    (reTen X e).tgt = univ.ten (fun i => X (e i)) := by
  rw [reTen, tgt_weave, List.ten_map]

theorem reTen_on (e : κ ≃ ι) :
    Arr.On (reTen X e) (univ.ten X) (univ.ten (fun i => X (e i))) :=
  ⟨src_reTen X e, tgt_reTen X e⟩

@[simp] theorem src_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).src = univ.ten X := by
  rw [splitTen, src_weave]

@[simp] theorem tgt_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).tgt =
      univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j))) := by
  rw [splitTen, tgt_weave, List.ten_append, List.ten_map, List.ten_map]

theorem splitTen_on (e : κ ⊕ ν ≃ ι) :
    Arr.On (splitTen X e) (univ.ten X)
      (univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j)))) :=
  ⟨src_splitTen X e, tgt_splitTen X e⟩

@[simp] theorem src_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).src = univ.ten X := by
  rw [groupTen, src_weave]

@[simp] theorem tgt_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e (i,j)))) := by
  rw [groupTen, tgt_weave]
  simp only [List.ten_flatMap, List.ten_map]

theorem groupTen_on (e : κ × ν ≃ ι) :
    Arr.On (groupTen X e) (univ.ten X)
      (univ.ten (fun i => univ.ten (fun j => X (e (i,j))))) :=
  ⟨src_groupTen X e, tgt_groupTen X e⟩

@[simp] theorem src_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).src = univ.ten X := by
  rw [groupTen', src_weave]

@[simp] theorem tgt_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩))) := by
  rw [groupTen', tgt_weave]
  simp only [List.ten_flatMap, List.ten_map]

theorem groupTen'_on (e : (Σ i : κ, τ i) ≃ ι) :
    Arr.On (groupTen' X e) (univ.ten X)
      (univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩)))) :=
  ⟨src_groupTen' X e, tgt_groupTen' X e⟩

end Ob

end Conjectures.Bsd.SeedC03.Sheet

/-! ### Word arrows (C11/World/Word.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet} [C.Tensor] (W : C.Ob) {I J K : Type}
variable [Fintype I] [Fintype J] [Fintype K]

/-- Relabeling of word objects. -/
abbrev wordRename (e : J ≃ I) : C.Arr := reTen (fun _ : I => W) e

/-- Splitting a word into two word blocks. -/
abbrev wordSplit (e : J ⊕ K ≃ I) : C.Arr := splitTen (fun _ : I => W) e

/-- Grouping a word into a word of words. -/
abbrev wordGroup (e : J × K ≃ I) : C.Arr := groupTen (fun _ : I => W) e

theorem wordRename_on (e : J ≃ I) :
    Arr.On (W.wordRename e) (W.word I) (W.word J) :=
  reTen_on (fun _ : I => W) e

theorem wordSplit_on (e : J ⊕ K ≃ I) :
    Arr.On (W.wordSplit e) (W.word I) (W.word J * W.word K) :=
  splitTen_on (fun _ : I => W) e

theorem wordGroup_on (e : J × K ≃ I) :
    Arr.On (W.wordGroup e) (W.word I) ((W.word K).word J) :=
  groupTen_on (fun _ : I => W) e

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! ### Composition with identities of bundled endomorphisms -/

namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet} {X Y : C.Ob}

@[simp] theorem Hom.arr_comp_id (f : X.Hom Y) : f.arr.comp X.id = f.arr :=
  Arr.comp_id (f := f.arr) (X := X) (by rw [f.on.src])

@[simp] theorem Hom.id_comp_arr (f : X.Hom Y) : Y.id.comp f.arr = f.arr :=
  Arr.id_comp (f := f.arr) (X := Y) (by rw [f.on.tgt])

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! ### Chart integrality data (C09/Chart/Defs.lean, C09/Chart/Column.lean) -/

namespace Conjectures.Bsd.SeedC10C13b

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Ob.Col

namespace Chart

variable {G : Sheet} {S T : Shell G} {V : Type*} (c : Chart S ℝ)

/-- Carrier isomorphism matching regular cuts and their degrees.
Need not have regular graph. -/
structure Corr (c' : Chart T ℝ) (A : S.F) (B : T.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : T.Ok B
  on : Arr.On f (S.η A) (T.η B)
  iso : f.Iso
  iff {X} : X ≤ (S.η A).full → (c.Reg A X ↔ c'.Reg B (f.map X))
  eq {X} : c.Reg A X → c'.deg B (f.map X) = c.deg A X

/-- Matching along a carrier isomorphism (reflexive case). -/
abbrev Match (A B : S.F) (f : G.Arr) := c.Corr c A B f

/-- Degree perturbation rational against an iso arrow. -/
structure Rational (A B : S.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : S.Ok B
  on : Arr.On f (S.η A) (S.η B)
  reg : c.Reg (S.plus A B) f.graph

/-- Pole at an iso arrow. -/
def pole (A B : S.F) (f : G.Arr) : ℝ :=
  c.d A - c.deg (S.plus A B) f.graph

/-- Integral arrow: rational with zero pole. -/
structure Integral (A B : S.F) (f : G.Arr) : Prop extends c.Rational A B f where
  pole_eq : c.pole A B f = 0

/-- Integral with degree-additivity across kernel and image. -/
structure Tight (A B : S.F) (f : G.Arr) : Prop extends c.Integral A B f where
  deg_ker_im : c.deg A f.ker + c.deg B f.im = c.d A

/-- Isometry: equivalently an iso that is integral and tight. -/
structure Isom (A B : S.F) (f : G.Arr) : Prop extends c.Tight A B f where
  iso : f.Iso

variable {X : G.Ob}

/-- Degree on a single column (i.e., on X). -/
abbrev row {V : Type*} (c : Chart X.columnShell V) : Deg G.Cut V :=
  c.D X.oneCol

/-- Column frame integrality: inclusions and projections are integral. -/
structure Columns (c : Chart X.columnShell ℝ) : Prop where
  inc (A : X.Col) (i) : c.Integral X.oneCol A (A.inc i)
  pr (A : X.Col) (i) : c.Integral A X.oneCol (A.pr i)

end Chart

end Conjectures.Bsd.SeedC10C13b

/-! ### WordGrid integration and validity data (C11/WordGrid/Defs.lean, Integral.lean) -/

namespace Conjectures.Bsd.SeedC10C13c

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Ob.Col
open Conjectures.Bsd.SeedC10C13b
open Word

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {α Λ : Type}

/-- Integrality of a Grid over a degree chart on columns. -/
structure Grid.Integral {Γ : Type} [AddCommGroup Γ] (g : Grid W α Λ Γ)
    (d : Chart W.columnShell ℝ) : Prop where
  B (f) : d.Integral W.oneCol W.oneCol (g.B f).arr
  σ (a) : d.Integral W.oneCol W.oneCol (g.σ a).arr

namespace Grid.Integral

variable {Γ : Type} [AddCommGroup Γ] {X : C.Ob} {β M : Type}
variable {g : Grid W α Λ Γ} {c : Chart W.columnShell ℝ}
variable {g' : Grid X β M Γ} {e : β ≃ α} {b : Λ ≃ M}

/-- Transport integrality across a reindexing isomorphism. -/
theorem rebase (hg : g.Integral c) (eq : W = X) (p : g.Reindex g' e b X.id) :
    g'.Integral (c.rebase eq) := by
  subst X
  constructor
  · intro f
    have h := p.B f
    simp only [Ob.Hom.arr_comp_id, Ob.Hom.id_comp_arr] at h
    rw [← h]
    exact hg.B (fun w => f (b w.1, fun i => w.2 (e i)))
  · intro a
    have h := p.σ (fun j : α => a (e.symm j))
    simp only [Ob.Hom.arr_comp_id, Ob.Hom.id_comp_arr, Equiv.symm_apply_apply] at h
    rw [← h]
    exact hg.σ (fun j : α => a (e.symm j))

end Grid.Integral

namespace WordGrid
variable {Γ : Type} [AddCommGroup Γ] [C.Tensor]

/-- Compatibility of a WordGrid with unary words, relabeling and splitting. -/
structure Valid (g : WordGrid W α Λ Γ) : Prop where
  unary : (g.word Unit).Reindex g.letter (unaryCoord α) (unaryLabel Λ) W.id
  rename {I J : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (e : J ≃ I) :
    (g.word I).Reindex (g.word J) (renameCoord e α) (renameLabel e Λ)
      (W.wordRename e).inv
  split {I J K : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype K] [DecidableEq K] [Nonempty K] (e : J ⊕ K ≃ I) :
    (g.word I).IsProd (g.word J) (g.word K)
      (splitCoord e α) (splitLabel e Λ) (W.wordSplit e).inv

/-- Integrality of a WordGrid against a Words family. -/
structure Integral (g : WordGrid W α Λ Γ) {U : Type} (d : Words W U) : Prop where
  letter (x : U) : g.letter.Integral (d.letter x)
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U) :
    (g.word I).Integral (d.chart x)

/-- A valid WordGrid whose words are integral is integral. -/
theorem Valid.integral {U : Type} {g : WordGrid W α Λ Γ} {d : Words W U}
    (hg : g.Valid)
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U),
      (g.word I).Integral (d.chart x)) : g.Integral d :=
  ⟨fun x => (h (fun _ : Unit => x)).rebase W.word_unary hg.unary, h⟩

end WordGrid

variable {Γ : Type} [AddCommGroup Γ]

/-- Richness: arbitrarily small positive rank is realised by a valid WordGrid.
Generic in the torsion group Gamma (source fixes Gamma := C11EC.Gamma). -/
def GridRich (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length] (Γ : Type)
    [AddCommGroup Γ] : Prop :=
  ∀ (α : Type) [Finite α] (r : ℝ), 0 < r →
    ∃ (W : C.Ob) (g : WordGrid W α Unit Γ), W.rk = r ∧ WordGrid.Valid g

end Conjectures.Bsd.SeedC10C13c
