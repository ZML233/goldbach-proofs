import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13e
import Conjectures.Bsd.ClosureExportRadcomC10C13d
import Conjectures.Bsd.ClosureExportRadcomC10C13c
import Conjectures.Bsd.ClosureExportRadcomC06Ext12
import Conjectures.Bsd.ClosureExportRadcomC06Ext11

/-!
BSD desk C10C13f: law interfaces after C10C13e.

Carrier: monotone_bisect (source C08/Renew/Stair.lean:14), inlined
Mathlib-only: a difference inequality g s - g t <= (t - s) * (m s - m t)
for all s <= t forces g to be monotone (doubling dyadic bisection).

Exported pieces:
* Weave law interface: Ob.interchange, Weave.Good, Weave.Hom, Weave.zip,
  Weave.IsRect, Weave.rect, plus projections Good.src_unit/tgt_unit/src_mul/
  tgt_mul and Hom.src/tgt (Cat/Weave/Defs.lean, Cat/Weave/Group.lean head);
* structural arrows Ob.plusSwap / plusAssoc / plusMul / mulPlus
  (Cat/Structural/Defs.lean) and Ob.iso_swap, Arr.iso_one
  (Cat/Tensor/Wt.lean head);
* Shell.Shapes, Shell.Box and Chart.Law / Full / Closed / slope / Boxed /
  Monoidal (C09/Chart/Defs.lean tail);
* Words.pull, Words.pull_letter and WordGrid.Integral.pull
  (C11/World/Operations.lean, C11/WordGrid/Integral.lean).

Blocked and disclosed in REPORT_c10c13f.md: Arr.inv inverse laws and
factorization (inv_comp/comp_inv/inv_eq_of_right/comp_into/outOf_comp),
Route completeness and weave_iso, Iso.mul, Good.hom_id / Hom.comp / Hom.inv /
Hom.induct, Valid constructors (pair/append/group), Words.group, Chart.repart /
restriction_repart / Columns laws and witnesses, Grid.Integral.repart,
GridRich.Service.
-/

noncomputable section

open scoped Classical BigOperators
open Set Topology

namespace Conjectures.Bsd

/-- Dyadic bisection: a difference inequality with a linear factor forces
monotonicity (source C08/Renew/Stair.lean:14, monotone_bisect, inlined
Mathlib-only). -/
theorem ClosureExportRadcomC10C13f (g m : ℝ → ℝ)
    (inc : ∀ s t, s ≤ t → g s - g t ≤ (t - s) * (m s - m t)) :
    Monotone g := by
  have all (n : ℕ) (s t : ℝ) (h : s ≤ t) :
      2^n * (g s - g t) ≤ (t - s) * (m s - m t) := by
    induction n generalizing s t with
    | zero => rw [pow_zero, one_mul]; exact inc s t h
    | succ n ih =>
      have hu : s ≤ (s + t) / 2 := by linear_combination h / 2
      have hv : (s + t) / 2 ≤ t := by linear_combination h / 2
      rw [pow_succ]
      linear_combination 2 * ih _ _ hu + 2 * ih _ _ hv
  intro s t h
  by_contra! hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t - s) * (m s - m t) / (g s - g t))
    (show (1 : ℝ) < 2 from one_lt_two)
  exact ((div_lt_iff₀ (sub_pos.mpr hlt)).mp hn).not_ge (all n s t h)

end Conjectures.Bsd

/-! ### Weave law interface (Cat/Weave/Defs.lean, Cat/Weave/Group.lean head) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι κ : Type*}

/-- The middle-four interchange, from (a * b) * (c * d) to (a * c) * (b * d). -/
def Ob.interchange (a b c d : C.Ob) : C.Arr :=
  (a.id * (b.swap c)) * d.id

namespace Weave

open scoped Classical

/-- Laws of a Weave. Only typing is required of multiplication on non-disjoint
sets, to ease strict coherence of raw data structures. -/
structure Good (S : C.Weave ι) : Prop where
  unit_on : Arr.On S.unit 1 (S.obj ∅)
  mul_on [DecidableEq ι] (s t : Finset ι) :
    Arr.On (S.mul s t) (S.obj s * S.obj t) (S.obj (s ∪ t))
  unit_iso : S.unit.Iso
  mul_iso {s t : Finset ι} : Disjoint s t → (S.mul s t).Iso
  comm {s t : Finset ι} : Disjoint s t →
    Arr.comp (S.mul t s) ((S.obj s).swap (S.obj t)) = S.mul s t
  unit_mul (s : Finset ι) :
    Arr.comp (S.mul ∅ s) (S.unit * (S.obj s).id) = (S.obj s).id
  assoc [DecidableEq ι] {s t u : Finset ι} :
    Disjoint s t → Disjoint s u → Disjoint t u →
    Arr.comp (S.mul (s ∪ t) u) ((S.mul s t) * (S.obj u).id) =
    Arr.comp (S.mul s (t ∪ u)) ((S.obj s).id * S.mul t u)

/-- A compatible family of arrows between Weaves; determined on singletons. -/
structure Hom (S T : C.Weave ι) (F : Finset ι → C.Arr) : Prop where
  typed (s : Finset ι) : Arr.On (F s) (S.obj s) (T.obj s)
  unit : Arr.comp (F ∅) S.unit = T.unit
  mul [DecidableEq ι] {s t : Finset ι} : Disjoint s t →
    Arr.comp (F (s ∪ t)) (S.mul s t) = Arr.comp (T.mul s t) (F s * F t)

/-- Assemble arrows on singly-labeled slots into arrows on sets of slots.
For good Weaves, a Hom; agrees with given arrows wherever well typed. -/
def zip (S T : C.Weave ι) (f : ι → C.Arr) : Finset ι → C.Arr :=
  if h : ∃ F, S.Hom T F ∧
       ∀ i, Arr.On (f i) (S.obj {i}) (T.obj {i}) → F {i} = f i then
    h.choose else fun s => (S.obj s).zero (T.obj s)

section Rect

variable [C.Rectangle]

/-- A compatible family of rectangles in a Weave; determined on singletons. -/
structure IsRect (S : C.Weave ι) (G : Finset ι → C.Cut) : Prop where
  le (s : Finset ι) : G s ≤ (S.obj s).full
  empty : G ∅ = (S.obj ∅).full
  mul [DecidableEq ι] {s t : Finset ι} : Disjoint s t →
    G (s ∪ t) = (S.mul s t).map (G s * G t)

/-- Assemble cuts on singly-labeled slots into rectangles on sets of slots.
For a good Weave, an IsRect; agrees with given cuts wherever well typed. -/
def rect (S : C.Weave ι) (g : ι → C.Cut) : Finset ι → C.Cut :=
  if h : ∃ G, S.IsRect G ∧
       ∀ i, g i ≤ (S.obj {i}).full → G {i} = g i then
    h.choose else fun _ => ⊥

end Rect

namespace Good

variable {S : C.Weave ι}

/-- Source of the unit arrow of a good Weave. -/
theorem src_unit (h : S.Good) : S.unit.src = 1 := h.unit_on.src

/-- Target of the unit arrow of a good Weave. -/
theorem tgt_unit (h : S.Good) : S.unit.tgt = S.obj ∅ := h.unit_on.tgt

/-- Source of an assembly arrow. -/
theorem src_mul (h : S.Good) (s t : Finset ι) :
    (S.mul s t).src = S.obj s * S.obj t := (h.mul_on s t).src

/-- Target of an assembly arrow. -/
theorem tgt_mul (h : S.Good) [DecidableEq ι] (s t : Finset ι) :
    (S.mul s t).tgt = S.obj (s ∪ t) := (h.mul_on s t).tgt

end Good

namespace Hom

variable {S T : C.Weave ι} {F : Finset ι → C.Arr}

/-- Source of a component of a Weave morphism. -/
theorem src (h : S.Hom T F) (s : Finset ι) : (F s).src = S.obj s := (h.typed s).src

/-- Target of a component of a Weave morphism. -/
theorem tgt (h : S.Hom T F) (s : Finset ι) : (F s).tgt = T.obj s := (h.typed s).tgt

end Hom

end Weave

/-! ### Structural arrows and basic isomorphisms (Cat/Structural/Defs.lean, Cat/Tensor/Wt.lean head) -/

namespace Ob

variable {C : Sheet}

/-- Swap of a biproduct. -/
def plusSwap (X Y : C.Ob) : C.Arr :=
  Arr.pair (X.snd Y) (X.fst Y)

/-- Associativity of a biproduct. -/
def plusAssoc (X Y Z : C.Ob) : C.Arr :=
  Arr.pair (Arr.comp (X.fst Y) ((X.plus Y).fst Z))
    (Arr.pair (Arr.comp (X.snd Y) ((X.plus Y).fst Z)) ((X.plus Y).snd Z))

variable [C.Tensor]

/-- Distributivity: plus then tensor on the right. -/
def plusMul (X Y Z : C.Ob) : C.Arr :=
  Arr.pair (X.fst Y * Z.id) (X.snd Y * Z.id)

/-- Distributivity: tensor on the left then plus. -/
def mulPlus (X Y Z : C.Ob) : C.Arr :=
  Arr.pair (X.id * Y.fst Z) (X.id * Y.snd Z)

/-- The braiding arrow is an isomorphism. -/
theorem iso_swap (X Y : C.Ob) : (X.swap Y).Iso := by
  refine ⟨mono_of_left_inv (f := X.swap Y) (g := Y.swap X) ?_,
    epi_of_right_inv (f := X.swap Y) (g := Y.swap X) ?_⟩
  · rw [show Arr.comp (Y.swap X) (X.swap Y) = (X * Y).id from
      (inferInstance : C.Tensor).braid_braid Y X]
    rw [show (X.swap Y).src = X * Y from ((inferInstance : C.Tensor).braid_on X Y).src]
  · rw [show Arr.comp (X.swap Y) (Y.swap X) = (Y * X).id from
      (inferInstance : C.Tensor).braid_braid X Y]
    rw [show (X.swap Y).tgt = Y * X from ((inferInstance : C.Tensor).braid_on X Y).tgt]

end Ob

namespace Arr

variable {C : Sheet}

/-- Identity arrow basis element is an isomorphism. -/
theorem iso_one (X : C.Ob) : X.id.Iso := Ob.iso_id X

end Arr

end Conjectures.Bsd.SeedC03.Sheet

/-! ### Chart law interface (C09/Chart/Defs.lean tail) -/

namespace Conjectures.Bsd.SeedC10C13b

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Ob.Col

namespace Shell

variable {G : Sheet}

/-- Frame operations for supports: restriction, quotient and isotropy. -/
structure Shapes (S : Shell G) where
  sub : S.F → G.Cut → S.F
  quot : S.F → G.Cut → S.F
  move : S.F → G.Arr → S.F

/-- Products of shells. -/
structure Box [G.Tensor] (S T R : Shell G) where
  box : S.F → T.F → R.F
  ok {A B} : S.Ok A → T.Ok B → R.Ok (box A B)
  eta_box (A B) : R.η (box A B) = S.η A * T.η B

end Shell

namespace Chart

variable {G : Sheet} {S T R : Shell G}

/-- Basic axioms on direct sums, supermodularity and identities. -/
structure Law (c : Chart S ℝ) : Prop where
  ok {A X} : c.Reg A X → S.Ok A
  le {A X} : c.Reg A X → X ≤ (S.η A).full
  full {A} : S.Ok A → c.Reg A (S.η A).full
  law {A} : S.Ok A → (c.D A).Law
  reg_box_iff {A B X Y} : S.Ok A → S.Ok B → X ≤ (S.η A).full → Y ≤ (S.η B).full →
    (c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) ↔ c.Reg A X ∧ c.Reg B Y)
  deg_box {A B X Y} : c.Reg A X → c.Reg B Y →
    c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) = c.deg A X + c.deg B Y
  match_swap {A B} : S.Ok A → S.Ok B →
    c.Match (S.plus A B) (S.plus B A) ((S.η A).plusSwap (S.η B))
  match_assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus (S.plus A B) C) (S.plus A (S.plus B C))
      ((S.η A).plusAssoc (S.η B) (S.η C))
  match_swap23 {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus A (S.plus B C)) (S.plus A (S.plus C B))
      (Arr.plus ((S.η A).id) ((S.η B).plusSwap (S.η C)))
  integral_id {A} : S.Ok A → c.Integral A A (S.η A).id

/-- Support for regular intervals and arbitrary carrier-isomorphic
reframing. Separate from (and used in conjunction with) Law.
All typings and validity of frames are part of the arrow properties. -/
structure Full (c : Chart S ℝ) [G.Ab] (q : S.Shapes) : Prop where
  incl {A X} : c.Reg A X → c.Tight (q.sub A X) A ((S.η A).incl X)
  proj {A X} : c.Reg A X → c.Tight A (q.quot A X) ((S.η A).proj X)
  move {A} {f : G.Arr} : S.Ok A → f.src = S.η A → f.Iso → c.Isom A (q.move A f) f

/-- Closedness for a lawful chart. -/
def Closed [G.Length] (c : Chart S ℝ) : Prop :=
  ∀ ⦃A⦄, S.Ok A → (c.D A).Good

/-- Slope of a column chart. -/
def slope [G.Length] (c : Chart S ℝ) (A : S.F) : SLaw := (c.D A).slope

section Tensor

variable [G.Length] [G.Tensor] [G.Rectangle]

/-- Compatibility with a product. We call X * Y a rectangle, and two
rectangles of the form X * Y', X' * Y strips within it. -/
structure Boxed (c : Chart S ℝ) (c' : Chart T ℝ) (e : Chart R ℝ) (P : S.Box T R) : Prop where
  reg_mul {A B X Y} : c.Reg A X → c'.Reg B Y → e.Reg (P.box A B) (X * Y)
  deg_mul {A B X Y} : c.Reg A X → c'.Reg B Y →
    e.deg (P.box A B) (X * Y) = c.deg A X * len Y + len X * c'.deg B Y
  strips {A B X X' Y Y'} : c.Reg A X' → c.Reg A X → X' ≤ X →
    c'.Reg B Y' → c'.Reg B Y → Y' ≤ Y →
    e.deg (P.box A B) (X' * Y') + e.deg (P.box A B) (X' * Y ⊔ X * Y') =
      e.deg (P.box A B) (X' * Y) + e.deg (P.box A B) (X * Y')
  plusMul {A B C} : S.Ok A → S.Ok B → T.Ok C →
    e.Match (P.box (S.plus A B) C) (R.plus (P.box A C) (P.box B C))
      ((S.η A).plusMul (S.η B) (T.η C))
  mulPlus {A B C} : S.Ok A → T.Ok B → T.Ok C →
    e.Match (P.box A (T.plus B C)) (R.plus (P.box A B) (P.box A C))
      ((S.η A).mulPlus (T.η B) (T.η C))

/-- Chart with coherent unit, symmetry, associativity. -/
structure Monoidal (c : Chart S ℝ) (P : S.Box S S) (I : S.F) : Prop extends c.Boxed c c P where
  ok : S.Ok I
  eta : S.η I = 1
  left {A} : S.Ok A → c.Isom (P.box I A) A (S.η A).id
  right {A} : S.Ok A → c.Isom (P.box A I) A (S.η A).id
  swap {A B} : S.Ok A → S.Ok B →
    c.Isom (P.box A B) (P.box B A) ((S.η A).swap (S.η B))
  assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Isom (P.box (P.box A B) C) (P.box A (P.box B C))
      (S.η A * S.η B * S.η C).id

end Tensor

end Chart

end Conjectures.Bsd.SeedC10C13b

/-! ### Words pull and integrality pull (C11/World/Operations.lean, C11/WordGrid/Integral.lean) -/

namespace Conjectures.Bsd.SeedC10C13c

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC10C13b

namespace Words

variable {C : Sheet} [C.Tensor] {W : C.Ob} {U V : Type}

/-- Pull a Words family back along a test map. -/
def pull (w : Words W U) (f : V → U) : Words W V where
  chart p := w.chart (f ∘ p)

/-- Unary specialization commutes with pulling back. -/
theorem pull_letter (w : Words W U) (f : V → U) (p : V) :
    (w.pull f).letter p = w.letter (f p) := rfl

end Words

namespace WordGrid

variable {C : Sheet} [C.Linear KB] [C.Tensor] {W : C.Ob} {α Λ : Type}
variable {Γ : Type} [AddCommGroup Γ]
variable {U V : Type} {g : WordGrid W α Λ Γ} {d : Words W U}

/-- Integrality is stable under pulling back the probe space. -/
theorem Integral.pull (h : g.Integral d) (f : V → U) : g.Integral (d.pull f) :=
  ⟨fun x => h.letter (f x), fun x => h.word (f ∘ x)⟩

end WordGrid

end Conjectures.Bsd.SeedC10C13c
