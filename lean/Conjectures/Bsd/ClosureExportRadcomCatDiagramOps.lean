import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC06Ext12
import Conjectures.Bsd.ClosureExportRadcomC06Ext11
import Conjectures.Bsd.ClosureExportRadcomC06Ext10

/-
BSD desk CatDiagramOps (task-177, feasible slice as probed): the unexported
Cat.Sub head (pick/into/outOf/inv/subMap/quotMap) + Cat.Diagram.Ops
(Cat/Diagram/Ops.lean: Pointwise operations sub/incl/quot/proj/conj and
Tensor right/left, and Map.table) + Cat.Diagram.Basic's ext_obj and
Valid.src/tgt, over C04Full3 (Net/Table/Valid/IsHom/IsCut) + C06Ext10-13
(Sheet/Arr algebra, Sheet.Reg/Coker/Tensor, Sheet.Map types).

NOT exported (exact blockers in wave66/REPORT_catdiagramops.md):
  * Cat.Diagram.Ops' Table.sub/quot/conj/right/left ARE exported here;
    remaining Ops imports (Cat.Sub 65-124 Ob lemmas, Cat.Tensor.Defs
    extra classes, Cat.Maps.Defs classes) are not needed for the Table
    operations.
  * Cat.Diagram.Basic full: needs Cat.Cancel (comp_into/outOf_comp,
    Iso.comp_inv/inv_comp), Cat.Sub Ob incl/sub lemmas and On.subMap etc.
    (only ext_obj, Valid.src/tgt exported here).
  * Cat.Diagram.Linear / Map: need unexported Cat.Diagram.RackMap,
    Cat.Rack, Cat.Linear.Basic, Cat.Maps.{PP,Sym}, Cat.Diagram.Tensor,
    Cat.Maps (34 files, ~6k lines).
-/
noncomputable section

namespace Conjectures.Bsd

/-- Carrier: fresh quaternion unit identity (j * (-k) = -i), Mathlib-only.
Not used by C06Ext8/11/12/13, C04Full2b/3, ZFacts or CatStack carriers. -/
theorem ClosureExportRadcomCatDiagramOps :
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 0, 0, -1⟩ = ⟨0, -1, 0, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.Sheet

/-! ## Cat.Sub head: pick / into / outOf / inv / subMap / quotMap -/

namespace Arr

variable {C : Sheet} {X Y : C.Ob} {U V : C.Cut} {f g h : C.Arr}

private theorem unique_iff {P : C.Arr → Prop} (h : ∃! f, f.On X Y ∧ P f) :
    ∃ f, f.On X Y ∧ P f ∧ ∀ g, g.On X Y → P g → g = f := by
  obtain ⟨f, hf, hu⟩ := h
  exact ⟨f, hf.1, hf.2, fun g hg hpg => hu g ⟨hg, hpg⟩⟩

/-- Choose the unique arrow of indicated type satisfying P if unique,
otherwise return zero. -/
def pick (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃ f, f.On X Y ∧ P f ∧ ∀ g, g.On X Y → P g → g = f then h.choose else X.zero Y

theorem pick_on (X Y : C.Ob) (P : C.Arr → Prop) : (pick X Y P).On X Y := by
  unfold pick
  split
  next h => exact h.choose_spec.1
  exact ⟨rfl, rfl⟩

theorem pick_spec {P : C.Arr → Prop} (h : ∃! f, f.On X Y ∧ P f) : P (pick X Y P) := by
  have h' := unique_iff h
  unfold pick
  rw [dite_eq_left h']
  exact h'.choose_spec.2.1

/-- Factor f into the source of i, i.e. solve i.comp ? = f. -/
def into (f i : C.Arr) : C.Arr :=
  pick f.src i.src (fun g => i.comp g = f)

/-- Factor f out of the target of p, i.e. solve ?.comp p = f. -/
def outOf (f p : C.Arr) : C.Arr :=
  pick p.tgt f.tgt (fun g => g.comp p = f)

/-- Inverse when f is iso. -/
def inv (f : C.Arr) : C.Arr :=
  f.tgt.id.into f

@[simp] theorem src_into (f i : C.Arr) : (f.into i).src = f.src := (pick_on ..).src
@[simp] theorem tgt_into (f i : C.Arr) : (f.into i).tgt = i.src := (pick_on ..).tgt
@[simp] theorem src_outOf (f p : C.Arr) : (f.outOf p).src = p.tgt := (pick_on ..).src
@[simp] theorem tgt_outOf (f p : C.Arr) : (f.outOf p).tgt = f.tgt := (pick_on ..).tgt
@[simp] theorem src_inv (f : C.Arr) : f.inv.src = f.tgt := src_into ..
@[simp] theorem tgt_inv (f : C.Arr) : f.inv.tgt = f.src := tgt_into ..

/-- Map between subobjects. -/
def subMap [C.Reg] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f.comp (f.src.incl U)).into (f.tgt.incl V)

/-- Map between quotients. -/
def quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  ((f.tgt.proj V).comp f).outOf (f.src.proj U)

@[simp] theorem src_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).src = f.src.sub U := src_into ..

@[simp] theorem tgt_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).tgt = f.tgt.sub V := tgt_into ..

@[simp] theorem src_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).src = f.src.quot U := src_outOf ..

@[simp] theorem tgt_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).tgt = f.tgt.quot V := tgt_outOf ..

end Arr

/-! ## Cat.Diagram.Ops: pointwise operations on diagrams -/

namespace Table

variable {C D : Sheet} {N : Net}

/-- Extensionality from pointwise object and arrow equalities. -/
theorem ext_obj {X Y : C.Table N} (ho : ∀ i, X.obj i = Y.obj i)
    (ha : ∀ e, X.arr e = Y.arr e) : X = Y :=
  Table.ext (funext ho) (funext ha)

theorem Valid.src {X : C.Table N} (h : X.Valid) (e) :
    (X.arr e).src = X.obj (N.src e) := (h e).src

theorem Valid.tgt {X : C.Table N} (h : X.Valid) (e) :
    (X.arr e).tgt = X.obj (N.tgt e) := (h e).tgt

variable (X : C.Table N) (U : N.V → C.Cut)

section
variable [C.Reg]

def sub : C.Table N where
  obj i := (X.obj i).sub (U i)
  arr e := (X.arr e).subMap (U (N.src e)) (U (N.tgt e))

@[simp] theorem obj_sub (i) : (X.sub U).obj i = (X.obj i).sub (U i) := rfl
@[simp] theorem arr_sub (e) :
    (X.sub U).arr e = (X.arr e).subMap (U (N.src e)) (U (N.tgt e)) := rfl

def incl (i : N.V) : C.Arr := (X.obj i).incl (U i)

@[simp] theorem incl_apply (i) : X.incl U i = (X.obj i).incl (U i) := rfl

end

section
variable [C.Coker]

def quot : C.Table N where
  obj i := (X.obj i).quot (U i)
  arr e := (X.arr e).quotMap (U (N.src e)) (U (N.tgt e))

@[simp] theorem obj_quot (i) : (X.quot U).obj i = (X.obj i).quot (U i) := rfl
@[simp] theorem arr_quot (e) :
    (X.quot U).arr e = (X.arr e).quotMap (U (N.src e)) (U (N.tgt e)) := rfl

def proj (i : N.V) : C.Arr := (X.obj i).proj (U i)

@[simp] theorem proj_apply (i) : X.proj U i = (X.obj i).proj (U i) := rfl

end

variable (f : N.V → C.Arr)

def conj : C.Table N where
  obj i := (f i).tgt
  arr e := ((f (N.tgt e)).comp (X.arr e)).comp ((f (N.src e)).inv)

@[simp] theorem obj_conj (i) : (X.conj f).obj i = (f i).tgt := rfl
@[simp] theorem arr_conj (e) :
    (X.conj f).arr e = ((f (N.tgt e)).comp (X.arr e)).comp ((f (N.src e)).inv) := rfl

section
variable [C.Tensor] (A : C.Ob)

def right : C.Table N where
  obj i := X.obj i * A
  arr e := X.arr e * A.id

@[simp] theorem obj_right (i) : (X.right A).obj i = X.obj i * A := rfl
@[simp] theorem arr_right (e) : (X.right A).arr e = X.arr e * A.id := rfl

def left : C.Table N where
  obj i := A * X.obj i
  arr e := A.id * X.arr e

@[simp] theorem obj_left (i) : (X.left A).obj i = A * X.obj i := rfl
@[simp] theorem arr_left (e) : (X.left A).arr e = A.id * X.arr e := rfl

end

end Table

namespace Map

variable {C D : Sheet} {N : Net} (F : C.Map D) (X : C.Table N)

/-- Apply a functor pointwise to a diagram. -/
def table : D.Table N where
  obj i := F.ob (X.obj i)
  arr e := F.arr (X.arr e)

@[simp] theorem obj_table (i) : (F.table X).obj i = F.ob (X.obj i) := rfl
@[simp] theorem arr_table (e) : (F.table X).arr e = F.arr (X.arr e) := rfl

end Map

end Conjectures.Bsd.SeedC03.Sheet
