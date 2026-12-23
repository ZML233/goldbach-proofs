import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC04Full2b
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC10C13f
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-!
BSD desk C04Exact: restriction-category vocabulary over C04Full3/C04Full2b and
the provider union (C06Ext13, C10C13f, 5c, 5d, C07C08).

Carrier: Band.ell_lt_logPrime (C04/Slot/DepthBasic.lean) inlined as a
Mathlib-only logarithm inequality.

Exports:
* Sheet.Arr.subMap and Sheet.Table pointwise operations (sub/incl/conj/right/left);
* Sheet.Rack (Cat/Diagram/Rack.lean) + basic Rack API;
* Coh.RRack, Coh.Balanced, Coh.RPack, Coh.RRegular, Coh.RTheory, rpack/rack/R,
  length/ranked/complete instances, rf/isRF/rho_rf;
* Coh.KDTheory (C07/E/KD.lean);
* SeedC04.RFTransport and SeedC04.RestrictionTheory (C04/Exact/{Strong,Theory}.lean).

Not exported (see REPORT): RackAPI/RackMap/Generic/Strong.rf/allows/theorem
fields (needs the full Cat.Maps API not in the carrier), vertex/gv and
bundle_vertex/neutral_tape/r_vertex/d_vertex/balanced_slice (need Map.comp and
RackAPI).
-/

noncomputable section

open scoped BigOperators Classical

open Filter
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV RadialE SlotE rfNet)
open Conjectures.Bsd.SeedC07 (logPrime)

namespace Conjectures.Bsd

/-- Carrier: a band of width at most 0.54 has log below any integer at least 2. -/
theorem ClosureExportRadcomC04Exact :
    ∀ {e : ℝ} {n : ℕ}, 0 < e → e ≤ 0.54 → 2 ≤ n → e < Real.log (n : ℝ) := by
  intro e n he hes hn
  rw [← Real.exp_lt_exp, Real.exp_log (by exact_mod_cast (show 0 < n by omega))]
  have h2 : Real.exp e < 2 :=
    (Real.exp_le_exp.mpr hes).trans_lt <|
      (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)
  exact h2.trans_le (by exact_mod_cast hn)

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

/-! ## Pointwise operations on tables (Cat/Diagram/Ops.lean) -/

namespace Arr

variable {C : Sheet} {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

/-- Restriction of an arrow to subobjects. -/
def subMap [C.Reg] [C.Tensor] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  Arr.into (Arr.comp f (f.src.incl U)) (f.tgt.incl V)

@[simp] theorem src_subMap [C.Reg] [C.Tensor] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).src = f.src.sub U := Arr.src_into ..

@[simp] theorem tgt_subMap [C.Reg] [C.Tensor] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).tgt = f.tgt.sub V := Arr.tgt_into ..

end Arr

namespace Table
variable {C : Sheet} {N : Net}

theorem ext_obj {X Y : C.Table N} (ho : ∀ i, X.obj i = Y.obj i) (ha : ∀ e, X.arr e = Y.arr e) :
    X = Y :=
  Table.ext (funext ho) (funext ha)

variable (X : C.Table N) (U : N.V → C.Cut)

section
variable [C.Reg] [C.Tensor]

def sub : C.Table N where
  obj i := (X.obj i).sub (U i)
  arr e := (X.arr e).subMap (U (N.src e)) (U (N.tgt e))

@[simp] theorem obj_sub (i) : (X.sub U).obj i = (X.obj i).sub (U i) := rfl
@[simp] theorem arr_sub (e) :
    (X.sub U).arr e = (X.arr e).subMap (U (N.src e)) (U (N.tgt e)) := rfl

omit [C.Tensor] in
def incl (i : N.V) : C.Arr := (X.obj i).incl (U i)

omit [C.Tensor] in
@[simp] theorem incl_apply (i) : X.incl U i = (X.obj i).incl (U i) := rfl

end

variable (f : N.V → C.Arr)

def conj : C.Table N where
  obj i := (f i).tgt
  arr e := Arr.comp (Arr.comp (f (N.tgt e)) (X.arr e)) (Arr.inv (f (N.src e)))

@[simp] theorem obj_conj (i) : (X.conj f).obj i = (f i).tgt := rfl
@[simp] theorem arr_conj (e) :
    (X.conj f).arr e = Arr.comp (Arr.comp (f (N.tgt e)) (X.arr e)) (Arr.inv (f (N.src e))) := rfl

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
variable {C D : Sheet} {N : Net} (F : C.Map D)

/-- Applying a functor pointwise to a diagram. -/
def table (X : C.Table N) : D.Table N where
  obj i := F.ob (X.obj i)
  arr e := F.arr (X.arr e)

@[simp] theorem obj_table (X : C.Table N) (i) : (F.table X).obj i = F.ob (X.obj i) := rfl
@[simp] theorem arr_table (X : C.Table N) (e) : (F.table X).arr e = F.arr (X.arr e) := rfl

/-- An arrow is On its source and target. -/
theorem arr_on (f : C.Arr) : Arr.On (F.arr f) (F.ob f.src) (F.ob f.tgt) :=
  ⟨F.src_arr f, F.tgt_arr f⟩

/-- Cuts lie below the full cut of the object. -/
theorem cut_le_full [F.PP] {X : C.Ob} (hX : F.Dom X) {U : C.Cut} (hU : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  have hin : F.cut (U ⊓ X.full) = F.cut U ⊓ F.cut X.full :=
    (inferInstance : F.PP).inf U X.full hX hU le_rfl
  have hU' : U ⊓ X.full = U := inf_eq_left.mpr hU
  rw [hU'] at hin
  have hf : F.cut X.full = (F.ob X).full := (inferInstance : F.PP).full X hX
  calc F.cut U = F.cut U ⊓ F.cut X.full := hin
    _ = F.cut U ⊓ (F.ob X).full := by rw [hf]
    _ ≤ (F.ob X).full := inf_le_right

end Map

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Racks over diagrams (Cat/Diagram/Rack.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {N : Net}

/-- The diagram attached to a family of vertex evaluations. -/
def tableOf {D : Sheet} (pt : N.V → D.Map C)
    (edge : ∀ e, (pt (N.src e)).Trans (pt (N.tgt e)))
    (X : D.Ob) : C.Table N where
  obj i := (pt i).ob X
  arr e := (edge e).app X

variable [C.Ab]

/-- A wide subcategory of diagrams. -/
structure Rack (P : C.Table N → Prop) where
  cat : Sheet
  [ab : cat.Ab]
  pt : N.V → cat.Map C
  edge (e : N.E) : (pt (N.src e)).Trans (pt (N.tgt e))
  total (i) : (pt i).Total
  [pp : ∀ i, (pt i).PP]
  add (i) : (pt i).StrictAdd
  sub (i) : (pt i).StrictSub
  quot (i) : (pt i).StrictQuot
  bij : Function.Injective (tableOf pt edge)
  range (T) : (∃ X, tableOf pt edge X = T) ↔ P T
  faithful {f g : cat.Arr} :
    f.Par g → (∀ i, (pt i).arr f = (pt i).arr g) → f = g
  full {X Y f} :
    (tableOf pt edge X).IsHom (tableOf pt edge Y) f →
      ∃ g, Arr.On g X Y ∧ ∀ i, (pt i).arr g = f i

namespace Rack
variable {P : C.Table N → Prop} (R : Rack P)

instance : R.cat.Ab := R.ab
instance (i) : (R.pt i).Total := R.total i
instance (i) : (R.pt i).PP := R.pp i
instance (i) : (R.pt i).StrictAdd := R.add i
instance (i) : (R.pt i).StrictSub := R.sub i
instance (i) : (R.pt i).StrictQuot := R.quot i

def table (X : R.cat.Ob) : C.Table N := tableOf R.pt R.edge X

@[simp] lemma obj_table (X : R.cat.Ob) (i) :
    (R.table X).obj i = (R.pt i).ob X := rfl

@[simp] lemma arr_table (X : R.cat.Ob) (e) :
    (R.table X).arr e = (R.edge e).app X := rfl

lemma valid (X : R.cat.Ob) : (R.table X).Valid :=
  fun e => (R.edge e).on X

lemma property (X : R.cat.Ob) : P (R.table X) := (R.range _).mp ⟨X, rfl⟩

lemma table_injective : Function.Injective R.table := R.bij

lemma ext_ob {X Y : R.cat.Ob}
    (hp : ∀ i, (R.pt i).ob X = (R.pt i).ob Y)
    (he : ∀ e, (R.edge e).app X = (R.edge e).app Y) : X = Y :=
  R.table_injective (Table.ext (funext hp) (funext he))

lemma exists_ob {T} (h : P T) : ∃ X, R.table X = T := (R.range _).mpr h

def liftOb (T : C.Table N) : R.cat.Ob := by
  classical
  exact if h : P T then (R.exists_ob h).choose else 0

lemma table_liftOb {T : C.Table N} (h : P T) : R.table (R.liftOb T) = T := by
  rw [liftOb, dite_eq_left h]
  exact (R.exists_ob h).choose_spec

@[simp] lemma liftOb_table (X : R.cat.Ob) : R.liftOb (R.table X) = X :=
  R.table_injective (R.table_liftOb (R.property X))

def raw (f : R.cat.Arr) (i : N.V) : C.Arr :=
  (R.pt i).arr f

@[simp] lemma raw_apply (f : R.cat.Arr) (i) :
    R.raw f i = (R.pt i).arr f := rfl

lemma isHom_raw (f : R.cat.Arr) :
    (R.table f.src).IsHom (R.table f.tgt) (R.raw f) where
  on i := ⟨(R.pt i).src_arr f, (R.pt i).tgt_arr f⟩
  comm e := (R.edge e).natural' f
    (Map.Total.all _) (Map.Total.all _)

end Rack

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Restriction categories: RRack/Balanced/RPack/RRegular/RTheory and R -/

namespace Conjectures.Bsd.SeedC03.Coh

open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV)

variable (W : Coh) [W.Here] (P : GoodSet)

/-- A rack for restriction families. -/
abbrev RRack := Rack (fun F : W.C.RF => F.IsRF P)

/-- A balanced cut: saturated, edge-stable, neutral on tape,
and ranks proportional with the same factor at all vertices. -/
structure Balanced (F : W.C.RF) (U : SlotV → W.C.Cut) : Prop extends F.IsCut U where
  saturated (i) : W.Saturated (F.obj i) (U i)
  neutral (w) : W.Neutral ((F.T w).sub (U (.tape w)))
  rank : ∃ z, ∀ i, W.r ((F.obj i).sub (U i)) = z * i.scale

/-- A rack for restriction families, with multiplier as length. -/
structure RPack where
  rack : W.RRack P
  [length : rack.cat.Length]
  [ranked : rack.cat.Ranked]
  [complete : rack.cat.Complete]
  rho (X : rack.cat.Ob) : (rack.table X).ρ = X.rk

/-- Exactness and rigidity in the given system. -/
class RRegular : Prop extends W.KD P where
  sd {F G : W.C.RF} : F.IsRF P → G.IsRF P → ∀ i,
    W.d (F.obj i) * G.ρ = W.d (G.obj i) * F.ρ
  balanced {F : W.C.RF} {U} : F.IsRF P → W.Balanced F U → (F.sub U).IsRF P
  right {F : W.C.RF} {A} : F.IsRF P → W.Neutral A → (F.right A).IsRF P
  pack : Nonempty (W.RPack P)

/-- Existence of regular restriction categories. -/
class RTheory : Prop where
  regular (W : Coh) [W.Here] (P : GoodSet) [W.KD P] : W.RRegular P

/-- Kernel degree proportionality theory. -/
class KDTheory : Prop where
  kd (W : Coh) [W.Here] [W.Scaled] [W.TorComplete] (P : GoodSet) : W.KD P

variable [W.RRegular P]

def rpack : W.RPack P := Classical.choice RRegular.pack

def rack : W.RRack P := (W.rpack P).rack

/-- The restriction category. -/
abbrev R : Sheet := (W.rack P).cat

instance : (W.R P).Length := (W.rpack P).length
instance : (W.R P).Ranked := (W.rpack P).ranked
instance : (W.R P).Complete := (W.rpack P).complete

variable {P}

/-- Underlying restriction family. -/
abbrev rf (X : (W.R P).Ob) : W.C.RF := (W.rack P).table X

theorem isRF (X : (W.R P).Ob) : (W.rf X).IsRF P := (W.rack P).property X

theorem rho_rf (X : (W.R P).Ob) : (W.rf X).ρ = X.rk := (W.rpack P).rho X

end Conjectures.Bsd.SeedC03.Coh

/-! ## Transport across strong extensions and restriction theory -/

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh

/-- Transport of restriction laws along strong extensions. -/
class RFTransport : Prop where
  map {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.Here] {X : W.C.RF} {P : GoodSet} :
    X.IsRF P → (F.c.table X).IsRF P
  reflect {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.Here] {X : W.C.RF} {P : GoodSet} :
    X.Valid → (F.c.table X).IsRF P → X.IsRF P

/-- Exactness and transport services for the restriction categories. -/
class RestrictionTheory : Prop extends RFTransport, Coh.RTheory where
  regular_here (W : Coh) [W.Here] [W.TorComplete] [W.Scaled] (P : GoodSet) : W.RRegular P

end Conjectures.Bsd.SeedC04
