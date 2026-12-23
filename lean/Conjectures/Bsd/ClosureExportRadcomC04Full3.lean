import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full2b
import Conjectures.Bsd.ClosureExportRadcomC04Full
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC06Ext8
import Conjectures.Bsd.ClosureExportRadcomC06Ext9
import Conjectures.Bsd.ClosureExportRadcomC06Ext10
import Conjectures.Bsd.ClosureExportRadcomC05Ext2
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC10C13c
import Conjectures.Bsd.ClosureExportRadcomC10C13d
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-!
BSD desk C04Full3: P20 first (Strong.CompEq/Trim/TrimTheory, BookData.Page,
Coh.BookClear/Book/Bookable, BookData.Keep) and the C04 restriction-family
foundations (Sheet Net/Table, Sheet.RF, Isogeny, Place.LocalIso/Sharp,
TapeDefs, BaseRF..IsRF, Coh.KD).

Carrier: Wire.eq from C02/Book/Page.lean, inlined as a Mathlib-only
injectivity of bit-word alphabets.

Over C04Full2/C04Full/C06Ext3/C03ext5c/C03ext5d/C03ext5b2/C10C13b (C06Ext4
and C07C08 through C04Full2/C10C13b).  RRegular/RTheory/RFTransport and the
Rack layer stay blocked (see REPORT).
-/

noncomputable section

open scoped BigOperators Classical Topology

open Filter
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC07 (logPrime)
open ProbabilityTheory

namespace Conjectures.Bsd

/-- Carrier: a bijection of bit words forces equal lengths. -/
theorem ClosureExportRadcomC04Full3 :
    ∀ {n m : ℕ}, (Fin n → Bool) ≃ (Fin m → Bool) → n = m := by
  intro n m e
  have h : Nat.card (Fin n → Bool) = Nat.card (Fin m → Bool) := Nat.card_congr e
  have h2 : 2 ^ n = 2 ^ m := by simpa [Nat.card_eq_fintype_card] using h
  exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective h2

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Information

variable {A α : Type*}

/-- Probability of a predicate under the uniform distribution on the source type. -/
def prob (p : A → Prop) : ℝ :=
  Nat.card {a // p a} / (Nat.card A : ℝ)

/-- Probability mass of a fiber. -/
def mass (f : A → α) (i : α) : ℝ := prob fun a => f a = i

/-- Uniform output when the source is uniform. -/
def Uniform (f : A → α) : Prop :=
  ∀ i : α, Nat.card {a // f a = i} * Nat.card α = Nat.card A

/-- Shannon entropy of an observation, under uniform input. -/
def info (f : A → α) : ℝ :=
  (∑' a, -Real.log (mass f (f a))) / (Nat.card A : ℝ)

end Conjectures.Bsd.SeedC03.HeckeWeil.Information

namespace Conjectures.Bsd.SeedC02.BookData

open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform info)

/-- A page: a compatible family of balanced readings on a binary word alphabet. -/
structure Page (A : Type) (X : Type*) [BTCone X] (ok : X → Prop) where
  read {α : Type} : (A → α) → X
  read_map {α β : Type} {f : A → α} :
    Uniform f → ∀ e : α ≃ β, read (fun a => e (f a)) = read f
  read_joint {α β : Type} {f : A → α} {g : A → β} :
    Uniform (fun a => (f a, g a)) → read (fun a => (f a, g a)) = cadd (read f) (read g)
  read_ok {α : Type} {f : A → α} :
    Uniform f → ok (read f)
  displ_zero {α : Type} {f : A → α} :
    Uniform f → displ 0 (read f) = readLaw α
  opp {α : Type} {f : A → α} :
    Uniform f → ∃ y, ok y ∧ displ 0 y = readLaw α ∧ cadd (read f) y = 0
  displ_read {α β : Type} {f : A → α} {g : A → β} :
    Uniform f → Uniform g →
    displ (read f) (read g) = ProbabilityTheory.gaussianReal 0 (dist (read f) (read g) ^ 2).toNNReal
  dist_le_info {α : Type} [AddCommGroup α] {f g : A → α} :
    Uniform f → Uniform g →
    dist (read f) (read g) ≤ 8 * Real.sqrt (info (fun a => f a - g a))

end Conjectures.Bsd.SeedC02.BookData

namespace Conjectures.Bsd.SeedC03.Coh

open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform info)

/-- All level cuts rational of degree zero. -/
def BookClear (W : Coh) [W.Metric] (A : W.C.Ob) (x : (W.η.ob A).Flag) : Prop :=
  ∀ t : ℝ, W.Reg A (x.atCut t) ∧ W.deg A (x.atCut t) = 0

/-- A compatible system of actions and balanced readings on binary objects. -/
structure Book (W : Coh) [W.Metric] where
  bit : W.C.Ob
  neutral : W.Neutral bit
  rank : W.r bit = 1
  perm {n} : Equiv.Perm (Wire n) → W.C.Arr
  perm_on {n} (g : Equiv.Perm (Wire n)) :
    Arr.On (perm g) (bit ^ n) (bit ^ n)
  perm_iso {n} (g : Equiv.Perm (Wire n)) :
    (perm g).Iso
  perm_refl (n) :
    perm (Equiv.refl (Wire n)) = (bit ^ n).id
  perm_trans {n} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = Arr.comp (perm f) (perm g)
  perm_par {n m k} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm (Wire.par h g f) = Arr.comp (perm g) (perm f)
  perm_swap {n m k} (h : n + m = k) (h' : m + n = k) :
    perm (Wire.swap h h') = (bit ^ n).swap (bit ^ m)
  page (n) : Page (Wire n) (W.η.ob (bit ^ n)).Flag (BookClear W (bit ^ n))
  perm_read {n} {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α}
      (hf : Uniform f) (t : ℝ) :
    (W.η.arr (perm g)).map (((page n).read (f ∘ g)).atCut t) =
      ((page n).read f).atCut t
  read_pad {n m k} {α : Type} (h : n + m = k) {f : Wire n → α}
      (hf : Uniform f) (t : ℝ) :
    ((page k).read (Wire.pad h f)).atCut t =
      ((page n).read f).atCut t * (W.η.ob (bit ^ m)).full

/-- Bookability: existence of a book. -/
def Bookable (W : Coh) [W.Metric] : Prop := Nonempty W.Book

namespace Strong

variable {Z W V : Coh}

/-- Composition equality G o F = H for strong maps. -/
structure CompEq [Z.Strict] [W.Strict] [V.Strict]
    (G : Strong W V) (F : Strong Z W) (H : Strong Z V) : Prop where
  g_ob (x) : G.g.ob (F.g.ob x) = H.g.ob x
  g_arr (x) : G.g.arr (F.g.arr x) = H.g.arr x
  g_cut (x) : G.g.cut (F.g.cut x) = H.g.cut x
  c_ob (x) : G.c.ob (F.c.ob x) = H.c.ob x
  c_arr (x) : G.c.arr (F.c.arr x) = H.c.arr x
  c_cut (x) : G.c.cut (F.c.cut x) = H.c.cut x

/-- Strong map exhibiting the source as a trimming. -/
class Trim [W.Core] [W.Dense] [W.Trimmed] [V.Core] (F : Strong W V) : Prop where
  equiv : F.c.IsEquiv
  surj : Function.Surjective F.c.ob
  liftCut {A X} : W.Bundle A → V.Visible (F.c.ob A) X →
    ∃ Y, Y ≤ (W.η.ob A).full ∧ F.g.cut Y = X
  liftIso {A f} : f.src = F.g.ob A → f.Iso →
    ∃ g, g.src = A ∧ g.Iso ∧ F.g.arr g = f

end Strong

/-- Existence of trims and the strict factorization property. -/
class TrimTheory : Prop where
  exists_trim (V : Coh) [V.Core] :
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (F : Strong W V), F.Trim
  factor {Z W V : Coh} [Z.Core] [Z.Dense] [Z.Trimmed]
      [W.Core] [W.Dense] [W.Trimmed] [V.Core]
      (F : Strong W V) [F.Trim] (H : Strong Z V) :
    ∃ G : Strong Z W, F.CompEq G H

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC02.BookData

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Coh (Bookable)

/-- Bookability is preserved through strong extension and trimming. -/
class Keep : Prop where
  strong {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    (h : W.Bookable) : V.Bookable
  trim {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core] (F : W.Strong V)
    [F.Trim] (h : V.Bookable) : W.Bookable

end Conjectures.Bsd.SeedC02.BookData

/-! ## P15/P04: Net/Table/IsHom/IsCut and the Sheet.RF restriction vocabulary -/

namespace Conjectures.Bsd.SeedC03.Sheet

/-- A small directed multigraph (loops allowed). -/
structure Net where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- A raw diagram in C of shape N. -/
structure Table (C : Sheet) (N : Net) where
  obj : N.V → C.Ob
  arr : N.E → C.Arr

namespace Table
variable {C : Sheet} {N : Net}

/-- Two tables are equal when objects and arrows agree. -/
theorem ext {X Y : C.Table N} (hobj : X.obj = Y.obj) (harr : X.arr = Y.arr) : X = Y := by
  rcases X with ⟨xo, xa⟩
  rcases Y with ⟨yo, ya⟩
  dsimp only at hobj harr
  rw [hobj, harr]

/-- Edges have the right endpoints. -/
def Valid (X : C.Table N) : Prop :=
  ∀ e, Arr.On (X.arr e) (X.obj (N.src e)) (X.obj (N.tgt e))

/-- A morphism (assumes both diagrams valid). -/
structure IsHom (X Y : C.Table N) (f : N.V → C.Arr) : Prop where
  on (i) : Arr.On (f i) (X.obj i) (Y.obj i)
  comm (e) : Arr.comp (f (N.tgt e)) (X.arr e) = Arr.comp (Y.arr e) (f (N.src e))

/-- A pointwise cut stable under edges. -/
structure IsCut (X : C.Table N) (U : N.V → C.Cut) : Prop where
  le (i) : U i ≤ (X.obj i).full
  stable (e) : (X.arr e).map (U (N.src e)) ≤ U (N.tgt e)

instance : Zero (C.Table N) := ⟨⟨fun _ => 0, fun _ => (0 : C.Ob).id⟩⟩

instance : HasPlus (C.Table N) :=
  ⟨fun X Y => ⟨fun i => HasPlus.plus (X.obj i) (Y.obj i),
    fun e => HasPlus.plus (X.arr e) (Y.arr e)⟩⟩

@[simp] lemma obj_zero (i) : (0 : C.Table N).obj i = 0 := rfl
@[simp] lemma arr_zero (e) : (0 : C.Table N).arr e = (0 : C.Ob).id := rfl
@[simp] lemma obj_plus (X Y : C.Table N) (i) :
    (HasPlus.plus X Y).obj i = HasPlus.plus (X.obj i) (Y.obj i) := rfl
@[simp] lemma arr_plus (X Y : C.Table N) (e) :
    (HasPlus.plus X Y).arr e = HasPlus.plus (X.arr e) (Y.arr e) := rfl

lemma valid_zero : (0 : C.Table N).Valid := fun _ => ⟨rfl, rfl⟩

end Table

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC04

/-- Indexing radix shifts by a prime and two width endpoints. -/
structure RadialE where
  p : Nat.Primes
  src : ℝ
  tgt : ℝ

abbrev radialNet : Net := ⟨ℝ, RadialE, RadialE.src, RadialE.tgt⟩

/-- Restriction quiver vertices. -/
inductive SlotV
  | tape (w : ℝ)
  | slot (B : Box) (w : ℝ)

/-- Restriction quiver edges. -/
inductive SlotE
  | tape (e : RadialE)
  | slot (B : Box) (e : RadialE)
  | eval (B : Box) (w : ℝ)
  | res (B A : Box) (w : ℝ)

abbrev SlotE.src : SlotE → SlotV
  | .tape e => .tape e.src
  | .slot B e => .slot B e.src
  | .eval _ w => .tape w
  | .res B _ w => .slot B w

abbrev SlotE.tgt : SlotE → SlotV
  | .tape e => .tape e.tgt
  | .slot B e => .slot B e.tgt
  | .eval B w => .slot B w
  | .res _ A w => .slot A w

abbrev rfNet : Net := ⟨SlotV, SlotE, SlotE.src, SlotE.tgt⟩

namespace SlotV

/-- Normalized vertex rank. -/
def scale : SlotV → ℝ
  | .tape w => max w 0
  | .slot B _ => B.mass

@[simp] theorem scale_tape (w : ℝ) : scale (.tape w) = max w 0 := rfl
@[simp] theorem scale_slot (B : Box) (w : ℝ) : scale (.slot B w) = B.mass := rfl

theorem scale_nonneg : ∀ i, 0 ≤ scale i
  | .tape _ => le_max_right ..
  | .slot B _ => B.mass_nonneg

end SlotV

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC04 (RadialE SlotV SlotE radialNet rfNet Box GoodSet)
open Conjectures.Bsd.SeedC07 (logPrime)

abbrev Radial (C : Sheet) := C.Table radialNet
abbrev RF (C : Sheet) := C.Table rfNet

namespace Table
variable {C : Sheet}

abbrev rad (X : C.Radial) (p : Nat.Primes) (u v : ℝ) : C.Arr :=
  X.arr ⟨p, u, v⟩

abbrev tape (F : C.RF) : C.Radial where
  obj w := F.obj (.tape w)
  arr e := F.arr (.tape e)

abbrev slot (F : C.RF) (B : Box) : C.Radial where
  obj w := F.obj (.slot B w)
  arr e := F.arr (.slot B e)

abbrev T (F : C.RF) (w : ℝ) : C.Ob :=
  F.obj (.tape w)

abbrev S (F : C.RF) (B : Box) (w : ℝ) : C.Ob :=
  F.obj (.slot B w)

abbrev eval (F : C.RF) (B : Box) (w : ℝ) : C.Arr :=
  F.arr (.eval B w)

abbrev res (F : C.RF) (B A : Box) (w : ℝ) : C.Arr :=
  F.arr (.res B A w)

variable {X Y : C.Radial} {F F' : C.RF}

namespace Valid

theorem rad (h : X.Valid) (p : Nat.Primes) (u v : ℝ) :
    Arr.On (X.rad p u v) (X.obj u) (X.obj v) :=
  h _

theorem tape (h : F.Valid) : F.tape.Valid := fun e => h (.tape e)

theorem slot (h : F.Valid) (B : Box) : (F.slot B).Valid := fun e => h (.slot B e)

theorem eval (h : F.Valid) (B : Box) (w : ℝ) :
    Arr.On (F.eval B w) (F.T w) (F.S B w) :=
  h _

theorem res (h : F.Valid) (B A : Box) (w : ℝ) :
    Arr.On (F.res B A w) (F.S B w) (F.S A w) :=
  h _

end Valid

/-- Diagram identities, tape and rank laws. -/
structure RadialLaws (X : C.Radial) (P : GoodSet) : Prop where
  valid : X.Valid
  rad_zero {p : Nat.Primes} {u v : ℝ} (h : ¬ (p ∈ P ∧ u ≤ v)) :
    X.rad p u v = (X.obj u).zero (X.obj v)
  rad_self {p : Nat.Primes} (hp : p ∈ P) (u : ℝ) :
    X.rad p u u = (X.obj u).id
  rad_comp (p : Nat.Primes) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    Arr.comp (X.rad p v w) (X.rad p u v) = X.rad p u w
  rad_comm (p q : Nat.Primes) {u v v' w : ℝ} (h : v - u = w - v') :
    Arr.comp (X.rad q v w) (X.rad p u v) = Arr.comp (X.rad p v' w) (X.rad q u v')

/-- Restriction-family laws on the slot diagram. -/
structure RFLaws (F : C.RF) (P : GoodSet) : Prop where
  tape_laws : F.tape.RadialLaws P
  slot_laws (B : Box) : (F.slot B).RadialLaws P
  eval_hom (B : Box) : F.tape.IsHom (F.slot B) (F.eval B)
  res_hom (B A : Box) : (F.slot B).IsHom (F.slot A) (F.res B A)
  res_zero {B A : Box} (h : ¬ A ≤ B) (w : ℝ) :
    F.res B A w = (F.S B w).zero (F.S A w)
  res_self (B : Box) (w : ℝ) :
    F.res B B w = (F.S B w).id
  res_comp {B A D : Box} (ha : A ≤ B) (hd : D ≤ A) (w : ℝ) :
    Arr.comp (F.res A D w) (F.res B A w) = F.res B D w
  res_eval {B A : Box} (ha : A ≤ B) (w : ℝ) :
    Arr.comp (F.res B A w) (F.eval B w) = F.eval A w

theorem RFLaws.valid {P : GoodSet} (h : F.RFLaws P) : F.Valid := by
  intro e
  cases e with
  | tape e => exact h.tape_laws.valid e
  | slot B e => exact (h.slot_laws B).valid e
  | eval B w => exact (h.eval_hom B).on w
  | res B A w => exact (h.res_hom B A).on w

namespace IsHom

theorem rad {m : ℝ → C.Arr} (hm : X.IsHom Y m) (p : Nat.Primes) (u v : ℝ) :
    Arr.comp (m v) (X.rad p u v) = Arr.comp (Y.rad p u v) (m u) :=
  hm.comm ⟨p, u, v⟩

variable {m : SlotV → C.Arr} (hm : F.IsHom F' m)
include hm

theorem tape : F.tape.IsHom F'.tape (fun w ↦ m (.tape w)) :=
  ⟨fun _ ↦ hm.on _, fun _ ↦ hm.comm (.tape _)⟩

theorem slot (B : Box) : (F.slot B).IsHom (F'.slot B) (fun w ↦ m (.slot B w)) :=
  ⟨fun _ ↦ hm.on _, fun _ ↦ hm.comm (.slot B _)⟩

theorem eval (B : Box) (w : ℝ) :
    Arr.comp (m (.slot B w)) (F.eval B w) = Arr.comp (F'.eval B w) (m (.tape w)) :=
  hm.comm _

theorem res (B A : Box) (w : ℝ) :
    Arr.comp (m (.slot A w)) (F.res B A w) = Arr.comp (F'.res B A w) (m (.slot B w)) :=
  hm.comm _

end IsHom

theorem isHom_radial {m : ℝ → C.Arr}
    (on : ∀ u, Arr.On (m u) (X.obj u) (Y.obj u))
    (rad : ∀ p u v, Arr.comp (m v) (X.rad p u v) = Arr.comp (Y.rad p u v) (m u)) :
    X.IsHom Y m :=
  ⟨on, fun _ ↦ rad _ _ _⟩

theorem isHom_rf {m : SlotV → C.Arr}
    (tape : F.tape.IsHom F'.tape (fun w ↦ m (.tape w)))
    (slot : ∀ B, (F.slot B).IsHom (F'.slot B) (fun w ↦ m (.slot B w)))
    (eval : ∀ B w, Arr.comp (m (.slot B w)) (F.eval B w) = Arr.comp (F'.eval B w) (m (.tape w)))
    (res : ∀ B A w, Arr.comp (m (.slot A w)) (F.res B A w) = Arr.comp (F'.res B A w) (m (.slot B w))) :
    F.IsHom F' m where
  on
    | .tape w => tape.on w
    | .slot B w => (slot B).on w
  comm
    | .tape e => tape.comm e
    | .slot B e => (slot B).comm e
    | .eval B w => eval B w
    | .res B A w => res B A w

theorem ext_radial
    (obj : ∀ w, X.obj w = Y.obj w)
    (rad : ∀ p u v, X.rad p u v = Y.rad p u v) : X = Y :=
  Table.ext (funext obj) (funext fun _ ↦ rad ..)

theorem ext_rf
    (tape : F.tape = F'.tape)
    (slot : ∀ B, F.slot B = F'.slot B)
    (eval : ∀ B w, F.eval B w = F'.eval B w)
    (res : ∀ B A w, F.res B A w = F'.res B A w) :
    F = F' := by
  apply Table.ext
  · funext v
    cases v with
    | tape w => exact congrArg (fun X : C.Radial ↦ X.obj w) tape
    | slot B w => exact congrArg (fun X : C.Radial ↦ X.obj w) (slot B)
  · funext e
    cases e with
    | tape e => exact congrArg (fun X : C.Radial ↦ X.arr e) tape
    | slot B e => exact congrArg (fun X : C.Radial ↦ X.arr e) (slot B)
    | eval B w => exact eval B w
    | res B A w => exact res B A w

end Table

namespace Radial
variable {C : Sheet}

def make (obj : ℝ → C.Ob) (rad : Nat.Primes → ℝ → ℝ → C.Arr) : C.Radial where
  obj := obj
  arr e := rad e.p e.src e.tgt

variable (x : ℝ → C.Ob) (r : Nat.Primes → ℝ → ℝ → C.Arr)

@[simp] theorem obj_make : (make x r).obj = x := rfl
@[simp] theorem rad_make (p : Nat.Primes) (u v : ℝ) : (make x r).rad p u v = r p u v := rfl

end Radial

namespace RF
variable {C : Sheet}

def make (tape : C.Radial) (slot : Box → C.Radial) (eval : Box → ℝ → C.Arr)
    (res : Box → Box → ℝ → C.Arr) : C.RF where
  obj
    | .tape w => tape.obj w
    | .slot B w => (slot B).obj w
  arr
    | .tape e => tape.arr e
    | .slot B e => (slot B).arr e
    | .eval B w => eval B w
    | .res B A w => res B A w

variable (t : C.Radial) (s : Box → C.Radial) (e : Box → ℝ → C.Arr)
    (r : Box → Box → ℝ → C.Arr)

@[simp] theorem tape_make : (make t s e r).tape = t := rfl
@[simp] theorem slot_make (B : Box) : (make t s e r).slot B = s B := rfl
@[simp] theorem T_make (w : ℝ) : (make t s e r).T w = t.obj w := rfl
@[simp] theorem S_make (B : Box) (w : ℝ) : (make t s e r).S B w = (s B).obj w := rfl
@[simp] theorem eval_make (B : Box) (w : ℝ) : (make t s e r).eval B w = e B w := rfl
@[simp] theorem res_make (B A : Box) (w : ℝ) : (make t s e r).res B A w = r B A w := rfl

end RF

end Conjectures.Bsd.SeedC03.Sheet


/-! ## Isogeny and sharp isogenies (Coh.Place.LocalIso/Sharp) -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet

/-- Generically invertible integral map of bundles. -/
structure Isogeny (W : Coh) (A B : W.C.Ob) (f : W.C.Arr) : Prop where
  source : W.Bundle A
  target : W.Bundle B
  on : Arr.On f A B
  generic : (W.η.arr f).Iso

namespace Place
variable {W : Coh} (v : W.Place)

/-- Locally invertible map (all reductions at nonnegative durations). -/
def LocalIso (f : W.C.Arr) : Prop :=
  ∀ d, 0 ≤ d → (v.redArr d f).Iso

/-- Locally epic map (all reductions at nonnegative durations). -/
def LocalEpi (f : W.C.Arr) : Prop :=
  ∀ d, 0 ≤ d → (v.redArr d f).Epi

/-- Sharp isogeny with depths [lo, hi]. -/
structure Sharp (A B : W.C.Ob) (f : W.C.Arr) (lo hi : ℝ) : Prop extends
    W.Isogeny A B f where
  nonneg : 0 ≤ lo
  le : lo ≤ hi
  lower : f.im ≤ v.power lo B
  upper : v.power hi B ≤ f.im

theorem Sharp.hi_nonneg {W : Coh} {v : W.Place} {A B : W.C.Ob} {f : W.C.Arr} {lo hi : ℝ}
    (h : v.Sharp A B f lo hi) : 0 ≤ hi :=
  h.nonneg.trans h.le

/-- Sharp with some finite depths. -/
def IsSharp (A B : W.C.Ob) (f : W.C.Arr) : Prop :=
  ∃ lo hi, v.Sharp A B f lo hi

theorem Sharp.isSharp {W : Coh} {v : W.Place} {A B : W.C.Ob} {f : W.C.Arr} {lo hi : ℝ}
    (h : v.Sharp A B f lo hi) : v.IsSharp A B f :=
  ⟨_, _, h⟩

end Place

end Conjectures.Bsd.SeedC03.Coh

/-! ## Tape conditions, evaluation kernel and defect -/

namespace Conjectures.Bsd.SeedC03.Sheet.Table

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV)
open Conjectures.Bsd.SeedC07 (logPrime)

variable {W : Coh}

section Joint
variable (F : W.C.RF) {ι : Type*} [Finite ι]

abbrev slots (B : ι → Box) (w : ℝ) : W.C.Stack ι :=
  stack (fun i ↦ F.S (B i) w)

@[simp] theorem slots_part (B : ι → Box) (w : ℝ) (i : ι) :
    (F.slots B w).part i = F.S (B i) w := rfl

def joint (B : ι → Box) (w : ℝ) : W.C.Arr :=
  (F.slots B w).lift (F.T w) (fun i ↦ F.eval (B i) w)

def jointRes (B : Box) (A : ι → Box) (w : ℝ) : W.C.Arr :=
  (F.slots A w).lift (F.S B w) (fun i ↦ F.res B (A i) w)

theorem joint_on (B : ι → Box) (w : ℝ) :
    Arr.On (F.joint B w) (F.T w) ((F.slots B w).total) :=
  ⟨rfl, rfl⟩

theorem jointRes_on (B : Box) (A : ι → Box) (w : ℝ) :
    Arr.On (F.jointRes B A w) (F.S B w) ((F.slots A w).total) :=
  ⟨rfl, rfl⟩

end Joint

/-- Normalized radial rank. -/
def mult (X : W.C.Radial) : ℝ := W.r (X.obj 1)

/-- Multiplier. -/
def ρ (F : W.C.RF) : ℝ := F.tape.mult

@[simp] theorem tape_mult (F : W.C.RF) : F.tape.mult = F.ρ := rfl

/-- Tape conditions. -/
structure IsTape (X : W.C.Radial) (P : GoodSet) : Prop extends X.RadialLaws P where
  neutral (w : ℝ) : W.Neutral (X.obj w)
  rank (w : ℝ) : W.r (X.obj w) = X.mult * max w 0
  two {p q : Nat.Primes} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Arr.copair (X.rad p u (u + v)) (X.rad q v (u + v))).Iso

theorem IsTape.bundle {X : W.C.Radial} {P : GoodSet} (h : X.IsTape P) (w : ℝ) :
    W.Bundle (X.obj w) :=
  Coh.Neutral.bundle (h.neutral w)

/-- Uniform bound on slot degrees. -/
def Bound (F : W.C.RF) (K : ℝ) : Prop :=
  ∀ (B : Box) (w : ℝ), W.d (F.S B w) ≤ F.ρ * B.vol * (w + K * B.allowance)

/-- Generic evaluation kernel. -/
def evalKer (F : W.C.RF) (B : Box) (w : ℝ) : W.G.Cut :=
  (W.η.arr (F.eval B w)).ker

/-- Loss from the tape quotient to the slot along evaluation. -/
def defect (F : W.C.RF) (B : Box) (w : ℝ) : ℝ :=
  W.d (F.S B w) + W.deg (F.T w) (F.evalKer B w)

/-! ## Restriction families: BaseRF..IsRF -/

variable [W.Here]

/-- Diagram identities, tape, rank, period isomorphisms. -/
structure BaseRF (F : W.C.RF) (P : GoodSet) : Prop extends F.RFLaws P where
  tape : F.tape.IsTape P
  bundle_S (B : Box) (w : ℝ) : W.Bundle (F.S B w)
  rank_S (B : Box) (w : ℝ) : W.r (F.S B w) = F.ρ * B.mass
  period {p : Nat.Primes} (hp : p ∈ P) {h : ℝ}
      {ι : Type} [Finite ι] {A : ι → Box} (part : Box.Period p h A) :
    (W.place p).LocalIso (F.joint A (h * logPrime p))

/-- Weakened package supporting period arguments. -/
structure PeriodRF (F : W.C.RF) (P : GoodSet) : Prop extends F.BaseRF P where
  other (B : Box) {p q : Nat.Primes} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
      {u v : ℝ} (hu : u ≤ v) :
    (W.place p).LocalIso ((F.slot B).rad q u v)

structure SharpRF (F : W.C.RF) (P : GoodSet) : Prop extends F.PeriodRF P where
  sharp (B : Box) {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    (W.place p).Sharp (F.S B u) (F.S B v) ((F.slot B).rad p u v)
      (B.lowDepth p (v - u)) (B.highDepth p (v - u))

/-- Weak restriction family. -/
structure WeakRF (F : W.C.RF) (P : GoodSet) : Prop extends F.SharpRF P where
  bound : ∃ K, F.Bound K
  crossing {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
      {B A : Box} (align : Box.Aligned p d B A) :
    ∀ᶠ w in atTop,
      ((W.place p).redArr d (F.eval B w)).ker ≤ ((W.place p).redArr d (F.eval A w)).ker

/-- Restriction family. -/
structure IsRF (F : W.C.RF) (P : GoodSet) : Prop extends F.WeakRF P where
  full (B : Box) : Tendsto (F.defect B) atTop (𝓝 0)

namespace BaseRF
variable {F : W.C.RF} {P : GoodSet} (h : F.BaseRF P)
include h

theorem rank_T (w : ℝ) : W.r (F.T w) = F.ρ * max w 0 :=
  h.tape.rank w

theorem bundle_T (w : ℝ) : W.Bundle (F.T w) :=
  h.tape.bundle w

theorem rank (i : SlotV) : W.r (F.obj i) = F.ρ * i.scale := by
  cases i with
  | tape w => exact h.rank_T w
  | slot B w => exact h.rank_S B w

theorem bundle (i : SlotV) : W.Bundle (F.obj i) := by
  cases i with
  | tape w => exact h.bundle_T w
  | slot B w => exact h.bundle_S B w

end BaseRF

/-- Specification of the crossing. -/
structure IsCross (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box)
    (m : ℝ → W.C.Arr) : Prop where
  on (w : ℝ) : Arr.On (m w) ((W.place p).red d (F.S B w)) ((W.place p).red d (F.S A w))
  eval (w : ℝ) :
    Arr.comp (m w) ((W.place p).redArr d (F.eval B w)) =
      (W.place p).redArr d (F.eval A w)
  rad (q : Nat.Primes) (u v : ℝ) :
    Arr.comp (m v) ((W.place p).redArr d ((F.slot B).rad q u v)) =
      Arr.comp ((W.place p).redArr d ((F.slot A).rad q u v)) (m u)

open Classical in
/-- Crossing on reductions. -/
def cross (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box) : ℝ → W.C.Arr :=
  if h : ∃ m, F.IsCross p d B A m then h.choose
  else fun w ↦ ((W.place p).red d (F.S B w)).zero ((W.place p).red d (F.S A w))

theorem cross_on (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box) (w : ℝ) :
    Arr.On (F.cross p d B A w) ((W.place p).red d (F.S B w))
      ((W.place p).red d (F.S A w)) := by
  unfold cross
  split
  · rename_i h
    exact h.choose_spec.on w
  · exact ⟨rfl, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Table

/-! ## Kernel degree proportionality -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box)

/-- Kernel degree proportionality. -/
class KD (W : Coh) [W.Here] (P : GoodSet) : Prop where
  prop {F G : W.C.RF} : F.WeakRF P → G.WeakRF P → ∀ (B : Box) (w : ℝ),
    W.deg (F.T w) (F.evalKer B w) * G.ρ = W.deg (G.T w) (G.evalKer B w) * F.ρ

theorem deg_evalKer_prop {W : Coh} [W.Here] {P : GoodSet} [W.KD P]
    {F G : W.C.RF} (hf : F.WeakRF P) (hg : G.WeakRF P) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) * G.ρ = W.deg (G.T w) (G.evalKer B w) * F.ρ :=
  KD.prop hf hg B w

end Conjectures.Bsd.SeedC03.Coh
