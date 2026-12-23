import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC06Ext7
import Conjectures.Bsd.ClosureExportRadcomC06Ext8
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC10C13c

/-!
BSD desk C10C13d: CatLayer then Grid (generic Gamma).

Carrier: finite measurable partition lemma of_local_measurable
(source C12/Calibration/Local.lean:16), inlined Mathlib-only.

Exported pieces:
* Ob.Hom / Ob.End over C.Arr (Cat/Hom.lean), with Ring (X.Hom X);
* Center instances and CommRing C.Center, Ob.center, Linear.ofScalar,
  C.scalar (Cat/Linear/Basic.lean), and Algebra K (X.Hom X);
* Grid over a generic torsion group Gamma, with color/zone/Commutes,
  Reindex and IsProd (C11/Sec/Grid.lean);
* WordGrid data interface (letter and word grids), without Valid/Integral.

Blocked and disclosed in REPORT_c10c13d.md: Grid.lane/mask (Selector),
Grid.Integral and WordGrid.Valid/Integral (Chart.Integral; reTen/splitTen),
StageA / Raw.
-/

noncomputable section

open scoped Classical BigOperators
open Set Topology

namespace Conjectures.Bsd

/-- A property of measurable sets that is stable under disjoint union, and
holds on all small enough sets, holds on any relatively compact measurable
set (source C12/Calibration/Local.lean:16, of_local_measurable). -/
theorem ClosureExportRadcomC10C13d {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K A : Set X}
    (hK : IsCompact K) (ha : MeasurableSet A) (hle : A ⊆ K)
    (P : Set X → Prop) (he : P ∅)
    (hu : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → Disjoint s t →
      P s → P t → P (s ∪ t))
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ U → P s) :
    P A := by
  let p : Set X → Prop := fun B =>
    ∃ C, MeasurableSet C ∧ B ⊆ C ∧ ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ C → P s
  have key : p K := by
    refine hK.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨∅, MeasurableSet.empty, Subset.rfl, fun s hs _ h => by
        rw [subset_empty_iff.mp h] at hs ⊢
        exact he⟩
    · rintro s t hst ⟨C, hc, htC, f⟩
      exact ⟨C, hc, hst.trans htC, f⟩
    · rintro s t ⟨B, hb, b, f⟩ ⟨C, hc, c, g⟩
      refine ⟨B ∪ C, hb.union hc, union_subset_union b c, ?_⟩
      intro u hsu ua h
      rw [← inter_union_sdiff u B]
      exact hu (hsu.inter hb) (hsu.diff hb) disjoint_inf_sdiff
        (f (hsu.inter hb) (inter_subset_left.trans ua) inter_subset_right)
        (g (hsu.diff hb) (sdiff_subset.trans ua)
          (fun _ hx => (h hx.1).resolve_left hx.2))
    · intro x hx
      obtain ⟨U, u, f⟩ := hl x hx
      obtain ⟨V, v, o, hxV⟩ := mem_nhds_iff.mp u
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (o.mem_nhds hxV), V, o.measurableSet,
        Subset.rfl, fun s hs sa h => f hs sa (h.trans v)⟩
  obtain ⟨B, hb, le, f⟩ := key
  exact f ha Subset.rfl (hle.trans le)

end Conjectures.Bsd

/-! ### CatLayer 1: bundled endomorphisms (Cat/Hom.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03

namespace Ob

variable {C : Sheet} {W X Y Z : C.Ob}

/-- Bundled arrow from X to Y with its typing proof. -/
structure Hom (X Y : C.Ob) where
  arr : C.Arr
  on : Arr.On arr X Y

/-- Endomorphism ring object. -/
abbrev End (X : C.Ob) := X.Hom X

namespace Hom

variable {f g : X.Hom Y}

theorem ext (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem arr_injective : Function.Injective (Hom.arr : X.Hom Y → C.Arr) :=
  fun _ _ => ext

@[simp] theorem src_arr (f : X.Hom Y) : f.arr.src = X := f.on.src
@[simp] theorem tgt_arr (f : X.Hom Y) : f.arr.tgt = Y := f.on.tgt

theorem par (f g : X.Hom Y) : f.arr.Par g.arr := f.on.par g.on

/-- Composition of bundled arrows. -/
def comp (g : Y.Hom Z) (f : X.Hom Y) : X.Hom Z :=
  ⟨g.arr.comp f.arr, g.on.comp f.on⟩

@[simp] theorem arr_comp (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).arr = g.arr.comp f.arr := rfl

theorem comp_assoc (h : Y.Hom Z) (g : X.Hom Y) (f : W.Hom X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (X.Hom Y) := ⟨⟨X.zero Y, ⟨rfl, rfl⟩⟩⟩
instance : Add (X.Hom Y) := ⟨fun f g => ⟨f.arr + g.arr, ⟨f.on.src, f.on.tgt⟩⟩⟩
instance : Neg (X.Hom Y) := ⟨fun f => ⟨-f.arr, f.on.neg⟩⟩
instance : One (X.Hom X) := ⟨⟨X.id, ⟨rfl, rfl⟩⟩⟩
instance : Mul (X.Hom X) := ⟨comp⟩

@[simp] theorem arr_zero : (0 : X.Hom Y).arr = X.zero Y := rfl
@[simp] theorem arr_add (f g : X.Hom Y) : (f + g).arr = f.arr + g.arr := rfl
@[simp] theorem arr_neg (f : X.Hom Y) : (-f).arr = -f.arr := rfl

@[simp] theorem arr_one : (1 : X.Hom X).arr = X.id := rfl
@[simp] theorem arr_mul (f g : X.Hom X) : (f * g).arr = f.arr.comp g.arr := rfl

instance : AddCommGroup (X.Hom Y) :=
  { nsmul := nsmulRec
    , zsmul := zsmulRec
    , add_assoc := fun f g h => ext (Arr.add_assoc_of (f.par g) (g.par h))
    , add_comm := fun f g => ext (Arr.add_comm_of (f.par g))
    , add_zero := fun f => ext (Arr.add_zero_arr f.arr X Y)
    , zero_add := fun f => ext ((Arr.add_comm_of (par (0 : X.Hom Y) f)).trans (Arr.add_zero_arr f.arr X Y))
    , neg_add_cancel := fun f => by
        apply ext
        rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr, f.on.src, f.on.tgt]
        rfl }

@[simp] theorem arr_sub (f g : X.Hom Y) : (f - g).arr = f.arr - g.arr := rfl

@[simp] theorem one_comp (f : X.Hom Y) : (1 : Y.End).comp f = f := by
  apply ext
  change (Y.id).comp f.arr = f.arr
  exact Arr.id_comp (f := f.arr) (X := Y) (by rw [f.on.tgt])

@[simp] theorem comp_one (f : X.Hom Y) : f.comp 1 = f := by
  apply ext
  change f.arr.comp (X.id) = f.arr
  exact Arr.comp_id (f := f.arr) (X := X) (by rw [f.on.src])

theorem zero_comp (f : X.Hom Y) : (0 : Y.Hom Z).comp f = 0 := by
  apply ext
  change (Y.zero Z).comp f.arr = X.zero Z
  rw [Arr.zero_comp, f.on.src]

theorem comp_zero (f : X.Hom Y) : f.comp (0 : Z.Hom X) = 0 := by
  apply ext
  change f.arr.comp (Z.zero X) = Z.zero Y
  rw [Arr.comp_zero, f.on.tgt]

theorem add_comp (g g' : Y.Hom Z) (f : X.Hom Y) :
    (g + g').comp f = g.comp f + g'.comp f :=
  ext (Arr.add_comp (g.par g') f.arr)

theorem comp_add (g : Y.Hom Z) (f f' : X.Hom Y) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext (Arr.comp_add g.arr (f.par f'))

instance : Ring (X.Hom X) where
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

end Hom

end Ob

/-! ### CatLayer 2: center, scalar action, Algebra on End (Cat/Linear/Basic.lean) -/

namespace Center

open Arr Ob

variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

theorem ext {z w : C.Center} (h : ∀ X, z.app X = w.app X) : z = w := by
  cases z; cases w; cases funext h; rfl

@[simp] theorem src_app (z : C.Center) (X) : (z.app X).src = X := (z.on X).src
@[simp] theorem tgt_app (z : C.Center) (X) : (z.app X).tgt = X := (z.on X).tgt

theorem natural_on (z : C.Center) (h : Arr.On f X Y) :
    f.comp (z.app X) = (z.app Y).comp f := h.src ▸ h.tgt ▸ z.natural f

theorem app_mem (z : C.Center) {U : C.Cut} (hu : U ≤ X.full) {x : C.El}
    (hx : x ∈ U) : z.app X x ∈ U :=
  (Arr.map_le_iff.mp (z.stable X U hu) x hx)

theorem app_par (z w : C.Center) (X : C.Ob) : (z.app X).Par (w.app X) :=
  ⟨(z.src_app X).trans (w.src_app X).symm, (z.tgt_app X).trans (w.tgt_app X).symm⟩

instance : Zero C.Center := ⟨{
  app X := X.zero X
  on X := ⟨rfl, rfl⟩
  natural f := by
    rw [Arr.comp_zero, Arr.zero_comp]
  stable X U _ := Arr.map_le_iff.mpr fun _ _ => U.zero_mem }⟩

instance : One C.Center := ⟨{
  app X := X.id
  on X := ⟨rfl, rfl⟩
  natural f := by
    have h1 : f.comp (f.src.id) = f := Arr.comp_id (f := f) (X := f.src) rfl
    have h2 : (f.tgt.id).comp f = f := Arr.id_comp (f := f) (X := f.tgt) rfl
    rw [h1, h2]
  stable X U _ := Arr.map_le_iff.mpr fun _ hx => X.id_mem_of_mem hx }⟩

instance : Add C.Center := ⟨fun z w => {
  app X := z.app X + w.app X
  on X := ⟨(Arr.src_add (z.app X) (w.app X)).trans (z.src_app X),
    (Arr.tgt_add (z.app X) (w.app X)).trans (z.tgt_app X)⟩
  natural f := by
    rw [Arr.comp_add f (app_par z w f.src), Arr.add_comp (app_par z w f.tgt) f,
      z.natural f, w.natural f]
  stable X U hu := Arr.map_le_iff.mpr fun x hx => by
    rw [Arr.add_apply (app_par z w X) x]
    exact U.add_mem (z.app_mem hu hx) (w.app_mem hu hx) }⟩

instance : Neg C.Center := ⟨fun z => {
  app X := - z.app X
  on X := ⟨(Arr.src_neg (z.app X)).trans (z.src_app X),
    (Arr.tgt_neg (z.app X)).trans (z.tgt_app X)⟩
  natural f := by
    rw [Arr.comp_neg, Arr.neg_comp, z.natural f]
  stable X U hu := Arr.map_le_iff.mpr fun x hx => by
    rw [Arr.neg_apply]
    exact U.neg_mem (z.app_mem hu hx) }⟩

instance : Mul C.Center := ⟨fun z w => {
  app X := (z.app X).comp (w.app X)
  on X := ⟨(Arr.src_comp (z.app X) (w.app X)).trans (w.src_app X),
    (Arr.tgt_comp (z.app X) (w.app X)).trans (z.tgt_app X)⟩
  natural f := by
    rw [← Arr.comp_assoc, z.natural f, Arr.comp_assoc, w.natural f, ← Arr.comp_assoc]
  stable X U hu := Arr.map_le_iff.mpr fun x hx => by
    rw [Arr.comp_apply]
    exact Arr.map_le_iff.mp (z.stable X U hu) _ (Arr.map_le_iff.mp (w.stable X U hu) x hx) }⟩

@[simp] theorem zero_app (X : C.Ob) : (0 : C.Center).app X = X.zero X := rfl
@[simp] theorem one_app (X : C.Ob) : (1 : C.Center).app X = X.id := rfl
@[simp] theorem add_app (z w : C.Center) (X) :
    (z + w).app X = z.app X + w.app X := rfl
@[simp] theorem neg_app (z : C.Center) (X) : (-z).app X = -z.app X := rfl
@[simp] theorem mul_app (z w : C.Center) (X) :
    (z * w).app X = (z.app X).comp (w.app X) := rfl

def atEnd (z : C.Center) (X : C.Ob) : Ob.End X := ⟨z.app X, z.on X⟩

theorem at_ext {z w : C.Center} (h : ∀ X, atEnd z X = atEnd w X) :
    z = w := ext fun X => congrArg Ob.Hom.arr (h X)

instance : CommRing C.Center :=
  { nsmul := nsmulRec
    , zsmul := zsmulRec
    , add_assoc := fun x y z => at_ext fun X => add_assoc (atEnd x X) (atEnd y X) (atEnd z X)
    , add_zero := fun x => at_ext fun X => add_zero (atEnd x X)
    , zero_add := fun x => at_ext fun X => zero_add (atEnd x X)
    , add_comm := fun x y => at_ext fun X => add_comm (atEnd x X) (atEnd y X)
    , neg_add_cancel := fun x => at_ext fun X => neg_add_cancel (atEnd x X)
    , mul_assoc := fun x y z => at_ext fun X => mul_assoc (atEnd x X) (atEnd y X) (atEnd z X)
    , mul_zero := fun x => at_ext fun X => mul_zero (atEnd x X)
    , zero_mul := fun x => at_ext fun X => zero_mul (atEnd x X)
    , mul_one := fun x => at_ext fun X => mul_one (atEnd x X)
    , one_mul := fun x => at_ext fun X => one_mul (atEnd x X)
    , left_distrib := fun x y z => at_ext fun X => mul_add (atEnd x X) (atEnd y X) (atEnd z X)
    , right_distrib := fun x y z => at_ext fun X => add_mul (atEnd x X) (atEnd y X) (atEnd z X)
    , mul_comm := fun x y => ext fun X => y.natural_on (x.on X) }

end Center

variable {C : Sheet}

/-- Evaluate the center on one object. -/
def Ob.center (X : C.Ob) : C.Center →+* Ob.End X where
  toFun z := ⟨z.app X, z.on X⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem Ob.arr_center (X : C.Ob) (z) : (Ob.center X z).arr = z.app X := rfl

universe u
variable {C : Sheet} {K : Type u} [Field K]

/-- Make the linear action from a ring map to the center. -/
def Linear.ofScalar (s : K →+* C.Center) : C.Linear K where
  scalar := s
  add X a b := by rw [map_add, Center.add_app]
  mul X a b := by rw [map_mul, Center.mul_app]
  one X := by rw [map_one, Center.one_app]

variable [C.Linear K]

/-- The scalar ring hom K → C.Center. -/
def scalar (C : Sheet) (K : Type u) [Field K] [C.Linear K] : K →+* C.Center where
  toFun := Linear.scalar
  map_one' := Center.ext fun X => Linear.one X
  map_add' a b := Center.ext fun X => Linear.add X a b
  map_mul' a b := Center.ext fun X => Linear.mul X a b
  map_zero' := by
    have h : Linear.scalar (0 + 0 : K) =
        Linear.scalar (0 : K) + Linear.scalar (C := C) (0 : K) :=
      Center.ext fun X => Linear.add X (0 : K) 0
    rwa [add_zero, eq_comm, add_eq_left] at h

@[simp] theorem scalar_app (X : C.Ob) (a : K) : (C.scalar K a).app X = X.sca a := rfl

namespace Ob

variable {X : C.Ob}

@[simp] theorem src_sca (X : C.Ob) (a : K) : (X.sca a).src = X :=
  (C.scalar K a).src_app X

@[simp] theorem tgt_sca (X : C.Ob) (a : K) : (X.sca a).tgt = X :=
  (C.scalar K a).tgt_app X

theorem sca_on (X : C.Ob) (a : K) : Arr.On (X.sca a) X X := (C.scalar K a).on X

@[simp] theorem sca_zero (X : C.Ob) : X.sca (0 : K) = X.zero X := by
  rw [← scalar_app, map_zero, Center.zero_app]

@[simp] theorem sca_one (X : C.Ob) : X.sca (1 : K) = X.id := Linear.one (K := K) X

theorem sca_add (X : C.Ob) (a b : K) : X.sca (a + b) = X.sca a + X.sca b :=
  Linear.add X a b

theorem sca_mul (X : C.Ob) (a b : K) : X.sca (a * b) = (X.sca a).comp (X.sca b) :=
  Linear.mul X a b

@[simp] theorem sca_neg (X : C.Ob) (a : K) : X.sca (-a) = -X.sca a := by
  rw [← scalar_app, map_neg, Center.neg_app, scalar_app]

theorem sca_sub (X : C.Ob) (a b : K) : X.sca (a - b) = X.sca a - X.sca b := by
  rw [sub_eq_add_neg, sca_add, sca_neg]
  rfl

theorem sca_mem {U : C.Cut} (hu : U ≤ X.full) (a : K) {x : C.El} (hx : x ∈ U) :
    X.sca a x ∈ U :=
  (C.scalar K a).app_mem hu hx

end Ob

namespace Arr

@[simp] theorem src_smul (a : K) (f : C.Arr) : (a • f).src = f.src := rfl

@[simp] theorem tgt_smul (a : K) (f : C.Arr) : (a • f).tgt = f.tgt :=
  Ob.tgt_sca f.tgt a

theorem On.smul {X Y : C.Ob} {f : C.Arr} (h : Arr.On f X Y) (a : K) :
    Arr.On (a • f) X Y :=
  ⟨h.src, (Ob.tgt_sca f.tgt a).trans h.tgt⟩

/-- Scalar multiples of f from the target side. -/
theorem sca_comp (a : K) {X : C.Ob} {f : C.Arr} (h : f.tgt = X) :
    (X.sca a).comp f = a • f := by
  subst h
  rfl

/-- Scalar multiples of f from the source side. -/
theorem comp_sca (a : K) {X : C.Ob} {f : C.Arr} (h : f.src = X) :
    f.comp (X.sca a) = a • f := by
  subst h
  exact (C.scalar K a).natural f

end Arr

instance (X Y : C.Ob) : SMul K (Ob.Hom X Y) :=
  ⟨fun a f => ⟨a • f.arr, f.on.smul a⟩⟩

@[simp] theorem Ob.Hom.arr_smul (X Y : C.Ob) (a : K) (f : Ob.Hom X Y) :
    (a • f).arr = a • f.arr := rfl

instance (X : C.Ob) : Algebra K (Ob.End X) where
  algebraMap := (Ob.center X).comp (C.scalar K)
  commutes' a f := Ob.Hom.ext ((C.scalar K a).natural_on f.on).symm
  smul_def' a f := Ob.Hom.ext (Arr.sca_comp a f.on.tgt).symm

@[simp] theorem Ob.Hom.arr_algebraMap (X : C.Ob) (a : K) :
    (algebraMap K (Ob.End X) a).arr = X.sca a := rfl

instance : Algebra K C.Center :=
  (C.scalar K).toAlgebra

@[simp] theorem Center.app_algebraMap (a : K) (X : C.Ob) :
    (algebraMap K C.Center a).app X = X.sca a := rfl

@[simp] theorem Center.smul_app (a : K) (z : C.Center) (X : C.Ob) :
    (a • z).app X = a • z.app X := by
  rw [Algebra.smul_def, Center.mul_app, Center.app_algebraMap, Arr.sca_comp a (z.tgt_app X)]

end Conjectures.Bsd.SeedC03.Sheet

/-! ### Grid over a generic torsion group (C11/Sec/Grid.lean) -/

namespace Conjectures.Bsd.SeedC10C13c

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC10C13b

section GridDefs

variable {C : Sheet} [C.Linear KB]

/-- Degree grid on V: joint lane / parameter algebra hom and a Gamma-action.
Generic in the torsion group Gamma (source fixes Gamma := C11EC.Gamma). -/
structure Grid (V : C.Ob) (I Λ Γ : Type) [AddCommGroup Γ] where
  B : (GridBase Γ I Λ → KB) →ₐ[KB] V.End
  σ : (I → Γ) → V.End
  σ_zero : σ 0 = 1
  σ_add (a b) : σ (a + b) = σ a * σ b
  σ_mul_B (a f) : σ a * B f = B (fun w => f (w.1, w.2 - a)) * σ a

namespace Grid

variable {V V₁ V₂ : C.Ob} {I Λ I₁ Λ₁ I₂ Λ₂ Γ : Type} [AddCommGroup Γ]

theorem ext {g h : Grid V I Λ Γ}
    (hB : ∀ f, g.B f = h.B f) (hσ : ∀ a, g.σ a = h.σ a) : g = h := by
  have e : g.B = h.B := AlgHom.ext hB
  have d : g.σ = h.σ := funext hσ
  cases g; cases h; cases e; cases d; rfl

/-- Lane-only functions. -/
def color (g : Grid V I Λ Γ) : (Λ → KB) →ₐ[KB] V.End :=
  g.B.comp (AlgHom.pi fun w : GridBase Γ I Λ =>
    Pi.evalAlgHom KB (fun _ : Λ => KB) w.1)

/-- Parameter-only functions. -/
def zone (g : Grid V I Λ Γ) : ((I → Γ) → KB) →ₐ[KB] V.End :=
  g.B.comp (AlgHom.pi fun w : GridBase Γ I Λ =>
    Pi.evalAlgHom KB (fun _ : I → Γ => KB) w.2)

theorem color_apply (g : Grid V I Λ Γ) (f) :
    g.color f = g.B (fun w => f w.1) := rfl

theorem zone_apply (g : Grid V I Λ Γ) (f) :
    g.zone f = g.B (fun w => f w.2) := rfl

/-- Commutes with grid action. -/
structure Commutes (g : Grid V I Λ Γ) (x : V.End) : Prop where
  B (f) : Commute x (g.B f)
  σ (a) : Commute x (g.σ a)

theorem σ_mul_neg (g : Grid V I Λ Γ) (a) : g.σ a * g.σ (-a) = 1 := by
  rw [← g.σ_add, add_neg_cancel, g.σ_zero]

theorem σ_neg_mul (g : Grid V I Λ Γ) (a) : g.σ (-a) * g.σ a = 1 := by
  rw [← g.σ_add, neg_add_cancel, g.σ_zero]

theorem σ_unit (g : Grid V I Λ Γ) (a) : IsUnit (g.σ a) :=
  ⟨⟨g.σ a, g.σ (-a), g.σ_mul_neg a, g.σ_neg_mul a⟩, rfl⟩

theorem commute_σ (g : Grid V I Λ Γ) (a b) : Commute (g.σ a) (g.σ b) := by
  show _ * _ = _ * _
  rw [← g.σ_add, ← g.σ_add, add_comm]

theorem commute_B (g : Grid V I Λ Γ) (f f') : Commute (g.B f) (g.B f') := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]

theorem B_mul_σ (g : Grid V I Λ Γ) (f a) :
    g.B f * g.σ a = g.σ a * g.B (fun w => f (w.1, w.2 + a)) := by
  rw [g.σ_mul_B]
  simp only [sub_add_cancel, Prod.mk.eta]

theorem commutes_color (g : Grid V I Λ Γ) (f) : g.Commutes (g.color f) where
  B _ := g.commute_B _ _
  σ a := g.B_mul_σ _ a

/-- Relabeling. Index map points out (from factor indices), so tuple restriction
points in (to factor tuples), as does the lane map. -/
structure Reindex (g : Grid V I Λ Γ) (g₁ : Grid V₁ I₁ Λ₁ Γ)
    (e : I₁ ≃ I) (l : Λ ≃ Λ₁) (f : C.Arr) : Prop where
  on : Arr.On f V₁ V
  iso : f.Iso
  σ (a) : (g.σ a).arr.comp f = f.comp (g₁.σ (fun i => a (e i))).arr
  B (u : GridBase Γ I₁ Λ₁ → KB) :
    (g.B (fun w => u (l w.1, fun i => w.2 (e i)))).arr.comp f = f.comp (g₁.B u).arr

/-- Product of two grids. -/
structure IsProd [C.Tensor] (g : Grid V I Λ Γ) (g₁ : Grid V₁ I₁ Λ₁ Γ) (g₂ : Grid V₂ I₂ Λ₂ Γ)
    (e : I₁ ⊕ I₂ ≃ I) (l : Λ ≃ Λ₁ × Λ₂) (f : C.Arr) : Prop where
  on : Arr.On f (V₁ * V₂) V
  iso : f.Iso
  σ (a) : (g.σ a).arr.comp f =
    f.comp ((g₁.σ (fun i => a (e (.inl i)))).arr * (g₂.σ (fun i => a (e (.inr i)))).arr)
  B (u : GridBase Γ I₁ Λ₁ → KB) (v : GridBase Γ I₂ Λ₂ → KB) :
    (g.B (fun w => u ((l w.1).1, fun i => w.2 (e (.inl i))) *
        v ((l w.1).2, fun i => w.2 (e (.inr i))))).arr.comp f =
      f.comp ((g₁.B u).arr * (g₂.B v).arr)

end Grid

end GridDefs

/-! ### WordGrid data interface (C11/WordGrid/Defs.lean) -/

section WordGridData

variable {C : Sheet} [C.Linear KB] [C.Tensor]

/-- Letter grid and all word grids on a letter W. -/
structure WordGrid (W : C.Ob) (α Λ Γ : Type) [AddCommGroup Γ] where
  letter : Grid W α Λ Γ
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Grid (W.word I) (I × α) (I → Λ) Γ

end WordGridData

end Conjectures.Bsd.SeedC10C13c
