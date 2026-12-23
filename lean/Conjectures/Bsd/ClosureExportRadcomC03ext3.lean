import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-
BSD desk C03 extension 3 export: local lengths on a sheet (Cat/LocLen
definitions) and evaluations over places (C04/Eval definitions: Crosses,
EvalPack, Match, EvalTheory class, evaluation spaces and lengths,
restriction of evaluations along place maps).
Built over the verified C03ext2, C03ext, C03V2, C02 and C07C08 modules.
Carrier: source lemma le_of_mul_le_add from C04/First/Reduction.lean.
Blocked pieces are listed honestly in REPORT.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext3 {a b c : ℝ} (h : ∀ t : ℝ, 0 < t → t * a ≤ t * b + c) :
    a ≤ b := by
  by_contra! hn
  obtain ⟨t,ht⟩ := exists_gt (max 0 (c/(a-b)))
  have := (div_lt_iff₀ (sub_pos.mpr hn)).mp ((max_lt_iff.mp ht).2)
  linarith [h t ((max_lt_iff.mp ht).1)]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

/-- Additive positive charge on a part (`Local`) of a sheet. -/
structure LocLen (C : Sheet) where
  eval : C.Cut → ℝ
  Local : C.Cut → Prop
  local_bot : Local ⊥
  local_mono {U V} : Local V → U ≤ V → Local U
  local_sup {U V} : Local U → Local V → Local (U ⊔ V)
  local_map (f : C.Arr) {U} : Local U → Local (f.map U)
  local_comap (f : C.Arr) {U} : f.Mono → Local U → Local (f.comap U)
  zero : eval ⊥ = 0
  mono {U V} : Local V → U ≤ V → eval U ≤ eval V
  val {U V} : Local U → Local V →
    eval (U ⊓ V) + eval (U ⊔ V) = eval U + eval V
  map (f : C.Arr) {U} : Local U → U ≤ f.src.full →
    eval (f.map U) + eval (U ⊓ f.ker) = eval U

namespace LocLen

variable {C : Sheet} (ℓ : C.LocLen) {U V : C.Cut}

instance : CoeFun C.LocLen (fun _ => C.Cut → ℝ) := ⟨eval⟩

def obj (X : C.Ob) : ℝ := ℓ X.full
def arr (f : C.Arr) : ℝ := ℓ f.im
def gap (U V : C.Cut) : ℝ := ℓ U - ℓ (U ⊓ V)
def d1 (U V : C.Cut) : ℝ := ℓ.gap U V + ℓ.gap V U

/-- Length detects proper subcuts. -/
class Strict : Prop where
  strict {U V : C.Cut} : ℓ.Local V → U < V → ℓ U < ℓ V

@[simp] lemma local_bot_mem (ℓ : C.LocLen) : ℓ.Local ⊥ := ℓ.local_bot

@[simp] lemma eval_bot (ℓ : C.LocLen) : ℓ ⊥ = 0 := ℓ.zero

theorem nonneg (h : ℓ.Local U) : 0 ≤ ℓ U :=
  ℓ.zero ▸ ℓ.mono h bot_le

namespace Local
variable {ℓ}
theorem of_le (h : ℓ.Local V) (le : U ≤ V) : ℓ.Local U := ℓ.local_mono h le
theorem inf_left (h : ℓ.Local U) : ℓ.Local (U ⊓ V) := h.of_le inf_le_left
theorem inf_right (h : ℓ.Local V) : ℓ.Local (U ⊓ V) := h.of_le inf_le_right
theorem sup (h : ℓ.Local U) (h' : ℓ.Local V) : ℓ.Local (U ⊔ V) := ℓ.local_sup h h'
theorem map (h : ℓ.Local U) (f : C.Arr) : ℓ.Local (f.map U) := ℓ.local_map _ h
theorem comap (h : ℓ.Local U) {f : C.Arr} (hf : f.Mono) : ℓ.Local (f.comap U) := ℓ.local_comap _ hf h
end Local

@[simp] theorem local_sup_iff : ℓ.Local (U ⊔ V) ↔ ℓ.Local U ∧ ℓ.Local V :=
  ⟨fun h => ⟨h.of_le le_sup_left, h.of_le le_sup_right⟩, fun h => h.1.sup h.2⟩

/-- Lattice of local cuts. -/
structure Dom where
  val : C.Cut
  isLocal : ℓ.Local val

theorem Dom.ext {ℓ' : C.LocLen} {x y : ℓ'.Dom} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable {ℓ}
namespace Dom

instance : CoeOut ℓ.Dom C.Cut := ⟨val⟩

instance : Lattice ℓ.Dom where
  __ := PartialOrder.lift val (fun _ _ => Dom.ext)
  inf x y := ⟨x.val ⊓ y.val, x.isLocal.inf_left⟩
  sup x y := ⟨x.val ⊔ y.val, x.isLocal.sup y.isLocal⟩
  inf_le_left x y := @inf_le_left _ _ x.val y.val
  inf_le_right x y := @inf_le_right _ _ x.val y.val
  le_sup_left x y := @le_sup_left _ _ x.val y.val
  le_sup_right x y := @le_sup_right _ _ x.val y.val
  le_inf x y z := @le_inf _ _ x.val y.val z.val
  sup_le x y z := @sup_le _ _ x.val y.val z.val

instance : OrderBot ℓ.Dom where
  bot := ⟨⊥, ℓ.local_bot⟩
  bot_le x := bot_le (a := x.val)

@[simp] theorem val_bot : (⊥ : ℓ.Dom).val = ⊥ := rfl
@[simp] theorem val_inf (x y : ℓ.Dom) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_sup (x y : ℓ.Dom) : (x ⊔ y).val = x.val ⊔ y.val := rfl

instance : ValLat ℓ.Dom where
  len x := ℓ x.val
  len_mono x y := ℓ.mono (U := x.val) y.isLocal
  len_val x y := ℓ.val x.isLocal y.isLocal

instance [ℓ.Strict] : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict ℓ.Dom :=
  ⟨fun {x y} => Strict.strict (U := x.val) y.isLocal⟩

instance : PseudoMetricSpace ℓ.Dom where
  dist := Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle

instance [ℓ.Strict] : MetricSpace ℓ.Dom where
  eq_of_dist_eq_zero := d1_eq_zero.mp

instance [ℓ.Strict] : SortMetric ℓ.Dom := rankSortMetric _ (fun _ _ => rfl)
instance [ℓ.Strict] : OrderClosedTopology ℓ.Dom := SortMetric.closed

theorem len_eq (x : ℓ.Dom) : len x = ℓ x.val := rfl
theorem gap_eq (x y : ℓ.Dom) : Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap x y = ℓ.gap x.val y.val := rfl
theorem dist_eq (x y : ℓ.Dom) : dist x y = ℓ.d1 x.val y.val := rfl
@[simp] theorem len_bot : len (⊥ : ℓ.Dom) = 0 := ℓ.zero

instance (x : ℓ.Dom) : ValLat (Iic x) where
  len y := len (y : ℓ.Dom)
  len_mono _ _ h := len_mono h
  len_val y z := len_val (y : ℓ.Dom) z

end Dom

variable (ℓ)

/-- Complete interval in the lattice of local cuts. -/
structure CompleteOn (U : C.Cut) : Prop where
  isLocal : ℓ.Local U
  complete : IsComplete (Iic (⟨U,isLocal⟩ : ℓ.Dom))

variable {ℓ}

instance [ℓ.Strict] (x : ℓ.Dom) [Fact (ℓ.CompleteOn x.val)] : RankLat (Iic x) :=
  have : CompleteSpace (Iic x) :=
    (Fact.out (p := ℓ.CompleteOn x.val)).complete.completeSpace_coe
  RankLat.of _ Dom.len_bot (fun _ _ => rfl)

theorem CompleteOn.of_le [ℓ.Strict] (h : ℓ.CompleteOn V) (hUV : U ≤ V) : ℓ.CompleteOn U where
  isLocal := h.isLocal.of_le hUV
  complete := by
    intro f hf hf'
    obtain ⟨x,-,hx⟩ := h.complete f hf
      (hf'.trans (Filter.principal_mono.mpr (Iic_subset_Iic.mpr hUV)))
    have := hf.1
    exact ⟨x, isClosed_Iic.mem_of_tendsto (Filter.tendsto_id'.mpr hx)
      (Filter.le_principal_iff.mp hf'), hx⟩

end LocLen

namespace Length
variable {C : Sheet} [C.Length]

/-- Global length as local length, with every cut local. -/
def loc (C : Sheet) [C.Length] : C.LocLen where
  eval := len
  Local _ := True
  local_bot := trivial
  local_mono _ _ := trivial
  local_sup _ _ := trivial
  local_map _ _ _ := trivial
  local_comap _ _ _ _ := trivial
  zero := Cut.len_bot
  mono _ h := len_mono h
  val _ _ := len_val _ _
  map f _ _ h := f.len_map_add h

instance [C.Ranked] : (loc C).Strict := ⟨fun _ h => strictMono_len h⟩

@[simp] theorem loc_local (U : C.Cut) : (loc C).Local U := trivial
@[simp] theorem loc_apply (U : C.Cut) : loc C U = len U := rfl
@[simp] theorem loc_obj (X : C.Ob) : (loc C).obj X = X.rk := rfl
@[simp] theorem loc_arr (f : C.Arr) : (loc C).arr f = len f := rfl
@[simp] theorem loc_gap (U V : C.Cut) : (loc C).gap U V = gap U V := rfl
@[simp] theorem loc_d1 (U V : C.Cut) : (loc C).d1 U V = dist U V := rfl

end Length
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Coh.Place

/-- The two cross inequalities. -/
def Crosses {W : Coh} (v : W.Place) (L : W.C.Ob → ℝ) : Prop :=
  ∀ ⦃s X Y⦄, 0 < s → v.Killed s X → v.Local Y →
    let Y' := Y.sub (v.power s Y)
    s * L (X * Y') ≤ L X * L (v.red s Y) ∧
    L X * L (v.red s Y') ≤ s * L (X * Y)

/-- Package of evaluations for one place. -/
structure EvalPack {W : Coh} (v : W.Place) where
  Ω : Type 1
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [haus : T2Space Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  L : Ω → W.C.LocLen
  local_full (ω) (X : W.C.Ob) : (L ω).Local X.full ↔ v.Local X
  cont (U) : Continuous fun ω => L ω U
  sep {ω₁ ω₂} :
    (∀ X, v.Local X → (L ω₁).obj X = (L ω₂).obj X) → ω₁ = ω₂
  average {X : W.C.Ob} {U} :
    v.Local X → U ≤ X.full → (∫ ω, L ω U ∂law) = W.charge U / v.weight
  tape (ω) {h} : 0 ≤ h → (L ω).obj (v.tape h) = h
  bundle_mul (ω) {A X} :
    W.Bundle A → v.Local X → (L ω).obj (A * X) = W.r A * (L ω).obj X
  mul_pos (ω) {X Y} :
    v.Local X → v.Local Y →
    0 < (L ω).obj X → 0 < (L ω).obj Y → 0 < (L ω).obj (X * Y)
  crosses (ω) : v.Crosses (L ω).obj
  spec (ω) {h A X} :
    0 ≤ h → v.Dom A X → L ω (v.spec h A X) = h * len X
  spec_mul (ω) {h A X B U} :
    0 ≤ h → v.Dom A X → W.Bundle B → U ≤ (v.red h B).full →
    L ω (v.spec h A X * U) = len X * L ω U

namespace EvalPack
instance evalPackTop {W : Coh} {v : W.Place} (p : EvalPack v) : TopologicalSpace p.Ω := p.top
instance evalPackCompact {W : Coh} {v : W.Place} (p : EvalPack v) : CompactSpace p.Ω := p.compact
instance evalPackT2 {W : Coh} {v : W.Place} (p : EvalPack v) : T2Space p.Ω := p.haus
instance evalPackMeas {W : Coh} {v : W.Place} (p : EvalPack v) : MeasurableSpace p.Ω := p.meas
instance evalPackBorel {W : Coh} {v : W.Place} (p : EvalPack v) : BorelSpace p.Ω := p.borel
instance evalPackProb {W : Coh} {v : W.Place} (p : EvalPack v) : IsProbabilityMeasure p.law := p.prob
instance evalPackRegular {W : Coh} {v : W.Place} (p : EvalPack v) : p.law.Regular := p.regular
instance evalPackOpenPos {W : Coh} {v : W.Place} (p : EvalPack v) : p.law.IsOpenPosMeasure := p.pos

/-- Compatibility along a place-preserving map. -/
def Match {W V : Coh} [W.Strict] [V.Strict] {v : W.Place} {w : V.Place}
    (p : EvalPack v) (q : EvalPack w) (F : W.Map V) : Prop :=
  ∃ f : q.Ω → p.Ω, Continuous f ∧ q.law.map f = p.law ∧ Function.Surjective f ∧
    ∀ (ω : q.Ω) ⦃X U⦄, v.Local X → U ≤ X.full → p.L (f ω) U = q.L ω (F.c.cut U)

end EvalPack
end Conjectures.Bsd.SeedC03.Coh.Place

namespace Conjectures.Bsd.SeedC04

class EvalTheory : Prop where
  exists_pack : ∃ p : ∀ {W : Coh} [W.Strict] (v : W.Place), v.EvalPack,
    ∀ {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) (v : W.Place) (w : V.Place),
      F.Places v w → (p v).Match (p w) F

end Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC03.Coh.Place

variable [EvalTheory] {W : Coh} [W.Strict] (v : W.Place)

def evalPack : EvalPack v := EvalTheory.exists_pack.choose v

/-- The compact space of evaluations. -/
def Ev : Type 1 := v.evalPack.Ω

instance : TopologicalSpace v.Ev := v.evalPack.top
instance : CompactSpace v.Ev := v.evalPack.compact
instance : T2Space v.Ev := v.evalPack.haus
instance : MeasurableSpace v.Ev := v.evalPack.meas
instance : BorelSpace v.Ev := v.evalPack.borel

/-- The law on evaluations. -/
def law : Measure v.Ev := v.evalPack.law

instance : IsProbabilityMeasure v.law := v.evalPack.prob
instance : v.law.Regular := v.evalPack.regular
instance : v.law.IsOpenPosMeasure := v.evalPack.pos
instance : Nonempty v.Ev := nonempty_of_isProbabilityMeasure v.law

/-- Evaluated length of local cuts and objects. -/
def Ev.len {v : W.Place} (ω : v.Ev) : W.C.LocLen := v.evalPack.L ω

theorem continuous_len (U) : Continuous fun ω : v.Ev => ω.len U :=
  v.evalPack.cont U

theorem continuous_len_obj (X : W.C.Ob) : Continuous fun ω : v.Ev => ω.len.obj X :=
  v.continuous_len _

theorem integral_len {X U} (hx : v.Local X) (hu : U ≤ X.full) :
    (∫ ω, ω.len U ∂v.law) = W.charge U / v.weight :=
  v.evalPack.average hx hu

theorem integral_len_obj {X} (hx : v.Local X) :
    (∫ ω, ω.len.obj X ∂v.law) = W.d X / v.weight :=
  v.integral_len hx le_rfl

namespace Ev
variable {v} (ω : v.Ev)

theorem ext_obj {ω₁ ω₂ : v.Ev}
    (h : ∀ X, v.Local X → ω₁.len.obj X = ω₂.len.obj X) : ω₁ = ω₂ :=
  v.evalPack.sep h

@[simp] theorem local_full_iff {X : W.C.Ob} : ω.len.Local X.full ↔ v.Local X :=
  v.evalPack.local_full ω X

theorem local_full {X} (h : v.Local X) : ω.len.Local X.full :=
  ω.local_full_iff.mpr h

theorem len_tape {h} (hh : 0 ≤ h) : ω.len.obj (v.tape h) = h :=
  v.evalPack.tape ω hh

theorem len_bundle_mul {A X} (ha : W.Bundle A) (hx : v.Local X) :
    ω.len.obj (A * X) = W.r A * ω.len.obj X :=
  v.evalPack.bundle_mul ω ha hx

theorem len_mul_pos {X Y} (hx : v.Local X) (hy : v.Local Y)
    (px : 0 < ω.len.obj X) (py : 0 < ω.len.obj Y) : 0 < ω.len.obj (X * Y) :=
  v.evalPack.mul_pos ω hx hy px py

theorem crosses : v.Crosses ω.len.obj := v.evalPack.crosses ω

theorem len_spec {h A X} (hh : 0 ≤ h) (hx : v.Dom A X) :
    ω.len (v.spec h A X) = h * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X :=
  v.evalPack.spec ω hh hx

theorem len_spec_mul {h A X B U} (hh : 0 ≤ h) (hx : v.Dom A X)
    (hb : W.Bundle B) (hu : U ≤ (v.red h B).full) :
    ω.len (v.spec h A X * U) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X * ω.len U :=
  v.evalPack.spec_mul ω hh hx hb hu

end Ev
end Conjectures.Bsd.SeedC03.Coh.Place

namespace Conjectures.Bsd.SeedC03.Coh.Map.Places

variable [EvalTheory] {W V : Coh} [W.Strict] [V.Strict]
    {F : W.Map V} {v : W.Place} {w : V.Place} (h : F.Places v w)
include h

theorem exists_eval : ∃ f : w.Ev → v.Ev, Continuous f ∧ w.law.map f = v.law ∧
    Function.Surjective f ∧ ∀ ω ⦃X U⦄,
      v.Local X → U ≤ X.full → (f ω).len U = ω.len (F.c.cut U) :=
  EvalTheory.exists_pack.choose_spec F v w h

/-- Restriction of evaluations. -/
def eval : w.Ev → v.Ev := h.exists_eval.choose

theorem continuous_eval : Continuous h.eval := h.exists_eval.choose_spec.1
theorem measurable_eval : Measurable h.eval := h.continuous_eval.measurable
theorem map_eval : w.law.map h.eval = v.law := h.exists_eval.choose_spec.2.1
theorem eval_surjective : Function.Surjective h.eval := h.exists_eval.choose_spec.2.2.1

theorem len_eval (ω : w.Ev) {X U} (hx : v.Local X) (hu : U ≤ X.full) :
    (h.eval ω).len U = ω.len (F.c.cut U) :=
  h.exists_eval.choose_spec.2.2.2 ω hx hu

theorem len_eval_obj (ω : w.Ev) {X} (hx : v.Local X) :
    (h.eval ω).len.obj X = ω.len.obj (F.c.ob X) := by
  have hf : F.c.cut X.full = (F.c.ob X).full := Sheet.Map.PP.full X (Sheet.Map.Total.all X)
  rw [LocLen.obj, h.len_eval ω hx le_rfl, hf, LocLen.obj]

end Conjectures.Bsd.SeedC03.Coh.Map.Places
