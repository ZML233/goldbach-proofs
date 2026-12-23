import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact2
import Conjectures.Bsd.ClosureExportRadcomC04Exact
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC04Full2b
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC10C13f
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-!
BSD desk C04Exact3: rfTransport-readiness slice over C04Exact2/C04Exact/C04Full3.

Carrier: Band.exp_lt_two (C04/Slot/DepthBasic.lean) inlined as a Mathlib-only
exponential inequality.

Exports (all provable from the carrier's C03V2 Map fields and C04Full3 RF design):
* Sheet.Table table lemmas (Cat/Diagram... C04/Slot/LawMap.lean rfl block):
  rad_table, tape_table, slot_table, eval_table, res_table, S_table, T_table;
* Sheet.Map transport helpers: arr_comp, arr_id, arr_add (with Dom) and the
  total versions arr_compT, arr_idT, arr_addT;
* Coh.Strong.r, mult_table, rho_table;
* Sheet.Table.Bound.map / Bound.of_map / bound_table_iff;
* Coh.PreservesRF structure (C04/Slot/Ops/Map.lean) + provable methods
  mult, rho, bound, defect.

Not exported (see REPORT): rfTransport, IsRF.map/of_map, PreservesRF.{localIso,
isTape, baseRF, periodRF, sharpRF, isCross, weakRF, cross, isRF}; they need
Coh.Map transport (ob_mulT/arr_mulT/cut_*T), Place transport (Places.lean),
Coh.Strong.Neutral (Clear/Pressure/Slope), Cat.Maps.TotalTensor, Cat.Stack.Map
(MapTotal), Cat.Conjugate, and the [wt]/rwₒ tactic layer (guard-forbidden).
-/

noncomputable section

open scoped BigOperators Classical

open Filter
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV RadialE SlotE rfNet Band)
open Conjectures.Bsd.SeedC07 (logPrime)

namespace Conjectures.Bsd

/-- Carrier: a band of width at most 0.54 has exponential below 2. -/
theorem ClosureExportRadcomC04Exact3 {e : ℝ} (he : e ≤ 0.54) : Real.exp e < 2 :=
  (Real.exp_le_exp.mpr he).trans_lt <|
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

namespace Table

variable {C D : Sheet} (φ : C.Map D) (X : C.Radial) (F : C.RF)

theorem rad_table (p u v) : (φ.table X).rad p u v = φ.arr (X.rad p u v) := rfl

theorem tape_table : (φ.table F).tape = φ.table F.tape := rfl

theorem slot_table (B) : (φ.table F).slot B = φ.table (F.slot B) := rfl

theorem eval_table (B w) : (φ.table F).eval B w = φ.arr (F.eval B w) := rfl

theorem res_table (B A w) : (φ.table F).res B A w = φ.arr (F.res B A w) := rfl

theorem S_table (B w) : (φ.table F).S B w = φ.ob (F.S B w) := rfl

theorem T_table (w) : (φ.table F).T w = φ.ob (F.T w) := rfl

end Table

namespace Map
variable {C D : Sheet} (F : C.Map D)

/-- Functors preserve composition on their domain. -/
theorem arr_comp (g f : C.Arr) (h : f.tgt = g.src)
    (hs : F.Dom f.src) (ht : F.Dom f.tgt) (hg : F.Dom g.tgt) :
    F.arr (Arr.comp g f) = Arr.comp (F.arr g) (F.arr f) :=
  F.arr_comp' g f h hs ht hg

/-- Functors preserve identities on their domain. -/
theorem arr_id (X : C.Ob) (h : F.Dom X) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X h

/-- Functors preserve addition on parallel arrows in their domain. -/
theorem arr_add (f g : C.Arr) (hp : f.Par g) (hs : F.Dom f.src) (ht : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add' f g hp hs ht

theorem arr_compT [F.Total] (g f : C.Arr) (h : f.tgt = g.src) :
    F.arr (Arr.comp g f) = Arr.comp (F.arr g) (F.arr f) :=
  F.arr_comp' g f h (Map.Total.all (F := F) _) (Map.Total.all (F := F) _) (Map.Total.all (F := F) _)

theorem arr_idT [F.Total] (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X (Map.Total.all (F := F) X)

theorem arr_addT [F.Total] (f g : C.Arr) (hp : f.Par g) :
    F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add' f g hp (Map.Total.all (F := F) _) (Map.Total.all (F := F) _)

end Map

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Coh

open Conjectures.Bsd.SeedC03.Sheet

namespace Strong
variable {W V : Coh} [W.Here] [V.Here]

/-- Strong morphisms preserve the multiplier (rank factor). -/
theorem r (F : W.Strong V) (A : W.C.Ob) : V.r (F.c.ob A) = W.r A := by
  change (V.η.ob (F.c.ob A)).rk = (W.η.ob A).rk
  rw [F.toMap.eta_ob A, F.toMap.rk (W.η.ob A)]

/-- Multiplier of a transported radial diagram. -/
theorem mult_table (F : W.Strong V) (X : W.C.Radial) :
    (F.c.table X).mult = X.mult := r F (X.obj 1)

/-- Multiplier of a transported restriction family. -/
theorem rho_table (F : W.Strong V) (Y : W.C.RF) :
    (F.c.table Y).ρ = Y.ρ := r F (Y.obj (.tape 1))

end Strong

variable {W V : Coh} [W.Here] [V.Here]

/-- Pointwise transport data for a restriction family along a sheet map
(C04/Slot/Ops/Map.lean). -/
structure PreservesRF (F : W.C.Map V.C) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  bundle {A} : W.Bundle A → V.Bundle (F.ob A)
  neutral {A} : W.Neutral A → V.Neutral (F.ob A)
  r (A) : V.r (F.ob A) = W.r A * z
  d (A) : V.d (F.ob A) = W.d A * z
  degKer {A} (f : W.C.Arr) (s : f.src = A) (a : W.Bundle A) :
    V.deg (F.ob A) (V.η.arr (F.arr f)).ker = W.deg A (W.η.arr f).ker * z
  red (p : Nat.Primes) (d : ℝ) (A : W.C.Ob) :
    F.ob ((W.place p).red d A) = (V.place p).red d (F.ob A)
  redArr (p : Nat.Primes) (d : ℝ) (f : W.C.Arr) :
    F.arr ((W.place p).redArr d f) = (V.place p).redArr d (F.arr f)
  sharp {p : Nat.Primes} {A B : W.C.Ob} {f : W.C.Arr} {lo hi : ℝ} :
    (W.place p).Sharp A B f lo hi →
      (V.place p).Sharp (F.ob A) (F.ob B) (F.arr f) lo hi

namespace PreservesRF

variable {W V : Coh} [W.Here] [V.Here]
  {F : W.C.Map V.C} {z : ℝ} (H : PreservesRF F z)
  {P : GoodSet} {X : W.C.Radial} {Y : W.C.RF} {K : ℝ}

include H

/-- Multiplier of a transported radial diagram. -/
theorem mult (X : W.C.Radial) : (F.table X).mult = X.mult * z :=
  H.r (X.obj 1)

/-- Multiplier of a transported restriction family. -/
theorem rho (Y : W.C.RF) : (F.table Y).ρ = Y.ρ * z := by
  change V.r (F.ob (Y.obj (.tape 1))) = W.r (Y.obj (.tape 1)) * z
  exact H.r _

/-- Transport of the uniform bound. -/
theorem bound (h : Y.Bound K) : (F.table Y).Bound K := by
  intro B w
  change V.d (F.ob (Y.S B w)) ≤ (F.table Y).ρ * B.vol * (w + K * B.allowance)
  rw [H.d (Y.S B w), H.rho Y]
  have hle := mul_le_mul_of_nonneg_right (h B w) H.nonneg
  have e : Y.ρ * z * B.vol * (w + K * B.allowance) =
      Y.ρ * B.vol * (w + K * B.allowance) * z := by ring
  rw [e]
  exact hle

/-- Transport of the evaluation defect along a map that preserves degrees of
kernels and the multiplier. -/
theorem defect (h : Y.BaseRF P) (B : Box) (w : ℝ) :
    (F.table Y).defect B w = Y.defect B w * z := by
  have hsrc : (Y.eval B w).src = Y.T w := (h.valid.eval B w).src
  have hb : W.Bundle (Y.T w) := h.bundle_T w
  change V.d (F.ob (Y.S B w)) + V.deg (F.ob (Y.T w)) ((V.η.arr (F.arr (Y.eval B w))).ker) =
    (W.d (Y.S B w) + W.deg (Y.T w) ((W.η.arr (Y.eval B w)).ker)) * z
  rw [H.d (Y.S B w), H.degKer (Y.eval B w) hsrc hb]
  ring

end PreservesRF

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Sheet.Table

open Conjectures.Bsd.SeedC03.Coh (PreservesRF)

/-- Strong morphisms transport uniform bounds. -/
theorem Bound.map {W V : Coh} [W.Here] [V.Here] (F : W.Strong V)
    {Y : W.C.RF} {K : ℝ} (h : Y.Bound K) : (F.c.table Y).Bound K := by
  intro B w
  change V.d (F.c.ob (Y.S B w)) ≤ (F.c.table Y).ρ * B.vol * (w + K * B.allowance)
  rw [F.toMap.d (Y.S B w), Coh.Strong.rho_table F Y]
  exact h B w

theorem Bound.of_map {W V : Coh} [W.Here] [V.Here] (F : W.Strong V)
    {Y : W.C.RF} {K : ℝ} (h : (F.c.table Y).Bound K) : Y.Bound K := by
  intro B w
  have hw : V.d (F.c.ob (Y.S B w)) ≤
      (F.c.table Y).ρ * B.vol * (w + K * B.allowance) := h B w
  rw [Coh.Strong.rho_table F Y] at hw
  rwa [← F.toMap.d (Y.S B w)]

theorem bound_table_iff {W V : Coh} [W.Here] [V.Here] (F : W.Strong V)
    {Y : W.C.RF} {K : ℝ} : (F.c.table Y).Bound K ↔ Y.Bound K :=
  ⟨Bound.of_map F, Bound.map F⟩

end Conjectures.Bsd.SeedC03.Sheet.Table
