import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

/-!
BSD desk C04Full complement: wall-domain API, WallRep.Typed/MarkTyped and the Basic wall
API, built on the accepted C06Ext3 (Laws/Cover/Hom/Iso, Mark stack, MarkMap, Padded) and
C06Ext4 (det/detP, IsStd/IsRat/IsReal, Marked, Chart.dom, Stages) modules.

Carrier: Band.dNu_lt_nuHi_mul_ell from C04/Slot/BoxBasic.lean, inlined as a Mathlib-only
exponential inequality.

This module declares only names that are NOT already provided by C06Ext3/C06Ext4:
* carrier ClosureExportRadcomC04Full;
* Wall field lemmas and Wall.retag;
* WallDom.Step.retag/setT and WallDom.Closed.*;
* WallRep.Typed with Typed.into/im_le, and the new Basic lemmas Laws.typed/into/im_le/
  into_zero/im_zero/into_add/into_comm on the accepted WallRep.Laws;
* WallRep.MarkTyped with MarkLaws.typed on the accepted MarkLaws and SeedC06.MarkMap;
* PacketRow from C04/Packet/Defs.lean, and arr_im_le_full/arr_id_im.

WallRep.Laws/Cover/Hom/Iso, WallDom.MarkClosed/MarkSteps, WallRep.MarkLaws/MarkLinear/
MarkCover, MarkMap and Padded come from C06Ext3; IsStd/IsRat/IsReal, Marked and Stages
come from C06Ext4. C04 Construction, PacketRF, RRegular, Good, PGood and C04/Packet/Tests
are still blocked by the missing Here/KD/First stacks; see REPORT.
-/

noncomputable section

open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd

/-- Carrier: the increment of exp over a nonzero interval is strictly below its right
endpoint times the interval length. -/
theorem ClosureExportRadcomC04Full :
    ∀ {a b : ℝ}, a < b → Real.exp b - Real.exp a < Real.exp b * (b - a) := by
  intro a b hab
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hne : -(b - a) ≠ 0 := neg_ne_zero.mpr hpos.ne'
  have hexp : Real.exp b * Real.exp (-(b - a)) = Real.exp a := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlt : 1 - Real.exp (-(b - a)) < b - a := by
    have h := Real.add_one_lt_exp hne
    linarith only [h]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos b)
  have hsub : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (-(b - a))) := by
    rw [← hexp]
    ring
  rwa [hsub]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC04

/-- Images of an arrow lie in the target full cut. -/
theorem arr_im_le_full {C : Sheet} (f : C.Arr) : f.im ≤ f.tgt.full := by
  intro x hx
  change x ∈ (f.src.full).sg.map f.run at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact C.tgt_rule f.good y

/-- The image of the identity arrow is the full cut. -/
theorem arr_id_im {C : Sheet} (X : C.Ob) : X.id.im = X.full := by
  apply Sheet.Cut.sg_injective
  ext x
  constructor
  · intro hx
    change x ∈ (X.full).sg.map X.id.run at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact C.pr_mem X y
  · intro hx
    exact ⟨x, hx, C.pr_self X hx⟩

/-! ## Wall field lemmas and closed domains -/

namespace Wall

variable {J : Type} {p q r : Wall J}

theorem v_add : (p + q).v = p.v := rfl
theorem j_add : (p + q).j = p.j := rfl
theorem t_add : (p + q).t = p.t + q.t := rfl
theorem v_sub : (p - q).v = p.v := rfl
theorem j_sub : (p - q).j = p.j := rfl
theorem t_sub : (p - q).t = p.t - q.t := rfl
theorem v_setT (t : ℝ) : (p.setT t).v = p.v := rfl
theorem j_setT (t : ℝ) : (p.setT t).j = p.j := rfl
theorem t_setT (t : ℝ) : (p.setT t).t = t := rfl

/-- Change label element. -/
def retag {J : Type} {K : Type} (p : Wall J) (k : K) : Wall K := ⟨p.v, k, p.t⟩

theorem wt_add (h : p.v = q.v) : (p + q).wt = p.wt + q.wt := by
  simp only [wt, v_add, t_add, h, add_smul]

theorem wt_sub (h : p.v = q.v) : (p - q).wt = p.wt - q.wt := by
  simp only [wt, v_sub, t_sub, h, sub_smul]

theorem wt_zero (h : p.t = 0) : p.wt = 0 := by
  simp only [wt, h, zero_smul]

theorem same_refl : p.Same p := ⟨rfl, rfl⟩

theorem Same.symm (h : p.Same q) : q.Same p := ⟨h.1.symm, h.2.symm⟩

theorem Alt.symm (h : p.Alt q) : q.Alt p := ⟨h.1.symm, h.2.symm⟩

theorem Same.trans (h : p.Same q) (g : q.Same r) : p.Same r :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem Same.eq (h : p.Same q) (ht : p.t = q.t) : p = q := by
  cases p with
  | mk v1 j1 t1 =>
    cases q with
    | mk v2 j2 t2 =>
      change t1 = t2 at ht
      obtain ⟨rfl, rfl⟩ := h
      rw [ht]

theorem Same.wt_add (h : p.Same q) : (p + q).wt = p.wt + q.wt := Wall.wt_add h.1

theorem setT_self : p.setT p.t = p := by
  cases p
  rfl

theorem sub_add (p q : Wall J) : p - q + q = p := by
  have h : p - q + q = p.setT (p.t - q.t + q.t) := rfl
  rw [h]
  cases p
  simp [Wall.setT]

theorem Same.add_comm (h : p.Same q) : p + q = q + p := by
  have h1 : p + q = p.setT (p.t + q.t) := rfl
  have h2 : q + p = q.setT (q.t + p.t) := rfl
  rw [h1, h2]
  cases p with
  | mk v1 j1 t1 =>
    cases q with
    | mk v2 j2 t2 =>
      obtain ⟨rfl, rfl⟩ := h
      simp only [Wall.setT]
      rw [add_comm]

theorem Same.add_sub (h : p.Same q) : p + (q - p) = q := by
  have h' : p + (q - p) = p.setT (p.t + (q.t - p.t)) := rfl
  rw [h']
  cases p with
  | mk v1 j1 t1 =>
    cases q with
    | mk v2 j2 t2 =>
      obtain ⟨rfl, rfl⟩ := h
      simp only [Wall.setT]
      rw [show t1 + (t2 - t1) = t2 by ring]

end Wall

namespace WallDom

theorem Step.retag {D : WallDom} {J : Type} {p : Wall J} (h : D.Step p) {K : Type} (k : K) :
    D.Step (p.retag k) :=
  ⟨h.ray, h.scalar, h.nonneg⟩

theorem Step.setT {D : WallDom} {J : Type} {p : Wall J} {t : ℝ} (h : D.Step p)
    (ht : D.Scalar t) (ht' : 0 ≤ t) : D.Step (p.setT t) :=
  ⟨h.ray, ht, ht'⟩

namespace Closed

variable {D : WallDom} {J : Type} {A : HMat ℕ} {p q : Wall J} {t u : ℝ}

theorem step (dc : D.Closed) (hA : D.Valid A) (h : D.Step p) : D.Valid (A + p.wt) :=
  dc.step' hA h.ray h.scalar

theorem back' (dc : D.Closed) (hA : D.Valid A) {v : QRow ℕ} (hv : D.Ray v)
    (ht : D.Scalar t) : D.Valid (A - t • v.sq) := by
  simpa only [sub_eq_add_neg, neg_smul] using dc.step' hA hv (dc.neg ht)

theorem back (dc : D.Closed) (hA : D.Valid A) (h : D.Step p) : D.Valid (A - p.wt) :=
  dc.back' hA h.ray h.scalar

theorem step_iff (dc : D.Closed) (h : D.Step p) : D.Valid (A + p.wt) ↔ D.Valid A :=
  ⟨fun e => by simpa using dc.back e h, fun e => dc.step e h⟩

theorem back_iff (dc : D.Closed) (h : D.Step p) : D.Valid (A - p.wt) ↔ D.Valid A :=
  ⟨fun e => by simpa using dc.step e h, fun e => dc.back e h⟩

theorem zero (dc : D.Closed) : D.Scalar 0 := dc.rat .zero

theorem one (dc : D.Closed) : D.Scalar 1 := dc.rat .one

theorem sub (dc : D.Closed) (ht : D.Scalar t) (hu : D.Scalar u) : D.Scalar (t - u) := by
  rw [sub_eq_add_neg]
  exact dc.add ht (dc.neg hu)

theorem nsmul (dc : D.Closed) (ht : D.Scalar t) (n : ℕ) : D.Scalar (n • t) := by
  induction n with
  | zero => simpa using dc.zero
  | succ n ih =>
      have h : (n + 1) • t = n • t + t := by
        rw [add_nsmul, one_nsmul]
      rw [h]
      exact dc.add ih ht

theorem step_add (dc : D.Closed) (hp : D.Step p) (hq : D.Step q) : D.Step (p + q) :=
  ⟨hp.ray, dc.add hp.scalar hq.scalar, add_nonneg hp.nonneg hq.nonneg⟩

theorem step_sub (dc : D.Closed) (hp : D.Step p) (hq : D.Step q) (h : q.t ≤ p.t) :
    D.Step (p - q) :=
  ⟨hp.ray, dc.sub hp.scalar hq.scalar, sub_nonneg.mpr h⟩

end Closed

end WallDom

/-! ## Typing and Basic wall API on the accepted Laws -/

namespace WallRep

variable {C : Sheet} {J : Type}

/-- Well-typedness on the domain. -/
structure Typed (W : WallRep C J) (D : WallDom) : Prop where
  on {A} {p : Wall J} : D.Valid A → D.Step p →
    (W.d p A).On (W.X A) (W.X (A + p.wt))

variable {W : WallRep C J} {D : WallDom}

theorem Typed.into {A : HMat ℕ} {p : Wall J} (dc : D.Closed) (h : W.Typed D)
    (hA : D.Valid A) (hp : D.Step p) :
    (W.into p A).On (W.X (A - p.wt)) (W.X A) := by
  have h' := h.on (dc.back hA hp) hp
  have hwt : A - p.wt + p.wt = A := sub_add_cancel A p.wt
  simpa only [WallRep.into, hwt] using h'

theorem Typed.im_le {A : HMat ℕ} {p : Wall J} (dc : D.Closed) (h : W.Typed D)
    (hA : D.Valid A) (hp : D.Step p) :
    W.im p A ≤ (W.X A).full := by
  have h' := h.into dc hA hp
  rw [show W.im p A = (W.into p A).im from rfl, ← h'.tgt]
  exact arr_im_le_full (W.into p A)

theorem Laws.typed (h : W.Laws D) : W.Typed D := ⟨h.on⟩

theorem Laws.into {A : HMat ℕ} {p : Wall J} (dc : D.Closed) (h : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) :
    (W.into p A).On (W.X (A - p.wt)) (W.X A) :=
  h.typed.into dc hA hp

theorem Laws.im_le {A : HMat ℕ} {p : Wall J} (dc : D.Closed) (h : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) :
    W.im p A ≤ (W.X A).full :=
  h.typed.im_le dc hA hp

theorem Laws.into_zero {A : HMat ℕ} {p : Wall J} (h : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) (ht : p.t = 0) :
    W.into p A = (W.X A).id := by
  have hwt : p.wt = 0 := Wall.wt_zero ht
  show W.d p (A - p.wt) = (W.X A).id
  rw [hwt, sub_zero]
  exact h.zero hA hp ht

theorem Laws.im_zero {A : HMat ℕ} {p : Wall J} (h : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) (ht : p.t = 0) :
    W.im p A = (W.X A).full := by
  rw [show W.im p A = (W.into p A).im from rfl, h.into_zero hA hp ht]
  exact arr_id_im (W.X A)

theorem Laws.into_add {A : HMat ℕ} {p q : Wall J} (dc : D.Closed) (h : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Same q) :
    W.into (p + q) A = Arr.comp (W.into q A) (W.into p (A - q.wt)) := by
  rw [WallRep.into, ha.wt_add, add_comm, ← sub_sub,
    h.add (dc.back (dc.back hA hq) hp) hp hq ha, sub_add_cancel]
  rfl

theorem Laws.into_comm {A : HMat ℕ} {p q : Wall J} (dc : D.Closed) (h : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) :
    Arr.comp (W.into q A) (W.into p (A - q.wt)) =
      Arr.comp (W.into p A) (W.into q (A - p.wt)) := by
  have hc := h.comm (dc.back (dc.back hA hq) hp) hp hq
  rw [sub_add_cancel] at hc
  simp only [WallRep.into]
  rw [hc, sub_right_comm, sub_add_cancel]

variable {T : SeedC06.Tower}

/-- Well-typedness of the marker action on the domain. -/
structure MarkTyped (W : WallRep C J) (D : WallDom) (P : HMat ℕ → Prop)
    (m : SeedC06.MarkMap T C) : Prop where
  on {A H s} : D.Valid A → P H → s ∈ T.H H →
    (m H A s).On (W.X A) (W.X (A + H))

theorem MarkLaws.typed {P : HMat ℕ → Prop} {m : SeedC06.MarkMap T C}
    (h : W.MarkLaws D P m) : W.MarkTyped D P m := ⟨h.on⟩

end WallRep

/-! ## Packet rows -/

/-- Allowed wall rays where we ask for packet data: an axis, or a sum or difference of
two distinct axes. -/
inductive PacketRow (s : Finset ℕ) : QRow ℕ → Prop
  | axis {i} (hi : i ∈ s) :
      PacketRow s (Conjectures.Bsd.SeedC03.QMat.unitRow i)
  | pair {i j} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
      {z : ℤ} (hz : z = 1 ∨ z = -1) :
      PacketRow s (Conjectures.Bsd.SeedC03.QMat.unitRow i +
        z • Conjectures.Bsd.SeedC03.QMat.unitRow j)

end Conjectures.Bsd.SeedC04
