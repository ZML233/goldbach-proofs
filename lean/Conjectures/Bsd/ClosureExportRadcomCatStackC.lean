import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext13

/-!
BSD desk CatStackC: Cat.Maps.Basic, Cat.Maps.PP cut API, Cat.Maps.Link cut API,
Cat.Length.Map and Cat.Action.Measured, rebuilt over the accepted C06Ext13 carrier.
The inverse API is not in the base; Link.arr / Link.cmp / inverse laws are not in
this parcel (disclosed in the report).
-/

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd

/-- Carrier: (-1) * k = -k in the quaternions (Mathlib-only, fresh). -/
theorem ClosureExportRadcomCatStackC :
    (-1 : Quaternion ℝ) * ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, -1⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Length

/-- Charge proportional to length (source Cat/Action/Measured.lean). -/
def multiple (C : Sheet) [C.Length] (c : ℝ) : C.Charge where
  eval x := len x * c
  zero := by rw [Cut.len_bot, zero_mul]
  val x y := by rw [← add_mul, ← add_mul, len_val]
  map f x h := by
    have h' := (Length.charge C).map f h
    exact (add_mul _ _ _).symm.trans (congrArg (· * c) h')

end Length

namespace Map

variable {C D : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {f g : C.Arr}

/-! ### Basic additive-map API (source Cat/Maps/Basic.lean) -/

theorem arr_on (h : Arr.On f X Y) : Arr.On (F.arr f) (F.ob X) (F.ob Y) :=
  ⟨by rw [F.src_arr, h.src], by rw [F.tgt_arr, h.tgt]⟩

theorem arr_par (h : f.Par g) : (F.arr f).Par (F.arr g) :=
  ⟨by rw [F.src_arr, F.src_arr, h.src], by rw [F.tgt_arr, F.tgt_arr, h.tgt]⟩

theorem arr_id (d : F.Dom X) : F.arr X.id = (F.ob X).id := F.arr_id' X d

theorem arr_add (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g p d e

theorem arr_comp (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) := F.arr_comp' g f m d e k

theorem arr_zero (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (by rw [F.src_arr]; rfl) (by rw [F.tgt_arr]; rfl) (fun x => ?_)
  have h := Arr.congr_apply (F.arr_add (f := X.zero Y) (g := X.zero Y) (Arr.Par.refl (X.zero Y)) d e) x
  rw [Arr.add_zero_arr, Arr.add_apply (Arr.Par.refl (F.arr (X.zero Y))) x] at h
  rw [Ob.zero_apply]
  have h2 : (F.arr (X.zero Y)).run x + (F.arr (X.zero Y)).run x = 0 + (F.arr (X.zero Y)).run x := by
    rw [zero_add]; exact h.symm
  exact add_right_cancel h2

theorem full_ob_zero : (F.ob 0).full = ⊥ := by
  have h : (0 : C.Ob).id = (0 : C.Ob).zero 0 := by
    refine Arr.ext rfl rfl (fun x => ?_)
    rw [Ob.zero_apply]
    simpa [Ob.full_zero, Cut.mem_bot] using (0 : C.Ob).id_mem x
  have k := congrArg F.arr h
  rw [F.arr_id F.dom_zero, F.arr_zero F.dom_zero F.dom_zero] at k
  apply le_bot_iff.mp
  intro x hx
  rw [Cut.mem_bot, ← Ob.id_apply hx, k, Ob.zero_apply]

theorem zero_iso : ((F.ob 0).zero 0).Iso := by
  constructor
  · rw [Arr.mono_iff]
    intro x hx h0
    have hx' : x ∈ (F.ob 0).full := hx
    simpa [full_ob_zero, Cut.mem_bot] using hx'
  · rw [Arr.epi_iff]
    intro y hy
    have hy' : y ∈ (0 : D.Ob).full := hy
    have hy0 : y = 0 := by simpa [Ob.full_zero, Cut.mem_bot] using hy'
    refine ⟨0, ?_, ?_⟩
    · show 0 ∈ (F.ob 0).full
      rw [full_ob_zero, Cut.mem_bot]
    · rw [Ob.zero_apply, hy0]

/-! ### Canonical links (source Cat/Maps/Link.lean head) -/

instance : Zero F.Link :=
  ⟨⟨0, 0, F.dom_zero, (F.ob 0).zero 0, ⟨rfl, rfl⟩, F.zero_iso⟩⟩

instance : Inhabited F.Link := ⟨0⟩

open Classical in
def linkOf (X : C.Ob) (Y : D.Ob) (i : D.Arr) : F.Link :=
  if h : F.Dom X ∧ Arr.On i (F.ob X) Y ∧ i.Iso then
    ⟨X, Y, h.1, i, h.2.1, h.2.2⟩ else 0

def link (X : C.Ob) : F.Link := F.linkOf X (F.ob X) (F.ob X).id

section LinkBasic
variable {X Y : C.Ob} {Z : D.Ob} {i : D.Arr}

theorem linkOf_eq (d : F.Dom X) (h : Arr.On i (F.ob X) Z) (u : i.Iso) :
    F.linkOf X Z i = ⟨X, Z, d, i, h, u⟩ := by
  unfold linkOf
  exact dite_eq_left ⟨d, h, u⟩

theorem src_linkOf (d : F.Dom X) (h : Arr.On i (F.ob X) Z) (u : i.Iso) :
    (F.linkOf X Z i).src = X := by rw [F.linkOf_eq d h u]

theorem tgt_linkOf (d : F.Dom X) (h : Arr.On i (F.ob X) Z) (u : i.Iso) :
    (F.linkOf X Z i).tgt = Z := by rw [F.linkOf_eq d h u]

theorem iso_linkOf (d : F.Dom X) (h : Arr.On i (F.ob X) Z) (u : i.Iso) :
    (F.linkOf X Z i).iso = i := by rw [F.linkOf_eq d h u]

theorem src_link (d : F.Dom X) : (F.link X).src = X :=
  F.src_linkOf d ⟨rfl, rfl⟩ ⟨Ob.ker_id _, Ob.im_id _⟩

theorem tgt_link (d : F.Dom X) : (F.link X).tgt = F.ob X :=
  F.tgt_linkOf d ⟨rfl, rfl⟩ ⟨Ob.ker_id _, Ob.im_id _⟩

theorem iso_link (d : F.Dom X) : (F.link X).iso = (F.ob X).id :=
  F.iso_linkOf d ⟨rfl, rfl⟩ ⟨Ob.ker_id _, Ob.im_id _⟩

end LinkBasic

/-! ### PP cut API (source Cat/Maps/PP.lean) -/

section PPCut
variable [F.PP]

theorem cut_bot : F.cut ⊥ = ⊥ := Map.PP.bot (F := F)

theorem cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := Map.PP.sup (F := F) U V

theorem cut_full {X : C.Ob} (d : F.Dom X) : F.cut X.full = (F.ob X).full :=
  Map.PP.full (F := F) X d

theorem cut_inf {X : C.Ob} (U V : C.Cut) (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := Map.PP.inf (F := F) U V d u v

theorem cut_map (f : C.Arr) (U : C.Cut) (d : F.Dom f.src) (e : F.Dom f.tgt)
    (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := Map.PP.map (F := F) f U d e u

theorem cut_comap (f : C.Arr) (U : C.Cut) (d : F.Dom f.src) (e : F.Dom f.tgt)
    (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := Map.PP.comap (F := F) f U d e u

theorem cut_mono : Monotone F.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.sup U) = s.sup (fun i => F.cut (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cut_bot]
  | insert a s ha ih => rw [Finset.sup_insert, Finset.sup_insert, cut_sup, ih]

theorem cut_im (f : C.Arr) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by
  show F.cut (f.map f.src.full) = (F.arr f).im
  rw [F.cut_map f f.src.full d e le_rfl, F.cut_full d, Arr.map_full (F.src_arr f)]

theorem cut_ker (f : C.Arr) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by
  show F.cut (f.comap ⊥) = (F.arr f).ker
  rw [F.cut_comap f ⊥ d e bot_le, cut_bot, Arr.comap_bot]

theorem cut_le_full {X : C.Ob} (d : F.Dom X) (U : C.Cut) (u : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  rw [← F.cut_full d]
  exact F.cut_mono u

theorem cut_le_src (d : F.Dom f.src) (U : C.Cut) (u : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by
  rw [F.src_arr]
  exact F.cut_le_full d U u

theorem cut_le_tgt (e : F.Dom f.tgt) (U : C.Cut) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by
  rw [F.tgt_arr]
  exact F.cut_le_full e U u

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    refine ⟨?_, ?_⟩
    · rw [F.tgt_arr, F.src_arr, m]
    · rw [← F.cut_im _ d e, h.eq, F.cut_ker _ (m ▸ e) k]

theorem exact_arr [F.MidExact] (h : Exact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) := MidExact.mid h d e k

theorem shortExact_arr [F.ExactOn] (h : ShortExact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) := ExactOn.short h d e k

theorem mono_arr [F.MidExact] (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono := by
  have k : Exact (f.src.zero f.src) f := ⟨rfl, by rw [Ob.im_zero, h]⟩
  change (F.arr f).ker = ⊥
  rw [← (F.exact_arr k d d e).eq, F.arr_zero d d, Ob.im_zero]

theorem epi_arr [F.MidExact] (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi := by
  have k : Exact f (f.tgt.zero f.tgt) := ⟨rfl, by rw [Ob.ker_zero, h]⟩
  change (F.arr f).im = (F.arr f).tgt.full
  rw [(F.exact_arr k d e e).eq, F.arr_zero e e, Ob.ker_zero, F.tgt_arr]

instance (priority := 100) [F.MidExact] : F.ExactOn where
  short h d e k := ⟨F.exact_arr h.toExact d e k, F.mono_arr h.mono d e, F.epi_arr h.epi (h.mid ▸ e) k⟩

end PPCut

/-! ### Link cut API (source Cat/Maps/PP.lean, Link section) -/

namespace Link
variable {F} [F.PP]
variable {U V : C.Cut}

theorem cut_le_full (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  show l.iso.map (F.cut (U ⊓ l.src.full)) ≤ l.tgt.full
  calc l.iso.map (F.cut (U ⊓ l.src.full)) ≤ l.iso.im := Arr.map_le_im _ _
    _ ≤ l.iso.tgt.full := Arr.im_le_full _
    _ = l.tgt.full := by rw [l.iso_on.tgt]

theorem cut_inf_src (l : F.Link) (U : C.Cut) : l.cut (U ⊓ l.src.full) = l.cut U := by
  show l.iso.map (F.cut ((U ⊓ l.src.full) ⊓ l.src.full)) = l.iso.map (F.cut (U ⊓ l.src.full))
  rw [inf_assoc, inf_idem]

theorem cut_eq (l : F.Link) (h : U ≤ l.src.full) : l.cut U = l.iso.map (F.cut U) := by
  show l.iso.map (F.cut (U ⊓ l.src.full)) = l.iso.map (F.cut U)
  rw [inf_eq_left.mpr h]

theorem cut_bot (l : F.Link) : l.cut ⊥ = ⊥ := by
  show l.iso.map (F.cut (⊥ ⊓ l.src.full)) = ⊥
  rw [bot_inf_eq, Map.cut_bot, Arr.map_bot]

theorem cut_sup (l : F.Link) (U V : C.Cut) : l.cut (U ⊔ V) = l.cut U ⊔ l.cut V := by
  show l.iso.map (F.cut ((U ⊔ V) ⊓ l.src.full)) =
    l.iso.map (F.cut (U ⊓ l.src.full)) ⊔ l.iso.map (F.cut (V ⊓ l.src.full))
  rw [Cut.sup_inf_full_distrib, Map.cut_sup, Arr.map_sup]

theorem cut_mono (l : F.Link) : Monotone l.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_finset_sup {ι : Type*} (l : F.Link) (s : Finset ι) (U : ι → C.Cut) :
    l.cut (s.sup U) = s.sup (fun i => l.cut (U i)) := by
  show l.iso.map (F.cut (s.sup U ⊓ l.src.full)) =
    s.sup (fun i => l.iso.map (F.cut (U i ⊓ l.src.full)))
  rw [Cut.finset_sup_inf_full_distrib, Map.cut_finset_sup, Arr.map_finset_sup]

theorem cut_inf (l : F.Link) (U V : C.Cut) : l.cut (U ⊓ V) = l.cut U ⊓ l.cut V := by
  show l.iso.map (F.cut ((U ⊓ V) ⊓ l.src.full)) =
    l.iso.map (F.cut (U ⊓ l.src.full)) ⊓ l.iso.map (F.cut (V ⊓ l.src.full))
  have hm : l.iso.Mono := l.isIso.mono
  rw [← Arr.Mono.map_inf hm (F.cut (U ⊓ l.src.full)) (F.cut (V ⊓ l.src.full)),
    ← Map.cut_inf (F := F) (X := l.src) (U ⊓ l.src.full) (V ⊓ l.src.full) l.dom
      inf_le_right inf_le_right,
    show (U ⊓ l.src.full) ⊓ (V ⊓ l.src.full) = (U ⊓ V) ⊓ l.src.full from by ac_rfl]

theorem cut_full (l : F.Link) : l.cut l.src.full = l.tgt.full := by
  rw [cut_eq l le_rfl, Map.cut_full (F := F) l.dom]
  have h : (F.ob l.src) = l.iso.src := l.iso_on.src.symm
  rw [h, Arr.map_full (f := l.iso) (X := l.iso.src) rfl, l.isIso.epi, l.iso_on.tgt]

theorem cut_full_of (l : F.Link) {X : C.Ob} (h : X = l.src) :
    l.cut X.full = l.tgt.full := h ▸ cut_full l

theorem comap_cut (l : F.Link) (U : C.Cut) :
    l.iso.comap (l.cut U) = F.cut (U ⊓ l.src.full) := by
  show l.iso.comap (l.iso.map (F.cut (U ⊓ l.src.full))) = F.cut (U ⊓ l.src.full)
  rw [Arr.Mono.comap_map l.isIso.mono (by rw [l.iso_on.src]; exact Map.cut_le_full (F := F) l.dom _ inf_le_right)]

end Link

variable [F.PP]

theorem link_cut {X : C.Ob} (d : F.Dom X) (U : C.Cut) (u : U ≤ X.full) :
    (F.link X).cut U = F.cut U := by
  have hs : (F.link X).src = X := F.src_link d
  rw [Link.cut_eq (l := F.link X) (by rw [hs]; exact u), F.iso_link d,
    Ob.map_id, inf_eq_left.mpr (F.cut_le_full d U u)]

end Map

namespace Map

variable {C D : Sheet}

/-! ### Preserving length and charge (source Cat/Length/Map.lean) -/

section Preserves
variable {F : C.Map D} [F.PP] {X Y : C.Ob} {f g : C.Arr} {U V : C.Cut}
variable {q : C.Charge} {r : D.Charge}

theorem Preserves.obj (p : F.Preserves q r) (d : F.Dom X) : r.obj (F.ob X) = q.obj X := by
  rw [← Charge.full r (F.ob X), ← F.cut_full d]
  exact p d le_rfl

theorem Preserves.arr (p : F.Preserves q r) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    r.arr (F.arr f) = q.arr f := by
  rw [← Charge.im r (F.arr f), ← F.cut_im f d e]
  exact p e f.im_le_full

theorem Preserves.gap (p : F.Preserves q r) (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    r.gap (F.cut U) (F.cut V) = q.gap U V := by
  rw [Charge.gap, ← F.cut_inf U V d u v, p d u, p d (inf_le_left.trans u), Charge.gap]

theorem Preserves.link (p : F.Preserves q r) (l : F.Link) (u : U ≤ l.src.full) :
    r (l.cut U) = q U := by
  rw [Link.cut_eq l u,
    Charge.map_mono_arr r l.isIso.mono (by rw [l.iso_on.src]; exact F.cut_le_full l.dom U u)]
  exact p l.dom u

theorem Preserves.link_obj (p : F.Preserves q r) (l : F.Link) : r.obj l.tgt = q.obj l.src := by
  rw [← Charge.full r l.tgt, ← Link.cut_full l]
  exact p.link l le_rfl

theorem Preserves.link_gap (p : F.Preserves q r) (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    r.gap (l.cut U) (l.cut V) = q.gap U V := by
  rw [Charge.gap, ← Link.cut_inf l U V, p.link l u, p.link l (inf_le_left.trans u), Charge.gap]

theorem Preserves.of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → r.obj (F.ob Y) = q.obj Y) :
    F.Preserves q r := by
  intro X U d u
  have e : F.Dom (X.incl U).tgt := by rw [Ob.tgt_incl]; exact d
  have b : F.Dom (X.incl U).src := ClosedSub.sub_closed (F := F) (X.mono_incl U) e
  rw [← Ob.im_incl u, F.cut_im (X.incl U) b e, Charge.im r,
    Charge.arr_mono r (F.mono_arr (X.mono_incl U) b e), F.src_arr, h _ b,
    Charge.im q, Charge.arr_mono q (X.mono_incl U)]

end Preserves

section LengthPreserving
variable {F : C.Map D} [F.PP] {X : C.Ob} {U V : C.Cut} {f : C.Arr}
variable [C.Length] [D.Length]

theorem lengthPreserving_iff : F.LengthPreserving ↔
    F.Preserves (Length.charge C) (Length.charge D) :=
  ⟨fun h _ _ => h.len_cut, fun h => ⟨fun d u => h d u⟩⟩

theorem LengthPreserving.of_rk [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → (F.ob Y).rk = Y.rk) : F.LengthPreserving :=
  (lengthPreserving_iff (F := F)).mpr (Preserves.of_obj h)

variable [F.LengthPreserving]

theorem preserves_length : F.Preserves (Length.charge C) (Length.charge D) :=
  (lengthPreserving_iff (F := F)).mp inferInstance

theorem len_cut (d : F.Dom X) (u : U ≤ X.full) : len (F.cut U) = len U :=
  F.preserves_length d u

theorem rk_ob (d : F.Dom X) : (F.ob X).rk = X.rk :=
  F.preserves_length.obj d

theorem len_arr (d : F.Dom f.src) (e : F.Dom f.tgt) : len (F.arr f) = len f :=
  F.preserves_length.arr d e

theorem gap_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (F.cut U) (F.cut V) = gap U V :=
  F.preserves_length.gap d u v

theorem dist_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    dist (F.cut U) (F.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, F.gap_cut d u v, F.gap_cut d v u, Cut.dist_eq, d1_eq]

theorem lipschitzOn_cut (d : F.Dom X) :
    LipschitzOnWith 1 F.cut (Set.Iic X.full) :=
  .of_dist_le_mul fun _ u _ v => by rw [F.dist_cut d u v]; simp

theorem reflects_of_length [C.Ranked] : F.Reflects where
  le_of d U V u v h := le_of_gap (by rw [← F.gap_cut d u v, gap_of_le h])

namespace Link
variable {U V : C.Cut} {f : C.Arr}

theorem len_cut (l : F.Link) (u : U ≤ l.src.full) : len (l.cut U) = len U :=
  F.preserves_length.link l u

theorem rk_tgt (l : F.Link) : l.tgt.rk = l.src.rk :=
  F.preserves_length.link_obj l

theorem gap_cut (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = gap U V :=
  F.preserves_length.link_gap l u V

theorem dist_cut (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    dist (l.cut U) (l.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, l.gap_cut u V, l.gap_cut v U, Cut.dist_eq, d1_eq]

theorem gap_cut_le (l : F.Link) (U V : C.Cut) : gap (l.cut U) (l.cut V) ≤ gap U V := by
  rw [← l.cut_inf_src U, ← l.cut_inf_src V,
    l.gap_cut (U := U ⊓ l.src.full) (V := V ⊓ l.src.full) inf_le_right]
  exact gap_inf_right_le U V l.src.full

theorem lipschitz_cut (l : F.Link) : LipschitzWith 1 l.cut :=
  .of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul, Cut.dist_eq, Cut.dist_eq, d1_eq, d1_eq]
    exact add_le_add (l.gap_cut_le u v) (l.gap_cut_le v u)

end Link

end LengthPreserving

/-! ### Measured maps (source Cat/Action/Measured.lean) -/

section Measured
variable [C.Length] [D.Length] {c : ℝ}

/-- A scale law for length on objects and cuts. -/
def Measured (F : C.Map D) [F.PP] (q : D.Charge) (c : ℝ) : Prop :=
  F.Preserves (Length.multiple C c) q

namespace Measured
variable {F : C.Map D} [F.PP] {q : D.Charge} {c : ℝ}

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ X, F.Dom X → q.obj (F.ob X) = X.rk * c) : F.Measured q c :=
  Preserves.of_obj h

theorem obj (h : F.Measured q c) {X : C.Ob} (d : F.Dom X) : q.obj (F.ob X) = X.rk * c :=
  Preserves.obj h d

theorem arr (h : F.Measured q c) {f : C.Arr} (d : F.Dom f.src) (e : F.Dom f.tgt) :
    q.arr (F.arr f) = len f * c :=
  Preserves.arr h d e

theorem cut (h : F.Measured q c) {X : C.Ob} {U : C.Cut} (d : F.Dom X) (u : U ≤ X.full) :
    q (F.cut U) = len U * c := h d u

theorem gap (h : F.Measured q c) {X : C.Ob} {U V : C.Cut} (d : F.Dom X)
    (u : U ≤ X.full) (v : V ≤ X.full) :
    q.gap (F.cut U) (F.cut V) = gap U V * c :=
  (Preserves.gap h d u v).trans (sub_mul _ _ _).symm

theorem d1 (h : F.Measured q c) {X : C.Ob} {U V : C.Cut} (d : F.Dom X)
    (u : U ≤ X.full) (v : V ≤ X.full) :
    q.d1 (F.cut U) (F.cut V) = dist U V * c := by
  rw [Charge.d1, gap h d u v, gap h d v u, ← add_mul, Cut.dist_eq, d1_eq]

theorem reflects (h : F.Measured q c) [C.Ranked] (hc : c ≠ 0) : F.Reflects where
  le_of d U V u v e := by
    have h0 : (HeckeWeil.AR.gap U V) * c = 0 := by
      rw [← gap h d u v, Charge.gap, inf_of_le_left e, sub_self]
    exact le_of_gap ((mul_eq_zero.mp h0).resolve_right hc).le

theorem lp [D.Length] (h : F.Measured (Length.charge D) 1) : F.LengthPreserving :=
  ⟨fun d u => (cut h d u).trans (mul_one _)⟩

end Measured

/-- A PP map scaling lengths by a nonnegative multiplier (source C05/Geom/LinkFlag.lean). -/
structure ScaleLen (M : C.Map D) [M.PP] (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  len_cut {X : C.Ob} {U : C.Cut} : M.Dom X → U ≤ X.full → len (M.cut U) = c * len U

theorem scaleLen_one (M : C.Map D) [M.PP] [M.LengthPreserving] : M.ScaleLen 1 :=
  ⟨zero_le_one, fun d u => (M.len_cut d u).trans (one_mul _).symm⟩

theorem Measured.scaleLen {M : C.Map D} [M.PP] (h : M.Measured (Length.charge D) c) (hc : 0 ≤ c) :
    M.ScaleLen c :=
  ⟨hc, fun d u => (Measured.cut h d u).trans (mul_comm ..)⟩

namespace ScaleLen
variable {M : C.Map D} [M.PP] {c : ℝ}

theorem measured (h : M.ScaleLen c) : M.Measured (Length.charge D) c :=
  fun _ _ d u => (h.len_cut d u).trans (mul_comm ..)

theorem rk_ob (h : M.ScaleLen c) {X : C.Ob} (d : M.Dom X) : (M.ob X).rk = c * X.rk :=
  (Measured.obj h.measured d).trans (mul_comm ..)

theorem len_arr (h : M.ScaleLen c) {f : C.Arr} (d : M.Dom f.src) (e : M.Dom f.tgt) :
    len (M.arr f) = c * len f :=
  (Measured.arr h.measured d e).trans (mul_comm ..)

theorem gap_cut (h : M.ScaleLen c) {X : C.Ob} {U V : C.Cut} (d : M.Dom X)
    (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (M.cut U) (M.cut V) = c * gap U V :=
  (Measured.gap h.measured d u v).trans (mul_comm ..)

theorem len_link (h : M.ScaleLen c) (l : M.Link) {U : C.Cut} (u : U ≤ l.src.full) :
    len (l.cut U) = c * len U :=
  (Preserves.link h.measured l u).trans (mul_comm ..)

theorem rk_tgt (h : M.ScaleLen c) (l : M.Link) : l.tgt.rk = c * l.src.rk :=
  (Preserves.link_obj h.measured l).trans (mul_comm ..)

theorem gap_link (h : M.ScaleLen c) (l : M.Link) {U : C.Cut} (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = c * gap U V := by
  rw [gap_eq, gap_eq, ← l.cut_inf, h.len_link l u, h.len_link l (inf_le_left.trans u), mul_sub]

end ScaleLen

end Measured

end Map

end Conjectures.Bsd.SeedC03.Sheet
