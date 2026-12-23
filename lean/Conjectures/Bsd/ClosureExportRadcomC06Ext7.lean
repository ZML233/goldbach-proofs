import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6

/-!
BSD desk C06Ext7: first slice of the Cat/UP split.
Cat.Basic light core lemmas, Cat.Arr, Cat.Cut, Cat.Image, and the UP.Spec layer
(HonestMeets, UP.Fits, FitsArr, FitsCut, Data, Model, UPTheory), rebuilt over the
C03V2 Sheet/Cut/Arr/Charge/Length core that is already present in the carrier.
Carrier: qk * qk = -1 from ST/QScalar.lean, inlined as a quaternion identity.
Cat.Length is already in C03V2 (Charge/Length/Ranked/Complete/len); Cat.Length
map layers and UP.Defs/Existence stay blocked; see REPORT for measured closure.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic unit k squares to minus one. -/
theorem ClosureExportRadcomC06Ext7 :
    (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * ⟨0, 0, 0, 1⟩ = -1 := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

namespace Cut

variable {C : Sheet} {U V W : C.Cut} {x y z : C.El}

theorem le_def : U ≤ V ↔ ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V := Iff.rfl

theorem mem_of_le (h : U ≤ V) (hx : x ∈ U) : x ∈ V := h hx

theorem ext (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (AddSubgroup.ext h)

theorem zero_mem (U : C.Cut) : (0 : C.El) ∈ U := U.sg.zero_mem

theorem add_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := U.sg.add_mem hx hy

theorem neg_mem (U : C.Cut) (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx

theorem sub_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := U.sg.sub_mem hx hy

theorem neg_mem_iff : -x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa only [neg_neg] using U.neg_mem h, U.neg_mem⟩

theorem mem_bot : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_sup : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_sup_left (hx : x ∈ U) : x ∈ U ⊔ V := mem_of_le le_sup_left hx

theorem mem_sup_right (hx : x ∈ V) : x ∈ U ⊔ V := mem_of_le le_sup_right hx

theorem add_mem_sup {U V : C.Cut} (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ U ⊔ V :=
  mem_sup.mpr ⟨_, hx, _, hy, rfl⟩

end Cut

namespace Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g h : C.Arr} {x y : C.El}

theorem on_iff : f.On X Y ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem on_self (f : C.Arr) : f.On f.src f.tgt := ⟨rfl, rfl⟩

theorem par_iff : f.Par g ↔ f.src = g.src ∧ f.tgt = g.tgt :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem On.par (hf : f.On X Y) (hg : g.On X Y) : f.Par g :=
  ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩

theorem Par.refl (f : C.Arr) : f.Par f := ⟨rfl, rfl⟩

theorem Par.symm (h : f.Par g) : g.Par f := ⟨h.src.symm, h.tgt.symm⟩

theorem Par.trans (h1 : f.Par g) (h2 : g.Par h) : f.Par h :=
  ⟨h1.src.trans h2.src, h1.tgt.trans h2.tgt⟩

theorem extA (f g : C.Arr) (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  have eq : f.run = g.run := AddMonoidHom.ext he
  cases f
  cases g
  cases src
  cases tgt
  cases eq
  rfl

theorem ext (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g :=
  extA f g src tgt he

theorem congr_apply (h : f = g) (x : C.El) : f x = g x := h ▸ rfl

theorem apply_mem (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full := C.tgt_rule f.good x

theorem apply_id (h : f.src = X) (x : C.El) : f (X.id x) = f x := h ▸ C.src_rule f.good x

theorem id_apply_apply (h : f.tgt = X) (x : C.El) : X.id (f x) = f x :=
  C.pr_self X (h ▸ f.apply_mem x)

theorem On.apply_mem (h : f.On X Y) (x : C.El) : f x ∈ Y.full := h.tgt ▸ f.apply_mem x

theorem ext_mem (par : f.Par g)
    (he : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply ext par.src par.tgt
  intro x
  rw [← C.src_rule f.good x, he _ (C.pr_mem _ _), par.src, C.src_rule g.good x]

theorem On.ext (hf : f.On X Y) (hg : g.On X Y)
    (he : ∀ x ∈ X.full, f x = g x) : f = g := by
  apply ext_mem (On.par hf hg)
  intro x hx
  exact he x (hf.src ▸ hx)

end Arr

namespace Ob

variable {C : Sheet} {X Y : C.Ob} {U : C.Cut} {x : C.El}

theorem full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

theorem src_id (X : C.Ob) : X.id.src = X := rfl
theorem tgt_id (X : C.Ob) : X.id.tgt = X := rfl
theorem src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
theorem tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
theorem zero_apply (X Y : C.Ob) (x : C.El) : (X.zero Y) x = 0 := rfl

theorem id_mem (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem x

theorem id_apply {X : C.Ob} {x : C.El} (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

theorem id_apply_iff {X : C.Ob} {x : C.El} : X.id x = x ↔ x ∈ X.full :=
  ⟨fun e => e ▸ X.id_mem x, fun hx => id_apply hx⟩

theorem id_mem_of_mem (X : C.Ob) {x : C.El} {U : C.Cut} (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

theorem id_apply_of_ne {X Y : C.Ob} {x : C.El} (h : X ≠ Y) (hx : x ∈ Y.full) : X.id x = 0 :=
  C.pr_ne h hx

theorem full_disjoint {X Y : C.Ob} (h : X ≠ Y) : Disjoint X.full Y.full := by
  intro T hX hY x hx
  rw [← id_apply (hX hx), id_apply_of_ne h (hY hx)]
  exact Cut.zero_mem _

end Ob

namespace Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g h : C.Arr} {x y : C.El}

theorem src_neg (f : C.Arr) : (-f).src = f.src := rfl
theorem tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
theorem src_add (f g : C.Arr) : (f + g).src = f.src := rfl
theorem tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
theorem src_sub (f g : C.Arr) : (f - g).src = f.src := rfl
theorem tgt_sub (f g : C.Arr) : (f - g).tgt = f.tgt := rfl

theorem neg_apply (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl

theorem add_apply (p : f.Par g) (x : C.El) : (f + g) x = f x + g x := by
  have p' : g.Par f := ⟨p.src.symm, p.tgt.symm⟩
  change f x + f.tgt.id (g (f.src.id x)) = f x + g x
  rw [apply_id (f := g) p'.src x, id_apply_apply (f := g) p'.tgt x]

theorem sub_apply (p : f.Par g) (x : C.El) : (f - g) x = f x - g x := by
  change (f + -g) x = f x - g x
  rw [add_apply (show f.Par (-g) from p) x, neg_apply, sub_eq_add_neg]

theorem On.neg (hf : f.On X Y) : (-f).On X Y := ⟨hf.src, hf.tgt⟩

theorem add_comm_of (p : f.Par g) : f + g = g + f := by
  refine extA (f + g) (g + f) p.src p.tgt ?_
  intro x
  rw [add_apply p x, add_apply (Par.symm p) x, add_comm]

theorem add_assoc_of (p : f.Par g) (q : g.Par h) : f + g + h = f + (g + h) := by
  refine extA ((f + g) + h) (f + (g + h)) rfl rfl ?_
  intro x
  rw [add_apply (f := f + g) (g := h) (show (f + g).Par h from ⟨p.src.trans q.src, p.tgt.trans q.tgt⟩) x, add_apply (f := f) (g := g + h) (show f.Par (g + h) from ⟨p.src, p.tgt⟩) x, add_apply p x, add_apply q x, add_assoc]

theorem add_zero_arr (f : C.Arr) (X Y : C.Ob) : f + X.zero Y = f := by
  refine extA (f + X.zero Y) f rfl rfl ?_
  intro x
  change f x + f.tgt.id ((X.zero Y) (f.src.id x)) = f x
  rw [Ob.zero_apply, map_zero, add_zero]

theorem add_neg_arr (f : C.Arr) : f + -f = f.src.zero f.tgt := by
  refine extA (f + -f) (f.src.zero f.tgt) rfl rfl ?_
  intro x
  change f x + f.tgt.id (-(f (f.src.id x))) = 0
  rw [apply_id (f := f) rfl x, map_neg, id_apply_apply (f := f) rfl x]
  simp

theorem neg_comp (f g : C.Arr) : (-f).comp g = -(f.comp g) := rfl

theorem comp_neg (f g : C.Arr) : f.comp (-g) = -(f.comp g) := by
  refine extA (f.comp (-g)) (-(f.comp g)) rfl rfl ?_
  intro x
  exact map_neg f.run (g x)

theorem src_comp (g f : C.Arr) : (g.comp f).src = f.src := rfl
theorem tgt_comp (g f : C.Arr) : (g.comp f).tgt = g.tgt := rfl
theorem comp_apply (g f : C.Arr) (x : C.El) : (g.comp f) x = g (f x) := rfl
theorem comp_assoc (h g f : C.Arr) : (h.comp g).comp f = h.comp (g.comp f) := rfl
theorem On.comp (hg : g.On Y Z) (hf : f.On X Y) : (g.comp f).On X Z := ⟨hf.src, hg.tgt⟩

theorem comp_add (h : C.Arr) (p : f.Par g) : h.comp (f + g) = h.comp f + h.comp g := by
  refine extA (h.comp (f + g)) (h.comp f + h.comp g) rfl rfl ?_
  intro x
  rw [comp_apply, add_apply p x, add_apply (f := h.comp f) (g := h.comp g) ⟨show (h.comp f).src = (h.comp g).src from p.src, rfl⟩ x, comp_apply, comp_apply]
  exact map_add h.run (f x) (g x)

theorem add_comp (p : f.Par g) (h : C.Arr) : (f + g).comp h = f.comp h + g.comp h := by
  refine extA ((f + g).comp h) (f.comp h + g.comp h) rfl rfl ?_
  intro x
  rw [comp_apply, add_apply p (h x), add_apply (f := f.comp h) (g := g.comp h) ⟨rfl, show (f.comp h).tgt = (g.comp h).tgt from p.tgt⟩ x, comp_apply, comp_apply]

theorem mem_map : y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

theorem mem_map_of_mem (f : C.Arr) {x : C.El} (hx : x ∈ U) : f x ∈ f.map U :=
  mem_map.mpr ⟨x, hx, rfl⟩

theorem mem_map_src : y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [mem_map]
  refine ⟨?_, by rintro ⟨x, _, hu, e⟩; exact ⟨x, hu, e⟩⟩
  rintro ⟨x, hu, rfl⟩
  exact ⟨_, f.src.id_mem x, f.src.id_mem_of_mem hu, f.apply_id rfl x⟩

theorem mem_comap : x ∈ f.comap U ↔ x ∈ f.src.full ∧ f x ∈ U := Iff.rfl

theorem map_le_iff : f.map U ≤ V ↔ ∀ x ∈ U, f x ∈ V :=
  ⟨fun h _ hx => h (f.mem_map_of_mem hx), by
    intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact h _ hx⟩

theorem map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full :=
  map_le_iff.mpr fun x _ => f.apply_mem x

theorem comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

theorem map_mono (f : C.Arr) (h : U ≤ V) : f.map U ≤ f.map V :=
  map_le_iff.mpr fun _ hx => f.mem_map_of_mem (h hx)

theorem comap_mono (f : C.Arr) (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem map_le_iff_le_comap (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  rw [map_le_iff]
  exact ⟨fun h _ hx => ⟨hu hx, h _ hx⟩, fun h _ hx => (h hx).2⟩

theorem mem_ker : x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

theorem mem_im : y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

theorem ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := f.comap_le_full _

theorem im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := f.map_le_full _

theorem apply_mem_im (f : C.Arr) (x : C.El) : f x ∈ f.im :=
  mem_im.mpr ⟨_, f.src.id_mem x, f.apply_id rfl x⟩

theorem map_le_im (f : C.Arr) (U : C.Cut) : f.map U ≤ f.im :=
  map_le_iff.mpr fun x _ => f.apply_mem_im x

theorem comp_id (h : f.src = X) : f.comp X.id = f := by
  refine extA (f.comp X.id) f h.symm rfl ?_
  intro x
  exact apply_id h x

theorem id_comp (h : f.tgt = X) : X.id.comp f = f := by
  refine extA (X.id.comp f) f rfl h.symm ?_
  intro x
  exact id_apply_apply h x

theorem comp_zero (f : C.Arr) (X Y : C.Ob) : f.comp (X.zero Y) = X.zero f.tgt := by
  refine extA (f.comp (X.zero Y)) (X.zero f.tgt) rfl rfl ?_
  intro x
  change f ((X.zero Y) x) = 0
  rw [Ob.zero_apply, map_zero]

theorem zero_comp (X Y : C.Ob) (f : C.Arr) : (X.zero Y).comp f = f.src.zero Y := by
  refine extA ((X.zero Y).comp f) (f.src.zero Y) rfl rfl ?_
  intro x
  exact Ob.zero_apply X Y (f x)

theorem apply_eq_zero_of_ne (h : f.src ≠ X) (hx : x ∈ X.full) : f x = 0 := by
  rw [← apply_id (f := f) rfl x, Ob.id_apply_of_ne h hx, map_zero]

theorem comp_of_ne (h : g.src ≠ f.tgt) : g.comp f = f.src.zero g.tgt := by
  refine extA (g.comp f) (f.src.zero g.tgt) rfl rfl ?_
  intro x
  exact g.apply_eq_zero_of_ne h (f.apply_mem x)

end Arr

namespace Cut

variable {C : Sheet} {U V W : C.Cut} {X Y : C.Ob} {x y : C.El} {f : C.Arr}

theorem sum_mem {ι : Type*} (U : C.Cut) {s : Finset ι} {a : ι → C.El}
    (h : ∀ i ∈ s, a i ∈ U) : ∑ i ∈ s, a i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact U.zero_mem
  | insert i s hn ih =>
    rw [Finset.sum_insert hn]
    exact U.add_mem (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sup_inf_full_distrib (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx.1
    rw [← Ob.id_apply hx.2, map_add]
    exact add_mem_sup ⟨X.id_mem_of_mem hy, X.id_mem y⟩ ⟨X.id_mem_of_mem hz, X.id_mem z⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

theorem finset_sup_inf_full_distrib {ι : Type*} (s : Finset ι) (U : ι → C.Cut) (X : C.Ob) :
    s.sup U ⊓ X.full = s.sup (fun i => U i ⊓ X.full) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, sup_inf_full_distrib, ih]

theorem le_of_inf_full_le (h : ∀ X : C.Ob, U ⊓ X.full ≤ V) : U ≤ V := by
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  intro x hx
  rw [← hs x hx]
  exact V.sum_mem fun X _ => h X ⟨X.id_mem_of_mem hx, X.id_mem x⟩

theorem le_iff_inf_full_le :
    U ≤ V ↔ ∀ X : C.Ob, U ⊓ X.full ≤ V ⊓ X.full :=
  ⟨fun h _ => inf_le_inf_right _ h, fun h => le_of_inf_full_le fun X => (h X).trans inf_le_left⟩

theorem eq_of_inf_full_eq (h : ∀ X : C.Ob, U ⊓ X.full = V ⊓ X.full) : U = V :=
  le_antisymm (le_iff_inf_full_le.mpr fun X => (h X).le)
    (le_iff_inf_full_le.mpr fun X => (h X).ge)

theorem exists_support (U : C.Cut) :
    ∃ s : Finset C.Ob, ∀ X, X ∈ s ↔ U ⊓ X.full ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.filter fun X => U ⊓ X.full ≠ ⊥, fun X => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  by_contra hn
  apply h
  apply bot_unique
  intro x hx
  rw [← hs x hx.1]
  exact mem_bot.mpr (Finset.sum_eq_zero fun Y hY =>
    Ob.id_apply_of_ne (X := Y) (Y := X) (by rintro rfl; contradiction) hx.2)

def support (U : C.Cut) : Finset C.Ob := (exists_support U).choose

theorem mem_support : X ∈ U.support ↔ U ⊓ X.full ≠ ⊥ :=
  (exists_support U).choose_spec X

theorem not_mem_support : X ∉ U.support ↔ U ⊓ X.full = ⊥ := by
  rw [mem_support, not_ne_iff]

theorem support_mono (h : U ≤ V) : U.support ⊆ V.support := by
  intro X
  rw [mem_support, mem_support]
  exact fun hu hv => hu <| bot_unique ((inf_le_inf_right _ h).trans hv.le)

theorem support_bot : (⊥ : C.Cut).support = ∅ := by
  ext X
  rw [mem_support]
  simp

theorem support_sup [DecidableEq C.Ob] (U V : C.Cut) :
    (U ⊔ V).support = U.support ∪ V.support := by
  ext X
  rw [Finset.mem_union, mem_support, mem_support, mem_support,
      sup_inf_full_distrib, Ne, sup_eq_bot_iff, not_and_or]

theorem inf_full_ne (h : U ≤ X.full) (hne : X ≠ Y) : U ⊓ Y.full = ⊥ :=
  bot_unique ((X.full_disjoint hne) (inf_le_left.trans h) inf_le_right)

theorem support_singleton (h : U ≤ X.full) : U.support ⊆ {X} := by
  intro Y hY
  rw [Finset.mem_singleton]
  by_contra hne
  exact mem_support.mp hY (inf_full_ne h (Ne.symm hne))

theorem sup_inf_full_of_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    (s.sup fun X => U ⊓ X.full) = U := by
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => inf_le_left
  · apply le_of_inf_full_le
    intro X
    by_cases hx : X ∈ U.support
    · exact Finset.le_sup (f := fun X => U ⊓ X.full) (h hx)
    · rw [not_mem_support.mp hx]; exact bot_le

theorem sup_inf_full (U : C.Cut) :
    (U.support.sup fun X => U ⊓ X.full) = U :=
  sup_inf_full_of_subset (fun _ => id)

theorem induction_sup {P : C.Cut → Prop} (single : ∀ (X : C.Ob) U, U ≤ X.full → P U)
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) (U : C.Cut) : P U := by
  classical
  rw [← U.sup_inf_full]
  induction U.support using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact single 0 ⊥ bot_le
  | insert X s h ih =>
    rw [Finset.sup_insert]
    exact sup _ _ (single X _ inf_le_right) ih

end Cut

namespace Arr

open Cut

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g h : C.Arr} {x y : C.El}

theorem map_comp (g f : C.Arr) (U : C.Cut) :
    (g.comp f).map U = g.map (f.map U) := by
  apply Cut.ext
  intro y
  simp only [mem_map, comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

theorem comap_comp (mid : f.tgt = g.src) (U : C.Cut) :
    (g.comp f).comap U = f.comap (g.comap U) := by
  apply Cut.ext
  intro x
  rw [mem_comap, mem_comap, mem_comap, ← mid]
  exact ⟨fun h => ⟨h.1, f.apply_mem x, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem map_le_iff_inf_le_comap :
    f.map U ≤ V ↔ U ⊓ f.src.full ≤ f.comap V := by
  constructor
  · intro h x hx
    exact ⟨hx.2, h (mem_map_of_mem f hx.1)⟩
  · intro h y hy
    obtain ⟨x, hx, hx2, rfl⟩ := mem_map_src.mp hy
    exact (h (x := x) ⟨hx2, hx⟩).2

theorem map_inf_src (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (map_mono f inf_le_left)
    (map_le_iff_inf_le_comap.mpr ((map_le_iff_le_comap inf_le_right).mp le_rfl))

theorem comap_inf_tgt (f : C.Arr) (U : C.Cut) :
    f.comap (U ⊓ f.tgt.full) = f.comap U :=
  le_antisymm (comap_mono f inf_le_left)
    (fun x hx => ⟨hx.1, hx.2, f.apply_mem x⟩)

theorem im_comp (g f : C.Arr) : (g.comp f).im = g.map f.im := map_comp g f f.src.full
theorem ker_comp (mid : f.tgt = g.src) : (g.comp f).ker = f.comap g.ker := comap_comp mid ⊥

theorem map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  bot_unique ((map_le_iff_le_comap bot_le).mpr bot_le)

theorem comap_bot (f : C.Arr) : f.comap ⊥ = f.ker := rfl

theorem map_full (h : f.src = X) : f.map X.full = f.im := h ▸ rfl

theorem comap_full (h : f.tgt = X) : f.comap X.full = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx, h ▸ f.apply_mem x⟩)

theorem map_eq_bot_iff (h : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker :=
  (le_bot_iff.symm.trans (map_le_iff_le_comap h))

theorem map_ker (f : C.Arr) : f.map f.ker = ⊥ :=
  (map_eq_bot_iff f.ker_le_full).mpr le_rfl

theorem comap_im (f : C.Arr) : f.comap f.im = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx, f.apply_mem_im x⟩)

theorem ker_le_comap (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V :=
  f.comap_mono bot_le

theorem map_sup (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply eq_of_forall_ge_iff
  intro W
  rw [sup_le_iff, map_le_iff_inf_le_comap, map_le_iff_inf_le_comap,
    map_le_iff_inf_le_comap, sup_inf_full_distrib, sup_le_iff]

theorem comap_inf (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊓ V) = f.comap U ⊓ f.comap V :=
  le_antisymm (le_inf (f.comap_mono inf_le_left) (f.comap_mono inf_le_right))
    (fun _ h => ⟨h.1.1, h.1.2, h.2.2⟩)

theorem map_finset_sup {ι : Type*} (f : C.Arr) (s : Finset ι) (U : ι → C.Cut) :
    f.map (s.sup U) = s.sup (fun i => f.map (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, map_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.sup_insert]

theorem map_inf_comap (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  apply Cut.ext
  intro y
  rw [mem_map, mem_inf, mem_map_src]
  constructor
  · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
    exact ⟨⟨x, hx2.1, hx, rfl⟩, hx2.2⟩
  · rintro ⟨⟨x, hx, hx2, rfl⟩, hy⟩
    exact ⟨x, ⟨hx2, hx, hy⟩, rfl⟩

theorem map_comap (f : C.Arr) (V : C.Cut) :
    f.map (f.comap V) = f.im ⊓ V := by
  rw [← map_full (f := f) rfl, ← map_inf_comap, inf_eq_right.mpr (f.comap_le_full _)]

theorem map_comap_of_le (h : V ≤ f.im) :
    f.map (f.comap V) = V := by rw [map_comap, inf_eq_right.mpr h]

theorem comap_sup_map (f : C.Arr) (V U : C.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, h⟩ := mem_sup.mp hx.2
    obtain ⟨w, hw, hw2, rfl⟩ := mem_map_src.mp hz
    refine mem_sup.mpr ⟨x - w, ⟨Cut.sub_mem _ hx.1 hw, ?_⟩, w, ⟨hw2, hw⟩, sub_add_cancel ..⟩
    change f (x - w) ∈ V
    rw [map_sub, ← h, add_sub_cancel_right]
    exact hy
  · exact sup_le (f.comap_mono le_sup_left)
      (map_le_iff_inf_le_comap.mp le_sup_right)

theorem comap_map (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) := by
  simpa only [bot_sup_eq, comap_bot] using comap_sup_map f ⊥ U

theorem comap_map_of_le (hl : f.ker ≤ U) (hu : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  rw [comap_map, inf_eq_left.mpr hu, sup_eq_right.mpr hl]

theorem map_inf (h : f.ker ≤ V) (U : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  rw [← map_inf_comap, comap_map, sup_eq_right.mpr (le_inf h f.ker_le_full),
      ← inf_assoc, map_inf_src]

theorem comap_sup (h : V ≤ f.im) (U : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  calc
    _ = f.comap (U ⊔ f.map (f.comap V)) := by rw [map_comap_of_le h]
    _ = _ := by rw [comap_sup_map, inf_eq_left.mpr (f.comap_le_full V)]

end Arr

namespace Ob

open Cut Arr

variable {C : Sheet} {X Y : C.Ob} {U : C.Cut} {x : C.El}

theorem map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact map_le_iff.mpr fun x hx => ⟨X.id_mem_of_mem hx, X.id_mem x⟩
  · intro x hx; exact mem_map.mpr ⟨x, hx.1, id_apply hx.2⟩

theorem comap_id (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  apply Cut.ext
  intro x
  rw [Arr.mem_comap, Cut.mem_inf, src_id, and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [id_apply hx]

theorem ker_id (X : C.Ob) : X.id.ker = ⊥ := by
  show X.id.comap ⊥ = ⊥
  rw [comap_id, bot_inf_eq]

theorem im_id (X : C.Ob) : X.id.im = X.full := by
  show X.id.map X.id.src.full = X.full
  rw [map_id, src_id, inf_idem]

theorem map_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ _ => mem_bot.mpr rfl)

theorem comap_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).comap U = X.full :=
  le_antisymm (comap_le_full ..) (fun _ hx => ⟨hx, U.zero_mem⟩)

theorem ker_zero (X Y : C.Ob) : (X.zero Y).ker = X.full := comap_zero_arr ..
theorem im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ := map_zero_arr ..

end Ob

namespace Arr

open Cut

variable {C : Sheet} {X Y : C.Ob} {U : C.Cut} {f g : C.Arr} {x : C.El}

theorem eq_zero_iff_im (hf : f.On X Y) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl; exact Ob.im_zero ..
  · intro h
    refine extA f (X.zero Y) hf.src hf.tgt ?_
    intro x
    exact mem_bot.mp (h ▸ f.apply_mem_im x)

theorem eq_zero_iff_ker (hf : f.On X Y) :
    f = X.zero Y ↔ f.ker = X.full := by
  rw [eq_zero_iff_im hf]
  show f.map f.src.full = ⊥ ↔ f.ker = X.full
  rw [map_eq_bot_iff le_rfl, ← hf.src]
  exact ⟨le_antisymm f.ker_le_full, fun h => h.ge⟩

theorem comp_eq_zero_iff (mid : f.tgt = g.src) :
    g.comp f = f.src.zero g.tgt ↔ f.im ≤ g.ker := by
  rw [eq_zero_iff_im (f := g.comp f) (X := f.src) (Y := g.tgt) ⟨rfl, rfl⟩, im_comp]
  exact map_eq_bot_iff (by rw [← mid]; exact f.im_le_full)

end Arr

end Conjectures.Bsd.SeedC03.Sheet
