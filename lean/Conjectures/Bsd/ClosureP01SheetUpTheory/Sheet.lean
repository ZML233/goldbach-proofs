import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext

noncomputable section

section P01Basic

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Cut

@[simp] theorem mem_sg : x ∈ U.sg ↔ x ∈ U := Iff.rfl

theorem le_def : U ≤ V ↔ ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V := Iff.rfl

theorem mem_of_le (h : U ≤ V) (hx : x ∈ U) : x ∈ V := h hx

theorem ext (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (AddSubgroup.ext h)

@[simp] theorem zero_mem (U : C.Cut) : (0:C.El) ∈ U := U.sg.zero_mem

theorem add_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := U.sg.add_mem hx hy

theorem neg_mem (U : C.Cut) (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx

theorem sub_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := U.sg.sub_mem hx hy

@[simp] theorem neg_mem_iff : -x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa only [neg_neg] using U.neg_mem h, U.neg_mem⟩

@[simp] theorem mem_bot : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

@[simp] theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_sup : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_sup_left (hx : x ∈ U) : x ∈ U ⊔ V := mem_of_le le_sup_left hx

theorem mem_sup_right (hx : x ∈ V) : x ∈ U ⊔ V := mem_of_le le_sup_right hx

theorem add_mem_sup (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ U ⊔ V :=
  mem_sup.mpr ⟨_, hx, _, hy, rfl⟩

end Cut

namespace Arr

@[simp] theorem on_iff : ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem on_self (f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f f.src f.tgt) := ⟨rfl, rfl⟩

@[simp] theorem par_iff : f.Par g ↔ f.src = g.src ∧ f.tgt = g.tgt := on_iff

theorem On.par (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Y)) : f.Par g :=
  ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩

theorem Par.refl (f : C.Arr) : f.Par f := f.on_self
theorem Par.symm (h : f.Par g) : g.Par f := ⟨h.src.symm, h.tgt.symm⟩
theorem Par.trans (h₁ : f.Par g) (h₂ : g.Par h) : f.Par h :=
  ⟨h₁.src.trans h₂.src, h₁.tgt.trans h₂.tgt⟩

theorem ext (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  have eq : f.run = g.run := AddMonoidHom.ext he
  cases f; cases g
  cases src; cases tgt; cases eq; rfl

theorem congr_apply (h : f = g) (x : C.El) : f x = g x := h ▸ rfl

theorem apply_mem (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full := C.tgt_rule f.good x

theorem On.apply_mem (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (x : C.El) : f x ∈ Y.full := h.tgt ▸ f.apply_mem x

theorem ext_mem (par : f.Par g)
    (he : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply ext par.src par.tgt
  intro x
  rw [← C.src_rule f.good x, he _ (C.pr_mem _ _), par.src, C.src_rule g.good x]

theorem On.ext (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Y))
    (he : ∀ x ∈ X.full, f x = g x) : f = g := by
  apply ext_mem (hf.par hg)
  rwa [hf.src]

end Arr

namespace Ob

@[simp] theorem full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

@[simp] theorem src_id (X : C.Ob) : X.id.src = X := rfl
@[simp] theorem tgt_id (X : C.Ob) : X.id.tgt = X := rfl
@[simp] theorem src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] theorem tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
@[simp] theorem zero_apply (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

theorem id_mem (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem x

theorem id_apply (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

theorem id_apply_iff : X.id x = x ↔ x ∈ X.full :=
  ⟨fun e => e ▸ X.id_mem x, id_apply⟩

theorem id_mem_of_mem (X : C.Ob) (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

theorem id_apply_of_ne (h : X ≠ Y) (hx : x ∈ Y.full) : X.id x = 0 :=
  C.pr_ne h hx

theorem full_disjoint (h : X ≠ Y) : Disjoint X.full Y.full := by
  intro T hX hY x hx
  rw [← id_apply (hX hx), id_apply_of_ne h (hY hx)]
  exact Cut.zero_mem _

end Ob

namespace Arr

@[simp] theorem src_comp (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).src = f.src := rfl
@[simp] theorem tgt_comp (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).tgt = g.tgt := rfl
@[simp] theorem comp_apply (g f : C.Arr) (x : C.El) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) x = g (f x) := rfl

theorem comp_assoc (h g f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g)) f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) := rfl

theorem On.comp (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y Z)) (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) X Z) :=
  ⟨hf.src, hg.tgt⟩

@[simp] theorem apply_id (h : f.src = X) (x : C.El) : f (X.id x) = f x :=
  h ▸ C.src_rule f.good x

@[simp] theorem id_apply_apply (h : f.tgt = X) (x : C.El) : X.id (f x) = f x :=
  h ▸ Ob.id_apply (f.apply_mem x)

@[simp] theorem comp_id (h : f.src = X) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f X.id) = f := ext h.symm rfl (apply_id h)
@[simp] theorem id_comp (h : f.tgt = X) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp X.id f) = f := ext rfl h.symm (id_apply_apply h)

@[simp] theorem comp_zero (f : C.Arr) (X Y : C.Ob) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.zero Y)) = X.zero f.tgt :=
  ext rfl rfl fun _ => map_zero f.run

@[simp] theorem zero_comp (X Y : C.Ob) (f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.zero Y) f) = f.src.zero Y :=
  ext rfl rfl fun _ => rfl

theorem apply_eq_zero_of_ne (h : f.src ≠ X) (hx : x ∈ X.full) : f x = 0 := by
  rw [← apply_id (f := f) rfl x, Ob.id_apply_of_ne h hx, map_zero]

theorem comp_of_ne (h : g.src ≠ f.tgt) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.zero g.tgt :=
  ext rfl rfl fun x => g.apply_eq_zero_of_ne h (f.apply_mem x)

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Basic

section P01Arr

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

@[simp] theorem src_neg (f : C.Arr) : (-f).src = f.src := rfl
@[simp] theorem tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
@[simp] theorem src_add (f g : C.Arr) : (f + g).src = f.src := rfl
@[simp] theorem tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
@[simp] theorem src_sub (f g : C.Arr) : (f - g).src = f.src := rfl
@[simp] theorem tgt_sub (f g : C.Arr) : (f - g).tgt = f.tgt := rfl

@[simp] theorem neg_apply (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl

@[simp] theorem add_apply (p : f.Par g) (x : C.El) :
    (f + g) x = f x + g x := by
  change f x + f.tgt.id (g (f.src.id x)) = _
  rw [apply_id p.symm.src, id_apply_apply p.symm.tgt]

@[simp] theorem sub_apply (p : f.Par g) (x : C.El) :
    (f - g) x = f x - g x := by
  change (f + -g) x = _
  rw [add_apply (show f.Par (-g) from p), neg_apply, sub_eq_add_neg]

theorem On.neg (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (-f) X Y) := ⟨hf.src,hf.tgt⟩

theorem add_comm_of (p : f.Par g) : f + g = g + f :=
  ext p.src p.tgt fun x => by rw [add_apply p, add_apply p.symm, add_comm]

theorem add_assoc_of (p : f.Par g) (q : g.Par h) :
    f + g + h = f + (g + h) :=
  ext rfl rfl fun x => by
    simp [p.src,p.tgt,q.src,q.tgt,add_assoc]

theorem add_zero_arr (f : C.Arr) (X Y : C.Ob) : f + X.zero Y = f := by
  refine ext rfl rfl fun x => ?_
  change f x + f.tgt.id ((X.zero Y) _) = _
  simp

theorem add_neg_arr (f : C.Arr) : f + -f = f.src.zero f.tgt :=
  ext rfl rfl fun _ => by simp

@[simp] theorem neg_comp (f g : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (-f) g) = -((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) := rfl

@[simp] theorem comp_neg (f g : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (-g)) = -((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) :=
  ext rfl rfl fun x => map_neg f.run (g x)

theorem comp_add (h : C.Arr) (p : f.Par g) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h (f + g)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h f) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g) := by
  refine ext rfl rfl fun x => ?_
  simp [p.src,p.tgt]

theorem add_comp (p : f.Par g) (h : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f + g) h) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g h) := by
  refine ext rfl rfl fun x => ?_
  simp [p.src,p.tgt]

theorem mem_map :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

theorem mem_map_of_mem (f : C.Arr) (hx : x ∈ U) :
    f x ∈ f.map U := mem_map.mpr ⟨x,hx,rfl⟩

theorem mem_map' :
    y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [mem_map]
  refine ⟨?_, by rintro ⟨x,_,hu,e⟩; exact ⟨x,hu,e⟩⟩
  rintro ⟨x,hu,rfl⟩
  exact ⟨_, f.src.id_mem x, f.src.id_mem_of_mem hu, f.apply_id rfl _⟩

theorem mem_comap :
    x ∈ f.comap U ↔ x ∈ f.src.full ∧ f x ∈ U := Iff.rfl

theorem map_le_iff :
    f.map U ≤ V ↔ ∀ x ∈ U, f x ∈ V :=
  ⟨fun h _ hx => h (f.mem_map_of_mem hx), by
   intro h y hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy; exact h _ hx⟩

theorem map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full :=
  map_le_iff.mpr fun x _ => f.apply_mem x

theorem comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

theorem map_mono (f : C.Arr) (h : U ≤ V) : f.map U ≤ f.map V :=
  map_le_iff.mpr fun _ hx => f.mem_map_of_mem (h hx)

theorem comap_mono (f : C.Arr) (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1,h hx.2⟩

theorem map_le_iff_le_comap (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  rw [map_le_iff]
  exact ⟨fun h _ hx => ⟨hu hx,h _ hx⟩, fun h _ hx => (h hx).2⟩

theorem mem_ker :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

theorem mem_im :
    y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

theorem ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := f.comap_le_full _
theorem im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := f.map_le_full _

theorem apply_mem_im (f : C.Arr) (x : C.El) : f x ∈ f.im :=
  mem_im.mpr ⟨_, f.src.id_mem x, f.apply_id rfl _⟩

theorem map_le_im (f : C.Arr) (U : C.Cut) : f.map U ≤ f.im :=
  map_le_iff.mpr fun x _ => f.apply_mem_im x

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Arr

section P01Cut

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {x y z : C.El}

namespace Cut

instance : IsModularLattice C.Cut where
  sup_inf_le_assoc_of_le := by
    intro U V W h x hx
    obtain ⟨hx, hxW⟩ := mem_inf.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    refine add_mem_sup hy ⟨hz, ?_⟩
    simpa using W.sub_mem hxW (h hy)

theorem sum_mem {ι : Type*} (U : C.Cut) {s : Finset ι} {a : ι → C.El}
    (h : ∀ i ∈ s, a i ∈ U) : ∑ i ∈ s, a i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact U.zero_mem
  | @insert i s hn ih =>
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

@[simp] theorem support_bot : (⊥ : C.Cut).support = ∅ := by
  ext X; simp [mem_support]

@[simp] theorem support_sup [DecidableEq C.Ob] (U V : C.Cut) :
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

section

variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (f : C.Ob → C.Cut → L)

def extend (U : C.Cut) : L :=
  U.support.sup fun X => f X (U ⊓ X.full)

@[simp] theorem extend_bot : extend f ⊥ = ⊥ := by rw [extend, support_bot, Finset.sup_empty]

variable (h : ∀ X, f X ⊥ = ⊥)
include h

theorem extend_le {l : L} :
    extend f U ≤ l ↔ ∀ X, f X (U ⊓ X.full) ≤ l := by
  rw [extend, Finset.sup_le_iff]
  refine ⟨fun h' X => ?_, fun h' X _ => h' X⟩
  by_cases hx : X ∈ U.support
  · exact h' X hx
  rw [not_mem_support.mp hx, h]; exact bot_le

theorem extend_single (hu : U ≤ X.full) :
    extend f U = f X U := by
  apply le_antisymm
  · rw [extend_le f h]
    intro Y
    by_cases he : X = Y
    · subst Y; rw [inf_of_le_left hu]
    · rw [inf_full_ne hu he, h]; exact bot_le
  · simpa only [inf_of_le_left hu] using (extend_le f h (U := U)).mp le_rfl X

theorem extend_sup
    (hm : ∀ (X : C.Ob) U V, U ≤ X.full → V ≤ X.full →
      f X (U ⊔ V) = f X U ⊔ f X V)
    (U V : C.Cut) : extend f (U ⊔ V) = extend f U ⊔ extend f V := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff, extend_le f h, extend_le f h, extend_le f h, ← forall_and]
  apply forall_congr'
  intro X
  rw [sup_inf_full_distrib, hm _ _ _ inf_le_right inf_le_right, sup_le_iff]

end
end Cut
end Conjectures.Bsd.SeedC03.Sheet

end P01Cut

section P01Image

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

theorem map_comp (g f : C.Arr) (U : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).map U = g.map (f.map U) := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro y
  simp only [mem_map,comp_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact ⟨x,hx,rfl⟩

theorem comap_comp (mid : f.tgt = g.src) (U : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).comap U = f.comap (g.comap U) := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro x
  rw [mem_comap, mem_comap, mem_comap, ← mid]
  exact ⟨fun h => ⟨h.1, f.apply_mem x, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem map_le_iff_inf_le_comap :
    f.map U ≤ V ↔ U ⊓ f.src.full ≤ f.comap V := by
  constructor
  · intro h x hx
    exact ⟨hx.2,h (mem_map_of_mem f hx.1)⟩
  · intro h y hy
    obtain ⟨x,hx,hx',rfl⟩ := mem_map'.mp hy
    exact (h (x := x) ⟨hx',hx⟩).2

theorem map_inf_src (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (map_mono f inf_le_left)
    (map_le_iff_inf_le_comap.mpr ((map_le_iff_le_comap inf_le_right).mp le_rfl))

theorem comap_inf_tgt (f : C.Arr) (U : C.Cut) :
    f.comap (U ⊓ f.tgt.full) = f.comap U :=
  le_antisymm (comap_mono f inf_le_left)
    (fun x hx => ⟨hx.1,hx.2,f.apply_mem x⟩)

theorem im_comp (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).im = g.map f.im := map_comp ..
theorem ker_comp (mid : f.tgt = g.src) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).ker = f.comap g.ker :=
  comap_comp mid ⊥

@[simp] theorem map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  bot_unique ((map_le_iff_le_comap bot_le).mpr bot_le)

@[simp] theorem comap_bot (f : C.Arr) : f.comap ⊥ = f.ker := rfl

@[simp] theorem map_full (h : f.src = X) : f.map X.full = f.im := h ▸ rfl

@[simp] theorem comap_full (h : f.tgt = X) : f.comap X.full = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx,h ▸ f.apply_mem x⟩)

theorem map_eq_bot_iff (h : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker :=
  (le_bot_iff.symm.trans (map_le_iff_le_comap h))

@[simp] theorem map_ker (f : C.Arr) : f.map f.ker = ⊥ :=
  (map_eq_bot_iff f.ker_le_full).mpr le_rfl

@[simp] theorem comap_im (f : C.Arr) : f.comap f.im = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx,f.apply_mem_im x⟩)

theorem ker_le_comap (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V :=
  f.comap_mono bot_le

theorem map_sup (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply eq_of_forall_ge_iff; intro W
  rw [sup_le_iff, map_le_iff_inf_le_comap, map_le_iff_inf_le_comap,
    map_le_iff_inf_le_comap, sup_inf_full_distrib, sup_le_iff]

theorem comap_inf (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊓ V) = f.comap U ⊓ f.comap V :=
  le_antisymm (le_inf (f.comap_mono inf_le_left) (f.comap_mono inf_le_right))
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩)

theorem map_finset_sup {ι : Type*} (f : C.Arr) (s : Finset ι) (U : ι → C.Cut) :
    f.map (s.sup U) = s.sup (fun i => f.map (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.sup_insert]

theorem map_inf_comap (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro y
  rw [mem_map,mem_inf,mem_map']
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,hx'.1,hx,rfl⟩,hx'.2⟩
  · rintro ⟨⟨x,hx,hx',rfl⟩,hy⟩
    exact ⟨x,⟨hx',hx,hy⟩,rfl⟩

theorem map_comap (f : C.Arr) (V : C.Cut) :
    f.map (f.comap V) = f.im ⊓ V := by
  rw [← map_full (f := f) rfl, ← map_inf_comap, inf_eq_right.mpr (f.comap_le_full _)]

theorem map_comap_of_le (h : V ≤ f.im) :
    f.map (f.comap V) = V := by rw [map_comap, inf_eq_right.mpr h]

theorem comap_sup_map (f : C.Arr) (V U : C.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,z,hz,h⟩ := mem_sup.mp hx.2
    obtain ⟨w,hw,hw',rfl⟩ := mem_map'.mp hz
    refine mem_sup.mpr ⟨x - w, ⟨Cut.sub_mem _ hx.1 hw, ?_⟩, w, ⟨hw',hw⟩, sub_add_cancel ..⟩
    change f (x - w) ∈ V
    rw [map_sub, ← h, add_sub_cancel_right]
    exact hy
  · exact sup_le (f.comap_mono le_sup_left)
      (map_le_iff_inf_le_comap.mp le_sup_right)

theorem comap_map (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) :=
  by simpa only [bot_sup_eq,comap_bot] using comap_sup_map f ⊥ U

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

theorem map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact map_le_iff.mpr fun x hx => ⟨X.id_mem_of_mem hx,X.id_mem x⟩
  · intro x hx; exact mem_map.mpr ⟨x,hx.1,id_apply hx.2⟩

theorem comap_id (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro x
  rw [mem_comap,mem_inf,src_id,and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [id_apply hx]

@[simp] theorem ker_id (X : C.Ob) : X.id.ker = ⊥ := by
  rw [ker, comap_id, bot_inf_eq]

@[simp] theorem im_id (X : C.Ob) : X.id.im = X.full := by
  rw [im,map_id,src_id,inf_idem]

@[simp] theorem map_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ _ => mem_bot.mpr rfl)

@[simp] theorem comap_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).comap U = X.full :=
  le_antisymm (comap_le_full ..) (fun _ hx => ⟨hx,U.zero_mem⟩)

@[simp] theorem ker_zero (X Y : C.Ob) : (X.zero Y).ker = X.full := comap_zero_arr ..
@[simp] theorem im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ := map_zero_arr ..

end Ob

namespace Arr
open Cut

theorem eq_zero_iff_im (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl; exact Ob.im_zero ..
  · intro h
    exact ext hf.src hf.tgt fun x => mem_bot.mp (h ▸ f.apply_mem_im x)

theorem eq_zero_iff_ker (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    f = X.zero Y ↔ f.ker = X.full := by
  rw [eq_zero_iff_im hf, im, map_eq_bot_iff le_rfl, ← hf.src]
  exact ⟨le_antisymm f.ker_le_full, fun h => h.ge⟩

theorem comp_eq_zero_iff (mid : f.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.zero g.tgt ↔ f.im ≤ g.ker := by
  rw [eq_zero_iff_im (by exact ⟨rfl,rfl⟩), im_comp,
      map_eq_bot_iff (by rw [← mid]; exact f.im_le_full)]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Image

section P01Cancel

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

theorem mono_iff :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => mem_bot.mp (mem_of_le (le_of_eq h) (mem_ker.mpr ⟨hx,e⟩)),
   fun h => bot_unique fun _ hx => mem_bot.mpr (h hx.1 hx.2)⟩

theorem Mono.inj (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp <| mono_iff.mp m (Cut.sub_mem _ hx hy) (by rw [map_sub,e,sub_self])

theorem Mono.inj_iff (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full) :
    f x = f y ↔ x = y :=
  ⟨m.inj hx hy, congrArg f.run⟩

theorem Mono.ker (m : f.Mono) : f.ker = ⊥ := m

theorem epi_iff :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => mem_im.mp (mem_of_le (ge_of_eq e) hy),
   fun h => le_antisymm f.im_le_full (fun _ hy => mem_im.mpr (h hy))⟩

theorem Epi.surj (e : f.Epi) (hy : y ∈ f.tgt.full) : ∃ x ∈ f.src.full, f x = y :=
  epi_iff.mp e hy

theorem Epi.im (e : f.Epi) : f.im = f.tgt.full := e

theorem Iso.mono (i : f.Iso) : f.Mono := i.1
theorem Iso.epi (i : f.Iso) : f.Epi := i.2

theorem Mono.cancel (m : h.Mono)
    (mf : f.tgt = h.src) (mg : g.tgt = h.src)
    (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g)) : f = g :=
  ext (by simpa only [src_comp] using congrArg Arr.src e) (mf.trans mg.symm)
    (fun x => m.inj (mf ▸ f.apply_mem x) (mg ▸ g.apply_mem x) (congr_apply e x))

theorem Epi.cancel (epi : h.Epi)
    (mf : h.tgt = f.src) (mg : h.tgt = g.src)
    (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g h)) : f = g := by
  apply ext_mem ⟨mf.symm.trans mg, by simpa only [tgt_comp] using congrArg Arr.tgt e⟩
  rw [← mf]
  intro y hy; obtain ⟨x,_,rfl⟩ := epi.surj hy
  exact congr_apply e x

theorem Mono.cancel_iff (m : h.Mono) (mf : f.tgt = h.src) (mg : g.tgt = h.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g) ↔ f = g := ⟨m.cancel mf mg, by rintro rfl; rfl⟩

theorem Epi.cancel_iff (epi : h.Epi) (mf : h.tgt = f.src) (mg : h.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g h) ↔ f = g := ⟨epi.cancel mf mg, by rintro rfl; rfl⟩

theorem ker_le_ker_comp (g f : C.Arr) : f.ker ≤ ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).ker := by
  intro x hx
  obtain ⟨hx,e⟩ := mem_ker.mp hx
  exact mem_ker.mpr ⟨hx, by simp [e]⟩

theorem im_comp_le_im (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).im ≤ g.im := by
  rw [im_comp]; exact map_le_im ..

theorem Mono.of_comp (m : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Mono) : f.Mono :=
  bot_unique ((ker_le_ker_comp g f).trans m.ker.le)

theorem Epi.of_comp (e : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Epi) : g.Epi :=
  le_antisymm g.im_le_full (e.im.ge.trans (im_comp_le_im g f))

theorem Mono.ker_comp (m : g.Mono) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).ker = f.ker := by
  rw [Arr.ker_comp mid,m.ker,comap_bot]

theorem Epi.im_comp (e : f.Epi) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).im = g.im := by
  rw [Arr.im_comp,e.im,mid,map_full rfl]

theorem Mono.comp (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Mono := (mg.ker_comp mid).trans mf

theorem Epi.comp (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Epi := (ef.im_comp mid).trans eg

theorem Iso.comp (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Iso :=
  ⟨ig.mono.comp i.mono mid,ig.epi.comp i.epi mid⟩

theorem Mono.comap_map (m : f.Mono) (h : U ≤ f.src.full) :
    f.comap (f.map U) = U := comap_map_of_le (m.ker.le.trans bot_le) h

theorem Epi.map_comap (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.map (f.comap U) = U := map_comap_of_le (h.trans e.im.ge)

theorem Mono.map_le_map_iff (m : f.Mono) (h : U ≤ f.src.full) :
    f.map U ≤ f.map V ↔ U ≤ V := by
  rw [map_le_iff_le_comap h, Arr.comap_map, m.ker, bot_sup_eq, le_inf_iff, and_iff_left h]

theorem Epi.comap_le_comap_iff (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.comap U ≤ f.comap V ↔ U ≤ V := by
  rw [← map_le_iff_le_comap (comap_le_full ..), e.map_comap h]

theorem Mono.map_inj (m : f.Mono) (hu : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    f.map U = f.map V ↔ U = V := by
  rw [le_antisymm_iff, m.map_le_map_iff hu, m.map_le_map_iff hv, ← le_antisymm_iff]

theorem Epi.comap_inj (e : f.Epi) (hu : U ≤ f.tgt.full) (hv : V ≤ f.tgt.full) :
    f.comap U = f.comap V ↔ U = V := by
  rw [le_antisymm_iff,e.comap_le_comap_iff hu,e.comap_le_comap_iff hv,← le_antisymm_iff]

theorem Mono.map_inf (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V :=
  Arr.map_inf (m.ker.le.trans bot_le) U

theorem Epi.comap_sup (e : f.Epi) (U V : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  rw [← comap_inf_tgt, sup_inf_full_distrib,
      Arr.comap_sup (by rw [e.im]; exact inf_le_right), comap_inf_tgt, comap_inf_tgt]

theorem Mono.apply_mem_map_iff (m : f.Mono) (hx : x ∈ f.src.full) :
    f x ∈ f.map U ↔ x ∈ U := by
  have hc := (mem_comap (x := x) (f := f) (U := f.map U))
  rw [Arr.comap_map, m.ker, bot_sup_eq, mem_inf, and_iff_left hx, and_iff_right hx] at hc
  exact hc.symm

end Arr

namespace Ob

@[simp] theorem mono_id (X : C.Ob) : X.id.Mono := ker_id X
@[simp] theorem epi_id (X : C.Ob) : X.id.Epi := im_id X
@[simp] theorem iso_id (X : C.Ob) : X.id.Iso := ⟨X.mono_id,X.epi_id⟩

end Ob

namespace Arr

theorem mono_of_left_inv (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.id) : f.Mono :=
  Mono.of_comp (g := g) (by rw [e]; exact Ob.mono_id _)

theorem epi_of_right_inv (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g) = f.tgt.id) : f.Epi :=
  Epi.of_comp (f := g) (by rw [e]; exact Ob.epi_id _)

end Arr

namespace Exact
open Arr

theorem comp (p : Exact f g) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.zero g.tgt :=
  (comp_eq_zero_iff p.mid).mpr p.eq.le

theorem apply_apply (p : Exact f g) (x : C.El) : g (f x) = 0 :=
  congr_apply p.comp x

theorem lift (p : Exact f g) (hy : y ∈ g.src.full) (h : g y = 0) :
    ∃ x ∈ f.src.full, f x = y :=
  mem_im.mp (p.eq.symm ▸ mem_ker.mpr ⟨hy,h⟩)

theorem of_el (mid : f.tgt = g.src)
    (zero : ∀ x ∈ f.src.full, g (f x) = 0)
    (lift : ∀ y ∈ g.src.full, g y = 0 → ∃ x ∈ f.src.full, f x = y) :
    Exact f g := by
  refine ⟨mid, Cut.ext fun y => ?_⟩
  rw [mem_im,mem_ker]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨mid ▸ f.apply_mem _, zero _ hx⟩,
         fun h => lift _ h.1 h.2⟩

theorem pre (p : Exact f g) (epi : h.Epi) (mid : h.tgt = f.src) : Exact ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h)) g :=
  ⟨p.mid, (epi.im_comp mid).trans p.eq⟩

theorem post (p : Exact f g) (mono : h.Mono) (mid : g.tgt = h.src) : Exact f ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g)) :=
  ⟨p.mid, p.eq.trans (mono.ker_comp mid).symm⟩

end Exact
end Conjectures.Bsd.SeedC03.Sheet

end P01Cancel

section P01Plus

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

@[simp] theorem src_fst (X Y : C.Ob) : (X.fst Y).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl
@[simp] theorem tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] theorem src_snd (X Y : C.Ob) : (X.snd Y).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl
@[simp] theorem tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] theorem src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] theorem tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl
@[simp] theorem src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] theorem tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl

variable (X Y)

theorem fst_mem (z : C.El) : X.fst Y z ∈ X.full := (X.fst Y).apply_mem _
theorem snd_mem (z : C.El) : X.snd Y z ∈ Y.full := (X.snd Y).apply_mem _

def zip (x y : C.El) : C.El := X.inl Y x + X.inr Y y

@[simp] theorem zip_mem (x y : C.El) : X.zip Y x y ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full :=
  Cut.add_mem _ ((X.inl Y).apply_mem _) ((X.inr Y).apply_mem _)

@[simp] theorem fst_zip (x y : C.El) : X.fst Y (X.zip Y x y) = X.id x := C.fst_pair _ _ _ _
@[simp] theorem snd_zip (x y : C.El) : X.snd Y (X.zip Y x y) = Y.id y := C.snd_pair _ _ _ _

@[simp] theorem zip_fst_snd (z : C.El) :
    X.zip Y (X.fst Y z) (X.snd Y z) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id z := C.pair_fst_snd _ _ _

@[simp] theorem zip_zero_right (x : C.El) : X.zip Y x 0 = X.inl Y x := by simp [zip]
@[simp] theorem zip_zero_left (y : C.El) : X.zip Y 0 y = X.inr Y y := by simp [zip]

theorem zip_zero_zero : X.zip Y 0 0 = 0 := by simp

@[simp] theorem id_zip (x y : C.El) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id (X.zip Y x y) = X.zip Y x y :=
  id_apply (zip_mem ..)

@[simp] theorem zip_id_left (x y : C.El) : X.zip Y (X.id x) y = X.zip Y x y := by
  rw [zip, apply_id (src_inl X Y)]; rfl
@[simp] theorem zip_id_right (x y : C.El) : X.zip Y x (Y.id y) = X.zip Y x y := by
  rw [zip, apply_id (src_inr X Y)]; rfl

theorem zip_add (x x' y y' : C.El) :
    X.zip Y (x+x') (y+y') = X.zip Y x y + X.zip Y x' y' := by
  simp only [zip, map_add]
  exact add_add_add_comm ..

theorem zip_neg (x y : C.El) : X.zip Y (-x) (-y) = -X.zip Y x y := by
  rw [zip, zip, map_neg, map_neg, neg_add]

theorem zip_sub (x x' y y' : C.El) :
    X.zip Y (x-x') (y-y') = X.zip Y x y - X.zip Y x' y' := by
  simp only [sub_eq_add_neg, zip_add, zip_neg]

@[simp] theorem fst_inl_apply (x : C.El) :
    X.fst Y (X.inl Y x) = X.id x := by
  rw [← zip_zero_right, fst_zip]

@[simp] theorem fst_inl : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) (X.inl Y)) = X.id :=
  Arr.ext rfl rfl (fst_inl_apply X Y)

@[simp] theorem fst_inr_apply (x : C.El) :
    X.fst Y (X.inr Y x) = 0 := by
  rw [← zip_zero_left, fst_zip, map_zero]

@[simp] theorem fst_inr : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) (X.inr Y)) = Y.zero X :=
  Arr.ext rfl rfl (fst_inr_apply X Y)

@[simp] theorem snd_inl_apply (x : C.El) :
    X.snd Y (X.inl Y x) = 0 := by
  rw [← zip_zero_right, snd_zip, map_zero]

@[simp] theorem snd_inl : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) (X.inl Y)) = X.zero Y :=
  Arr.ext rfl rfl (snd_inl_apply X Y)

@[simp] theorem snd_inr_apply (x : C.El) :
    X.snd Y (X.inr Y x) = Y.id x := by
  rw [← zip_zero_left, snd_zip]

@[simp] theorem snd_inr : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) (X.inr Y)) = Y.id :=
  Arr.ext rfl rfl (snd_inr_apply X Y)

variable {X Y}

theorem unzip (hz : z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
  rw [zip_fst_snd, id_apply hz]

theorem exists_zip (hz : z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_, fst_mem .., _, snd_mem .., unzip hz⟩

theorem plus_ext (hx : x ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) (hy : y ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (h : X.fst Y x = X.fst Y y) (k : X.snd Y x = X.snd Y y) : x = y :=
  (unzip hx).symm.trans ((congrArg₂ _ h k).trans (unzip hy))

theorem zip_eq_iff (hx : x ∈ X.full) (hy : y ∈ Y.full)
    (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa only [fst_zip, id_apply hx, id_apply hx'] using congrArg (X.fst Y).run h
    · simpa only [snd_zip, id_apply hy, id_apply hy'] using congrArg (X.snd Y).run h
  · rintro ⟨rfl, rfl⟩; rfl

end Ob

namespace Arr

@[simp] theorem src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem tgt_pair (f g : C.Arr) : (f.pair g).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.tgt g.tgt) := rfl
@[simp] theorem src_copair (f g : C.Arr) : (f.copair g).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src g.src) := rfl
@[simp] theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] theorem src_plus (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src g.src) := rfl
@[simp] theorem tgt_plus (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.tgt g.tgt) := rfl

theorem On.pair (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Z)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f.pair g) X (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Y Z)) := ⟨hf.src, by rw [tgt_pair, hf.tgt, hg.tgt]⟩

theorem On.copair (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y Z)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f.copair g) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) Z) := ⟨by simp [hf.src, hg.src], hf.tgt⟩

theorem On.plus {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Z W)) := by simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem pair_apply' (f g : C.Arr) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g (f.src.id x)) := by
  unfold zip
  exact congrArg (_ + ·) (id_apply_apply (f := f.tgt.inr g.tgt) rfl _)

theorem pair_apply (h : f.src = g.src) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g x) := by
  rw [pair_apply', apply_id h.symm]

theorem On.pair_apply (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Z)) (x : C.El) :
    f.pair g x = Y.zip Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t)) (apply_id (f := f.src.snd g.src) rfl z)

theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', id_apply_apply h.symm]

@[simp] theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem plus_apply (f g : C.Arr) (z : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) z = f.tgt.zip g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) :=
  pair_apply (f := (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src))) (g := (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src))) rfl _

@[simp] theorem plus_zip (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.zip Y x y) = f.tgt.zip g.tgt (f x) (g y) := by
  rw [plus_apply, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem On.plus_zip {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) (x y : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.zip Y x y) = Z.zip W (f x) (g y) := by
  rw [Arr.plus_zip hf.src hg.src, hf.tgt, hg.tgt]

@[simp] theorem fst_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (f.pair g x) = f x := by
  subst X Y
  simp [pair_apply']

@[simp] theorem fst_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) (f.pair g)) = f :=
  Arr.ext rfl hf.symm (fst_comp_pair_apply hf hg)

@[simp] theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [copair_apply']

@[simp] theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) (X.inl Y)) = f :=
  Arr.ext hf.symm rfl (copair_inl_apply hf hg)

@[simp] theorem fst_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) x) = f (f.src.fst g.src x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem fst_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src)) :=
  Arr.ext rfl hf.symm (fst_plus_apply hf hg)

@[simp] theorem plus_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inl Y x) = f.tgt.inl g.tgt (f x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem plus_inl (hf : f.src = X) (hg : g.src = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inl Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl g.tgt) f) :=
  Arr.ext hf.symm rfl (plus_inl_apply hf hg)

@[simp] theorem snd_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (x : C.El) :
    X.snd Y (f.pair g x) = g x := by
  subst X Y
  simp [pair_apply h]

@[simp] theorem snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) (f.pair g)) = g :=
  Arr.ext h hg.symm (snd_comp_pair_apply hf hg h)

@[simp] theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [copair_apply h]

@[simp] theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) (X.inr Y)) = g :=
  Arr.ext hg.symm h (copair_inr_apply hf hg h)

@[simp] theorem snd_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.snd Y (((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) x) = g (f.src.snd g.src x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem snd_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src)) :=
  Arr.ext rfl hg.symm (snd_plus_apply hf hg)

@[simp] theorem plus_inr_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inr Y x) = f.tgt.inr g.tgt (g x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem plus_inr (hf : f.src = X) (hg : g.src = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inr Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inr g.tgt) g) :=
  Arr.ext hg.symm rfl (plus_inr_apply hf hg)

@[simp] theorem pair_fst_snd_id (X Y : C.Ob) : (X.fst Y).pair (X.snd Y) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [pair_apply, tgt_fst, tgt_snd, zip_fst_snd]
  rfl

@[simp] theorem copair_inl_inr (X Y : C.Ob) : (X.inl Y).copair (X.inr Y) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [copair_apply]
  · exact zip_fst_snd ..
  · rfl

theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.inl Y) (X.fst Y)) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.inr Y) (X.snd Y)) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id :=
  pair_fst_snd_id X Y

@[simp] theorem id_plus_id (X Y : C.Ob) : (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X.id Y.id) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  simp [plus_apply]

theorem pair_comp (h : f.src = g.src) (a : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.pair g) a) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g a)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply h, pair_apply] <;> rfl

theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp a (f.copair g)) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a f)).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a g)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply h, copair_apply, map_add] <;> rfl

@[simp] theorem plus_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (a.pair b)) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply', pair_apply', plus_zip ha.symm hb.symm]
  rfl

@[simp] theorem copair_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b))) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', copair_apply',
    fst_plus_apply ha hb, snd_plus_apply ha hb]
  rfl

@[simp] theorem plus_comp_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b))) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, plus_apply ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)), plus_apply a, plus_zip ha.symm hb.symm]
  rfl

theorem copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) (a.pair b)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', pair_apply', ha, hb, fst_zip, snd_zip,
    apply_id rfl, apply_id rfl]
  rfl

@[simp] theorem pair_eta (h : f.tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) f)).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) f)) = f := by
  rw [← pair_comp, pair_fst_snd_id, id_comp h]
  rfl

@[simp] theorem copair_eta (h : f.src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inl Y))).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inr Y))) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id h]
  rfl

theorem tgt_plus_ext (hf : f.tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) (hg : g.tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y))
    (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) g)) (k : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) g)) : f = g :=
  (pair_eta hf).symm.trans ((congrArg₂ _ h k).trans (pair_eta hg))

theorem src_plus_ext (hf : f.src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) (hg : g.src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y))
    (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inl Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (X.inl Y))) (k : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inr Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (X.inr Y))) : f = g :=
  (copair_eta hf).symm.trans ((congrArg₂ _ h k).trans (copair_eta hg))

theorem plus_eq_pair (f g : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src))).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src))) := rfl

theorem plus_eq_copair (f g : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl g.tgt) f)).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inr g.tgt) g)) := rfl

theorem pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl Y) f) := by
  refine Arr.ext rfl rfl ?_
  simp [pair_apply']

theorem pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (Y.inr f.tgt) f) := by
  refine Arr.ext h.symm rfl ?_
  simp [pair_apply', h]

theorem copair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.copair (X.zero Y) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst X)) := by
  refine Arr.ext rfl rfl ?_
  simp [copair_apply']

theorem copair_zero_left (X : C.Ob) (h : f.tgt = Y) :
    (X.zero Y).copair f = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.snd f.src)) := by
  refine Arr.ext rfl h.symm ?_
  simp [copair_apply', h]

@[simp] theorem pair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).pair (Z.zero W) = X.zero ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Y W)) := by simp [pair_zero_right]

@[simp] theorem copair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).copair (Z.zero W) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Z)).zero Y := by simp [copair_zero_right]

@[simp] theorem zero_plus_zero (X Y Z W : C.Ob) :
    (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (X.zero Y) (Z.zero W)) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Z)).zero ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Y W)) := by simp [plus_eq_pair]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Plus

section P01Graph

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

theorem Cut.le_of_zip (hu : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U → X.zip Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
  exact h _ hx _ hy hz

theorem Cut.ext_zip (hu : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) (hv : V ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V :=
  le_antisymm (le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)

namespace Arr

theorem mem_graph : z ∈ f.graph ↔ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src f.tgt)).full ∧
    f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, f.src.id.pair f x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    rw [pair_apply (f := f.src.id) (g := f) rfl, tgt_id, Ob.zip_id_left]
    exact ⟨Ob.zip_mem _ _ _ _, by rw [Ob.fst_zip, Ob.snd_zip, apply_id (f := f) rfl, id_apply_apply (f := f) rfl]⟩
  · rintro ⟨hz, he⟩
    refine ⟨_, fst_mem _ f.tgt z, ?_⟩
    rw [pair_apply, he, tgt_id, zip_id_left, unzip hz]
    rfl

theorem On.mem_graph (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : z ∈ f.graph ↔ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full ∧
    f (X.fst Y z) = X.snd Y z := by rw [Arr.mem_graph, hf.src, hf.tgt]

theorem graph_le_full (f : C.Arr) : f.graph ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src f.tgt)).full :=
  fun _ hz => (mem_graph.mp hz).1

theorem On.graph_le_full (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : f.graph ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full := by
  rw [← hf.src, ← hf.tgt]
  exact f.graph_le_full

theorem On.zip_mem_graph (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ f.graph ↔ f x = y := by
  rw [hf.mem_graph, and_iff_right (zip_mem ..), fst_zip, snd_zip, apply_id hf.src,
    id_apply hy]

theorem zip_mem_graph (hy : y ∈ f.tgt.full) :
    f.src.zip f.tgt x y ∈ f.graph ↔ f x = y := f.on_self.zip_mem_graph hy

theorem On.mem_graph_apply (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (x : C.El) : X.zip Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph (hf.apply_mem _)).mpr rfl

@[simp] theorem mem_graph_apply (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt x (f x) ∈ f.graph := f.on_self.mem_graph_apply x

theorem graph_le_iff (h : f.Par g) : f.graph ≤ g.graph ↔ f = g := by
  constructor
  · intro hle
    exact ext h.src h.tgt fun x =>
      ((zip_mem_graph (On.apply_mem h x)).mp (hle (On.mem_graph_apply h x))).symm
  · rintro rfl; exact le_rfl

theorem graph_inj (h : f.Par g) : f.graph = g.graph ↔ f = g :=
  ⟨fun he => (graph_le_iff h).mp he.le, congrArg _⟩

end Arr
namespace Ob

theorem exists_arr (X Y : C.Ob) (hu : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by simp)
    map_add' := fun x x' => uniq (Cut.add_mem _ (mem x) (mem x')) (by
      rw [zip_add]
      exact U.add_mem (zipval x) (zipval x'))
  }

  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y) := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

structure IsGraph (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

theorem IsGraph.exists_unique (h : X.IsGraph Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
  have : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := this
  have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [unzip (h.le_full hz)]
    exact hz
  refine ⟨_, ⟨snd_mem X Y z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub := U.sub_mem hzip' hzip
  rw [← zip_sub, sub_self, zip_zero_left] at hsub
  have : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem Y.full hy (snd_mem X Y z), hsub⟩
  rwa [h.single, Cut.mem_bot, sub_eq_zero] at this

theorem IsGraph.exists_arr (h : X.IsGraph Y U) : ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ f.graph = U :=
  Ob.exists_arr X Y h.le_full fun _ hx => h.exists_unique hx

end Ob
namespace Arr

theorem On.isGraph (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : X.IsGraph Y f.graph := by
  refine ⟨hf.graph_le_full, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact fst_mem X Y z
  · intro x hx
    exact ⟨_, hf.mem_graph_apply x, by rw [fst_zip, id_apply hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← zip_zero_left, hf.zip_mem_graph hy.1, map_zero] at hz
    exact hz.symm

theorem isGraph (f : C.Arr) : f.src.IsGraph f.tgt f.graph := f.on_self.isGraph

end Arr

theorem Ob.isGraph_iff : X.IsGraph Y U ↔ ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ f.graph = U := by
  refine ⟨IsGraph.exists_arr, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact hf.isGraph

namespace Ob

open scoped Classical in

def ofGraph (X Y : C.Ob) (U : C.Cut) : C.Arr :=
  if h : X.IsGraph Y U then h.exists_arr.choose else X.zero Y

theorem on_ofGraph (X Y : C.Ob) (U : C.Cut) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.ofGraph Y U) X Y) := by
  unfold ofGraph
  split
  · rename_i h; exact h.exists_arr.choose_spec.1
  · exact ⟨rfl, rfl⟩

@[simp] theorem src_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).src = X :=
  (on_ofGraph ..).src

@[simp] theorem tgt_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).tgt = Y :=
  (on_ofGraph ..).tgt

theorem graph_ofGraph (h : X.IsGraph Y U) : (X.ofGraph Y U).graph = U := by
  rw [ofGraph, dite_eq_left h]
  exact h.exists_arr.choose_spec.2

@[simp] theorem ofGraph_graph (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : X.ofGraph Y f.graph = f :=
  (graph_inj ((on_ofGraph ..).par hf)).mp (graph_ofGraph hf.isGraph)

theorem ofGraph_apply (h : X.IsGraph Y U) (hy : y ∈ Y.full) :
    X.ofGraph Y U x = y ↔ X.zip Y x y ∈ U := by
  rw [← (on_ofGraph X Y U).zip_mem_graph hy, graph_ofGraph h]

end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P01Graph

section P01Box

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

theorem mem_box_iff_exists : z ∈ X.box Y U V ↔ ∃ x ∈ U, ∃ y ∈ V, X.zip Y x y = z := by
  rw [box, Cut.mem_sup]
  simp only [mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem zip_mem_box_of_mem (X Y : C.Ob) (hx : x ∈ U) (hy : y ∈ V) :
    X.zip Y x y ∈ X.box Y U V :=
  mem_box_iff_exists.mpr ⟨x, hx, y, hy, rfl⟩

theorem mem_box : z ∈ X.box Y U V ↔ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full ∧ X.fst Y z ∈ U ∧ X.snd Y z ∈ V := by
  constructor
  · rw [mem_box_iff_exists]
    rintro ⟨x, hx, y, hy, rfl⟩
    rw [fst_zip, snd_zip]
    exact ⟨zip_mem .., X.id_mem_of_mem hx, Y.id_mem_of_mem hy⟩
  · rintro ⟨hz, hx, hy⟩
    exact mem_box_iff_exists.mpr ⟨_, hx, _, hy, unzip hz⟩

theorem zip_mem_box (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ X.box Y U V ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_box, and_iff_right (zip_mem ..), fst_zip, snd_zip, id_apply hx, id_apply hy]

variable (X Y)

theorem box_le_full (U V : C.Cut) : X.box Y U V ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full :=
  fun _ h => (mem_box.mp h).1

theorem box_eq (U V : C.Cut) :
    X.box Y U V = (X.fst Y).comap U ⊓ (X.snd Y).comap V := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro z
  rw [mem_box, Cut.mem_inf, mem_comap, mem_comap, src_fst, src_snd,
    and_and_and_comm, and_self]

theorem box_mono {U' V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') :
    X.box Y U V ≤ X.box Y U' V' :=
  sup_le_sup (map_mono _ hu) (map_mono _ hv)

theorem box_inf (U U' V V' : C.Cut) :
    X.box Y (U ⊓ U') (V ⊓ V') = X.box Y U V ⊓ X.box Y U' V' := by
  simp only [box_eq, comap_inf]
  exact inf_inf_inf_comm ..

theorem box_sup (U U' V V' : C.Cut) :
    X.box Y (U ⊔ U') (V ⊔ V') = X.box Y U V ⊔ X.box Y U' V' := by
  simp only [box, map_sup]
  exact sup_sup_sup_comm ..

@[simp] theorem box_bot_bot : X.box Y ⊥ ⊥ = ⊥ := by simp [box]

@[simp] theorem box_full_full : X.box Y X.full Y.full = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full := by
  rw [box_eq, Arr.comap_full (f := X.fst Y) (X := X) rfl, Arr.comap_full (f := X.snd Y) (X := Y) rfl]
  exact inf_idem _

theorem box_bot_right (U : C.Cut) : X.box Y U ⊥ = (X.inl Y).map U := by simp [box]
theorem box_bot_left (V : C.Cut) : X.box Y ⊥ V = (X.inr Y).map V := by simp [box]

theorem box_full_right (U : C.Cut) : X.box Y U Y.full = (X.fst Y).comap U := by
  rw [box_eq, comap_full, src_snd, inf_eq_left]
  · exact comap_le_full (X.fst Y) _
  · rfl

theorem box_full_left (V : C.Cut) : X.box Y X.full V = (X.snd Y).comap V := by
  rw [box_eq, comap_full, src_fst, inf_eq_right]
  · exact comap_le_full (X.snd Y) _
  · rfl

theorem box_inf_full_left (U V : C.Cut) :
    X.box Y (U ⊓ X.full) V = X.box Y U V := by
  erw [box, box, map_inf_src (X.inl Y)]

theorem map_fst_box (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  simp [box, map_sup, ← map_comp, map_id]

theorem comap_inl_box (U V : C.Cut) :
    (X.inl Y).comap (X.box Y U V) = U ⊓ X.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_inl, snd_inl,
    comap_id, comap_zero_arr, inf_eq_left.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inl : (X.inl Y).Mono := mono_of_left_inv (fst_inl ..)
@[simp] theorem epi_fst : (X.fst Y).Epi := epi_of_right_inv (fst_inl ..)

@[simp] theorem ker_inl : (X.inl Y).ker = ⊥ := mono_inl X Y
@[simp] theorem im_fst : (X.fst Y).im = X.full := epi_fst X Y

theorem box_inf_full_right (U V : C.Cut) :
    X.box Y U (V ⊓ Y.full) = X.box Y U V := by
  erw [box, box, map_inf_src (X.inr Y)]

theorem map_snd_box (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  simp [box, map_sup, ← map_comp, map_id]

theorem comap_inr_box (U V : C.Cut) :
    (X.inr Y).comap (X.box Y U V) = V ⊓ Y.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, snd_inr, fst_inr,
    comap_id, comap_zero_arr, inf_eq_right.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inr : (X.inr Y).Mono := mono_of_left_inv (snd_inr ..)
@[simp] theorem epi_snd : (X.snd Y).Epi := epi_of_right_inv (snd_inr ..)

@[simp] theorem ker_inr : (X.inr Y).ker = ⊥ := mono_inr X Y
@[simp] theorem im_snd : (X.snd Y).im = Y.full := epi_snd X Y

theorem im_inl : (X.inl Y).im = X.box Y X.full ⊥ := (box_bot_right ..).symm
theorem ker_snd : (X.snd Y).ker = X.box Y X.full ⊥ := (box_full_left ..).symm

theorem shortExact_inl_snd : ShortExact (X.inl Y) (X.snd Y) where
  mid := rfl
  eq := (im_inl ..).trans (ker_snd ..).symm
  mono := mono_inl ..
  epi := epi_snd ..

theorem im_inr : (X.inr Y).im = X.box Y ⊥ Y.full := (box_bot_left ..).symm
theorem ker_fst : (X.fst Y).ker = X.box Y ⊥ Y.full := (box_full_right ..).symm

theorem shortExact_inr_fst : ShortExact (X.inr Y) (X.fst Y) where
  mid := rfl
  eq := (im_inr ..).trans (ker_fst ..).symm
  mono := mono_inr ..
  epi := epi_fst ..

theorem disjoint_im_inl_inr : Disjoint (X.inl Y).im (X.inr Y).im := by
  rw [disjoint_iff, im_inl, im_inr, ← box_inf]
  simp

theorem sup_im_inl_inr : (X.inl Y).im ⊔ (X.inr Y).im = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full :=
  box_full_full ..

variable {X Y}

theorem le_box_iff {W : C.Cut} (hw : W ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [box_eq, le_inf_iff, map_le_iff_le_comap, map_le_iff_le_comap] <;> exact hw

theorem box_le_iff {W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ W ↔ U ≤ (X.inl Y).comap W ∧ V ≤ (X.inr Y).comap W := by
  rw [box, sup_le_iff, map_le_iff_le_comap, map_le_iff_le_comap]
  · exact hv
  · exact hu

theorem box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [le_box_iff (box_le_full ..), map_fst_box, map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

theorem box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, box_le_box_iff hu hv, box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

end Ob

namespace Arr

theorem comap_pair_box (hf : f.tgt = X) (hg : g.tgt = Y) (h : f.src = g.src)
    (U V : C.Cut) :
    (f.pair g).comap (X.box Y U V) = f.comap U ⊓ g.comap V := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_comp_pair, snd_comp_pair]
  all_goals first | assumption | rfl

theorem ker_pair (h : f.src = g.src) : (f.pair g).ker = f.ker ⊓ g.ker := by
  simpa using comap_pair_box rfl rfl h ⊥ ⊥

theorem map_copair_box (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [box, map_sup, ← map_comp, ← map_comp, copair_inl hf hg, copair_inr hf hg h]

theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  rw [im, src_copair, ← box_full_full, map_copair_box rfl rfl h]
  rfl

theorem map_plus_box (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [box, map_sup, ← map_comp, ← map_comp, plus_inl hf hg, plus_inr hf hg,
    map_comp, map_comp, box]

theorem comap_plus_box (hf : f.tgt = X) (hg : g.tgt = Y) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_plus, snd_plus,
    comap_comp, comap_comp, box_eq] <;> rfl

theorem On.map_plus_box {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).map (X.box Y U V) = Z.box W (f.map U) (g.map V) := by
  rw [Arr.map_plus_box hf.src hg.src, hf.tgt, hg.tgt]

theorem On.comap_plus_box {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).comap (Z.box W U V) = X.box Y (f.comap U) (g.comap V) := by
  rw [Arr.comap_plus_box hf.tgt hg.tgt, hf.src, hg.src]

theorem im_plus (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).im = f.tgt.box g.tgt f.im g.im := by
  rw [im, src_plus, ← box_full_full, map_plus_box rfl rfl]
  rfl

theorem ker_plus (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).ker = f.src.box g.src f.ker g.ker := by
  rw [ker, ← box_bot_bot f.tgt g.tgt, comap_plus_box rfl rfl]
  rfl

@[simp] theorem mono_plus : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Mono ↔ f.Mono ∧ g.Mono := by
  rw [Mono, ker_plus, ← box_bot_bot f.src g.src,
    box_inj f.ker_le_full g.ker_le_full bot_le bot_le]
  rfl

@[simp] theorem epi_plus : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Epi ↔ f.Epi ∧ g.Epi := by
  rw [Epi, im_plus, tgt_plus, ← box_full_full,
    box_inj f.im_le_full g.im_le_full le_rfl le_rfl]
  rfl

@[simp] theorem iso_plus : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Iso ↔ f.Iso ∧ g.Iso := by
  rw [Iso, mono_plus, epi_plus, and_and_and_comm]
  rfl

theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Mono := mono_plus.mpr ⟨hf, hg⟩
theorem Epi.plus (hf : f.Epi) (hg : g.Epi) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Epi := epi_plus.mpr ⟨hf, hg⟩
theorem Iso.plus (hf : f.Iso) (hg : g.Iso) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Iso := iso_plus.mpr ⟨hf, hg⟩

theorem Mono.pair_left (hf : f.Mono) (g : C.Arr) : (f.pair g).Mono :=
  Mono.of_comp (g := f.tgt.fst g.tgt) (by simpa)

theorem Mono.pair_right (hg : g.Mono) (h : f.src = g.src) : (f.pair g).Mono := by
  rw [Mono, ker_pair h, hg.ker, inf_bot_eq]

theorem Epi.copair_left (hf : f.Epi) (g : C.Arr) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inl g.src) (by simpa)

theorem Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inr g.src) (by rwa [copair_inr rfl rfl h])

end Arr

theorem Exact.plus (p : Exact f a) (q : Exact g b) : Exact ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)) where
  mid := by rw [tgt_plus, src_plus, p.mid, q.mid]
  eq := by rw [im_plus, ker_plus, p.eq, q.eq, p.mid, q.mid]

theorem ShortExact.plus (p : ShortExact f a) (q : ShortExact g b) :
    ShortExact ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)) :=
  ⟨p.toExact.plus q.toExact, p.mono.plus q.mono, p.epi.plus q.epi⟩

namespace Arr

theorem mono_copair (h : f.tgt = g.tgt) :
    (f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im := by
  constructor
  · intro m
    have hl : f.im = (f.copair g).map (f.src.inl g.src).im := by
      rw [← im_comp, copair_inl rfl rfl]
    have hr : g.im = (f.copair g).map (f.src.inr g.src).im := by
      rw [← im_comp, copair_inr rfl rfl h]
    refine ⟨?_, ?_, ?_⟩
    · simpa using m.comp (mono_inl f.src g.src) rfl
    · simpa only [copair_inr rfl rfl h] using m.comp (mono_inr f.src g.src) rfl
    · rw [disjoint_iff, hl, hr, ← m.map_inf, disjoint_iff.mp (disjoint_im_inl_inr ..), map_bot]
  · rintro ⟨mf, mg, hd⟩
    apply mono_iff.mpr
    intro z hz he
    rw [src_copair] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    rw [copair_zip rfl rfl h] at he
    have hxy : f x ∈ f.im ⊓ g.im := by
      refine ⟨f.apply_mem_im x, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he]
      exact Cut.neg_mem _ (g.apply_mem_im y)
    rw [disjoint_iff.mp hd, Cut.mem_bot] at hxy
    rw [hxy, zero_add] at he
    rw [mono_iff.mp mf hx hxy, mono_iff.mp mg hy he, zip_zero_zero]

theorem epi_pair (h : f.src = g.src) :
    (f.pair g).Epi ↔ f.Epi ∧ g.Epi ∧ f.ker ⊔ g.ker = f.src.full := by
  constructor
  · intro e
    have hl : f.ker = (f.pair g).comap (f.tgt.fst g.tgt).ker := by
      rw [← ker_comp, fst_comp_pair] <;> rfl
    have hr : g.ker = (f.pair g).comap (f.tgt.snd g.tgt).ker := by
      rw [← ker_comp, snd_comp_pair rfl rfl h]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa using (epi_fst f.tgt g.tgt).comp e rfl
    · simpa only [snd_comp_pair rfl rfl h] using (epi_snd f.tgt g.tgt).comp e rfl
    · rw [hl, hr, ← e.comap_sup, ker_fst, ker_snd, ← box_sup, bot_sup_eq, sup_bot_eq,
        box_full_full, comap_full, src_pair]
      rfl
  · rintro ⟨ef, eg, he⟩
    apply epi_iff.mpr
    intro z hz
    rw [tgt_pair] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    obtain ⟨s, hs, rfl⟩ := ef.surj hx
    obtain ⟨t, ht, rfl⟩ := eg.surj hy
    have : s - t ∈ f.ker ⊔ g.ker := he.symm ▸ Cut.sub_mem _ hs (h.symm ▸ ht)
    obtain ⟨u, hu, v, hv, hst⟩ := Cut.mem_sup.mp this
    obtain ⟨hu, hfu⟩ := mem_ker.mp hu
    obtain ⟨_, hgv⟩ := mem_ker.mp hv

    have heq : s - u = v + t := by
      rw [sub_eq_iff_eq_add, add_comm _ u, ← add_assoc, hst, sub_add_cancel]
    refine ⟨s-u, Cut.sub_mem _ hs hu, ?_⟩
    rw [pair_apply h, map_sub, hfu, sub_zero, heq, map_add, hgv, zero_add]

theorem map_graph_le_iff (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a f.src g.src)) (hb : (Conjectures.Bsd.SeedC03.Sheet.Arr.On b f.tgt g.tgt)) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)).map f.graph ≤ g.graph ↔ (Conjectures.Bsd.SeedC03.Sheet.Arr.comp b f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g a) := by
  constructor
  · intro h
    refine Arr.ext ha.src.symm hb.tgt fun x => ?_
    have hxy := h (mem_map_of_mem ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)) (f.mem_graph_apply x))
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _)] at hxy
    exact hxy.symm
  · intro h
    rw [map_le_iff]
    intro z hz
    obtain ⟨x, _, y, hy, rfl⟩ := exists_zip (f.graph_le_full hz)
    rw [zip_mem_graph hy] at hz
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _), ← hz]
    exact congr_apply h.symm x

theorem map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map (f.graph ⊓ (f.src.fst f.tgt).comap U) := by

  rw [graph, ← map_comap, ← map_comp, ← comap_comp, snd_comp_pair, fst_comp_pair, comap_id,
    map_inf_src] <;> rfl

theorem comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map (f.graph ⊓ (f.src.snd f.tgt).comap V) := by
  rw [graph, ← map_comap, ← map_comp, ← comap_comp, snd_comp_pair, fst_comp_pair, map_id,
    inf_eq_left.mpr (comap_le_full ..)] <;> rfl

theorem im_via_graph (f : C.Arr) : f.im = (f.src.snd f.tgt).map f.graph := by
  rw [graph, ← im_comp, snd_comp_pair] <;> rfl

theorem ker_via_graph (f : C.Arr) : f.ker = (f.src.inl f.tgt).comap f.graph := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro x
  rw [mem_ker, mem_comap, src_inl, ← zip_zero_right, zip_mem_graph (Cut.zero_mem _)]

theorem graph_eq_ker (f : C.Arr) : f.graph = (f.copair (-f.tgt.id)).ker := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro z
  rw [mem_graph, mem_ker, copair_apply]
  · simp [← sub_eq_add_neg, sub_eq_zero, id_apply_apply (f := f.src.snd f.tgt) (X := f.tgt) rfl]
  · rfl

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Box

section P01Sub

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr

def pick (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃! f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ P f then h.exists.choose else X.zero Y

theorem pick_on (X Y : C.Ob) (P : C.Arr → Prop) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (pick X Y P) X Y) := by
  unfold pick
  split
  next h => exact h.exists.choose_spec.1
  exact ⟨rfl,rfl⟩

theorem pick_spec {P : C.Arr → Prop} (h : ∃! f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ P f) : P (pick X Y P) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.exists.choose_spec.2

def into (f i : C.Arr) : C.Arr :=
  pick f.src i.src (fun g => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp i g) = f)

def outOf (f p : C.Arr) : C.Arr :=
  pick p.tgt f.tgt (fun g => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g p) = f)

def inv (f : C.Arr) : C.Arr :=
  f.tgt.id.into f

@[simp] theorem src_into (f i : C.Arr) : (f.into i).src = f.src := (pick_on ..).src
@[simp] theorem tgt_into (f i : C.Arr) : (f.into i).tgt = i.src := (pick_on ..).tgt
@[simp] theorem src_outOf (f p : C.Arr) : (f.outOf p).src = p.tgt := (pick_on ..).src
@[simp] theorem tgt_outOf (f p : C.Arr) : (f.outOf p).tgt = f.tgt := (pick_on ..).tgt
@[simp] theorem src_inv (f : C.Arr) : f.inv.src = f.tgt := src_into ..
@[simp] theorem tgt_inv (f : C.Arr) : f.inv.tgt = f.src := tgt_into ..

def subMap [C.Reg] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.incl U))).into (f.tgt.incl V)

def quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.proj V) f)).outOf (f.src.proj U)

@[simp] theorem src_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).src = f.src.sub U := src_into ..
@[simp] theorem tgt_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).tgt = f.tgt.sub V := tgt_into ..
@[simp] theorem src_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).src = f.src.quot U := src_outOf ..
@[simp] theorem tgt_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).tgt = f.tgt.quot V := tgt_outOf ..

end Arr

namespace Ob
open Arr Cut

section Reg
variable [C.Reg]

@[simp] theorem src_incl (X : C.Ob) (U : C.Cut) : (X.incl U).src = X.sub U := rfl
@[simp] theorem tgt_incl (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X := Reg.incl_tgt ..

theorem incl_on (X : C.Ob) (U : C.Cut) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.incl U) (X.sub U) X) :=
  ⟨rfl,tgt_incl ..⟩

@[simp] theorem mono_incl (X : C.Ob) (U : C.Cut) : (X.incl U).Mono := Reg.incl_mono ..

theorem im_incl_inf (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..

theorem im_incl (hu : U ≤ X.full) : (X.incl U).im = U :=
  (im_incl_inf ..).trans (inf_eq_left.mpr hu)

theorem incl_apply_mem (X : C.Ob) (U : C.Cut) (x : C.El) : X.incl U x ∈ U :=
  mem_of_le (by rw [im_incl_inf]; exact inf_le_left) ((X.incl U).apply_mem_im x)

theorem incl_map_le (X : C.Ob) (U V : C.Cut) : (X.incl U).map V ≤ U :=
  map_le_iff.mpr fun _ _ => incl_apply_mem ..

@[simp] theorem incl_inf (X : C.Ob) (U : C.Cut) : X.incl (U ⊓ X.full) = X.incl U := by
  simp [incl]

@[simp] theorem sub_inf (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_inf ..)

theorem le_im_incl_iff :
    W ≤ (X.incl U).im ↔ W ≤ U ∧ W ≤ X.full := by rw [im_incl_inf, le_inf_iff]

@[simp] theorem iso_incl_full (X : C.Ob) : (X.incl X.full).Iso :=
  ⟨mono_incl .., by unfold Epi; rw [im_incl le_rfl,tgt_incl]⟩

end Reg

section Coker
variable [C.Coker]

@[simp] theorem src_proj (X : C.Ob) (U : C.Cut) : (X.proj U).src = X := Coker.proj_src ..
@[simp] theorem tgt_proj (X : C.Ob) (U : C.Cut) : (X.proj U).tgt = X.quot U := rfl

theorem proj_on (X : C.Ob) (U : C.Cut) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.proj U) X (X.quot U)) :=
  ⟨src_proj ..,rfl⟩

@[simp] theorem epi_proj (X : C.Ob) (U : C.Cut) : (X.proj U).Epi := Coker.proj_epi ..

theorem ker_proj_inf (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

theorem ker_proj (hu : U ≤ X.full) : (X.proj U).ker = U :=
  (ker_proj_inf ..).trans (inf_eq_left.mpr hu)

@[simp] theorem proj_inf (X : C.Ob) (U : C.Cut) : X.proj (U ⊓ X.full) = X.proj U := by
  simp [proj]

@[simp] theorem quot_inf (X : C.Ob) (U : C.Cut) : X.quot (U ⊓ X.full) = X.quot U :=
  congrArg Arr.tgt (proj_inf ..)

theorem proj_eq_zero (hx : x ∈ X.full) :
    X.proj U x = 0 ↔ x ∈ U := by
  have h := (mem_ker (f := X.proj U) (x := x))
  rw [ker_proj_inf, src_proj, mem_inf, and_iff_left hx, and_iff_right hx] at h
  exact h.symm

theorem proj_apply_eq_zero (X : C.Ob) (hx : x ∈ U) : X.proj U x = 0 := by
  rw [← Arr.apply_id (f := X.proj U) (src_proj ..)]
  exact (proj_eq_zero (X.id_mem x)).mpr (id_mem_of_mem X hx)

theorem proj_eq_proj (hx : x ∈ X.full) (hy : y ∈ X.full) :
    X.proj U x = X.proj U y ↔ x - y ∈ U := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero (Cut.sub_mem _ hx hy)]

@[simp] theorem map_proj_self (X : C.Ob) (U : C.Cut) : (X.proj U).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ hx => mem_bot.mpr (proj_apply_eq_zero _ hx))

@[simp] theorem iso_proj_bot (X : C.Ob) : (X.proj ⊥).Iso :=
  ⟨ker_proj bot_le,epi_proj ..⟩

end Coker

section
variable [C.Ab]

theorem exact_incl_proj (X : C.Ob) (U : C.Cut) : Exact (X.incl U) (X.proj U) :=
  ⟨by simp, by rw [im_incl_inf,ker_proj_inf]⟩

theorem shortExact (X : C.Ob) (U : C.Cut) : ShortExact (X.incl U) (X.proj U) :=
  ⟨exact_incl_proj ..,mono_incl ..,epi_proj ..⟩

@[simp] theorem proj_comp_incl (X : C.Ob) (U : C.Cut) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.proj U) (X.incl U)) = (X.sub U).zero (X.quot U) :=
  (X.exact_incl_proj U).comp

@[simp] theorem src_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).src = X.sub V := src_proj ..
@[simp] theorem tgt_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).tgt = X.cell U V := rfl
@[simp] theorem epi_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).Epi := epi_proj ..

theorem ker_cls (X : C.Ob) (U V : C.Cut) :
    (X.cls U V).ker = (X.incl V).comap U :=
  ker_proj (comap_le_full ..)

theorem map_ker_cls (h : U ≤ V) (hv : V ≤ X.full) :
    (X.incl V).map (X.cls U V).ker = U := by
  rw [ker_cls,map_comap_of_le]
  rw [im_incl hv]; exact h

end
end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P01Sub

section P01ImageAdd

namespace Conjectures.Bsd.SeedC03.Sheet.Arr

variable {C : Sheet} {f g : C.Arr}

theorem map_neg_arr (f : C.Arr) (U : C.Cut) : (-f).map U = f.map U := by
  apply le_antisymm
  · exact map_le_iff.mpr fun _ hx => (f.map U).neg_mem (f.mem_map_of_mem hx)
  · exact map_le_iff.mpr fun _ hx => Cut.neg_mem_iff.mp ((-f).mem_map_of_mem hx)

theorem comap_neg_arr (f : C.Arr) (U : C.Cut) : (-f).comap U = f.comap U := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro point; simp [mem_comap]

theorem im_neg (f : C.Arr) : (-f).im = f.im := map_neg_arr ..
theorem ker_neg (f : C.Arr) : (-f).ker = f.ker := comap_neg_arr ..

theorem map_add_le (f g : C.Arr) (U : C.Cut) :
    (f + g).map U ≤ f.map U ⊔ g.map U :=
  map_le_iff.mpr fun _ hx =>
    Cut.add_mem_sup (f.mem_map_of_mem hx) (f.tgt.id_mem_of_mem
      (g.mem_map_of_mem (f.src.id_mem_of_mem hx)))

theorem map_sub_le (f g : C.Arr) (U : C.Cut) :
    (f - g).map U ≤ f.map U ⊔ g.map U := by
  rw [← map_neg_arr g]
  exact map_add_le ..

theorem im_add_le (f g : C.Arr) : (f + g).im ≤ f.im ⊔ g.im :=
  (map_add_le f g _).trans (sup_le_sup le_rfl (map_le_im ..))

theorem im_sub_le (f g : C.Arr) : (f - g).im ≤ f.im ⊔ g.im := by
  rw [← im_neg g]
  exact im_add_le ..

theorem le_comap_add (f g : C.Arr) (U : C.Cut) :
    f.comap U ⊓ g.comap U ≤ (f + g).comap U := by
  refine (map_le_iff_le_comap (f := f + g) (by rw [src_add]; exact inf_le_left.trans (comap_le_full ..))).mp ?_
  exact (map_add_le ..).trans <| sup_le
    ((map_le_iff_le_comap (inf_le_left.trans (comap_le_full ..))).mpr inf_le_left)
    ((map_le_iff_le_comap (inf_le_right.trans (comap_le_full ..))).mpr inf_le_right)

theorem le_comap_sub (f g : C.Arr) (U : C.Cut) :
    f.comap U ⊓ g.comap U ≤ (f - g).comap U := by
  rw [← comap_neg_arr g]
  exact le_comap_add ..

theorem le_ker_add (f g : C.Arr) : f.ker ⊓ g.ker ≤ (f + g).ker :=
  le_comap_add ..

theorem le_ker_sub (f g : C.Arr) : f.ker ⊓ g.ker ≤ (f - g).ker :=
  le_comap_sub ..

theorem ker_sub_eq (p : f.Par g) :
    (f - g).ker = (f.src.id.pair f).comap g.graph := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext; intro x
  rw [mem_ker, mem_comap, src_sub, src_pair, Ob.src_id, pair_apply (f := f.src.id) (g := f) rfl,
    Ob.tgt_id, On.zip_mem_graph p.symm (f.apply_mem x),
    apply_id p.symm.src, sub_apply p, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

end Conjectures.Bsd.SeedC03.Sheet.Arr

end P01ImageAdd

end

/-
Adapted from OpenAI, openai/math, family 386, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/Cat
Source modules under Cat. The proof uses the verified SeedC03 definitions,
expands the operators and replaces project tactics with explicit proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
