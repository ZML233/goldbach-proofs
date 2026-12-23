import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext10

/-!
BSD desk C06Ext11: Cat.Sub minimal (incl/proj) and Box key lemmas, with the
corresponding Charge and Length formulas (obj_sub, comap_incl, obj_quot,
map_proj, cell_gap, obj_cell, obj_plus, box, rk_sub, rk_quot, rk_plus, len_box,
len_graph), plus the Cat.Cancel remainder (cancel, Exact).
The Cat.Plus plus/im/arr_plus layer (map_plus_box, im_plus) is deferred.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic units k and j satisfy k * j = -i. -/
theorem ClosureExportRadcomC06Ext11 :
    (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = ⟨0, -1, 0, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {C : Sheet}

namespace Ob

variable {X Y : C.Ob} {U V : C.Cut} {x y z : C.El}

section Sub

variable [C.Reg]

theorem src_incl (X : C.Ob) (U : C.Cut) : (X.incl U).src = X.sub U := rfl
theorem tgt_incl (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X :=
  Reg.incl_tgt X (U ⊓ X.full) inf_le_right

theorem incl_on (X : C.Ob) (U : C.Cut) : (X.incl U).On (X.sub U) X :=
  ⟨rfl, tgt_incl X U⟩

@[simp] theorem mono_incl (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Reg.incl_mono X (U ⊓ X.full) inf_le_right

theorem im_incl_inf (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full :=
  Reg.incl_im X (U ⊓ X.full) inf_le_right

theorem im_incl (hu : U ≤ X.full) : (X.incl U).im = U :=
  (im_incl_inf X U).trans (inf_eq_left.mpr hu)

theorem incl_apply_mem (X : C.Ob) (U : C.Cut) (x : C.El) : X.incl U x ∈ U :=
  Cut.mem_of_le (by rw [im_incl_inf]; exact inf_le_left) ((X.incl U).apply_mem_im x)

theorem incl_map_le (X : C.Ob) (U V : C.Cut) : (X.incl U).map V ≤ U :=
  Arr.map_le_iff.mpr fun _ _ => incl_apply_mem X U _

@[simp] theorem incl_inf (X : C.Ob) (U : C.Cut) : X.incl (U ⊓ X.full) = X.incl U := by
  simp [Ob.incl, inf_assoc]

@[simp] theorem sub_inf (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_inf X U)

theorem le_im_incl_iff (X : C.Ob) (U : C.Cut) {W : C.Cut} :
    W ≤ (X.incl U).im ↔ W ≤ U ∧ W ≤ X.full := by
  rw [im_incl_inf, le_inf_iff]

theorem iso_incl_full (X : C.Ob) : (X.incl X.full).Iso := by
  refine ⟨mono_incl X X.full, ?_⟩
  show (X.incl X.full).im = (X.incl X.full).tgt.full
  rw [im_incl le_rfl, tgt_incl]

end Sub

section Coker

variable [C.Coker]

theorem src_proj (X : C.Ob) (U : C.Cut) : (X.proj U).src = X :=
  Coker.proj_src X (U ⊓ X.full) inf_le_right

theorem tgt_proj (X : C.Ob) (U : C.Cut) : (X.proj U).tgt = X.quot U := rfl

theorem proj_on (X : C.Ob) (U : C.Cut) : (X.proj U).On X (X.quot U) :=
  ⟨src_proj X U, rfl⟩

@[simp] theorem epi_proj (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Coker.proj_epi X (U ⊓ X.full) inf_le_right

theorem ker_proj_inf (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full :=
  Coker.proj_ker X (U ⊓ X.full) inf_le_right

theorem ker_proj (hu : U ≤ X.full) : (X.proj U).ker = U :=
  (ker_proj_inf X U).trans (inf_eq_left.mpr hu)

@[simp] theorem proj_inf (X : C.Ob) (U : C.Cut) : X.proj (U ⊓ X.full) = X.proj U := by
  simp [Ob.proj, inf_assoc]

@[simp] theorem quot_inf (X : C.Ob) (U : C.Cut) : X.quot (U ⊓ X.full) = X.quot U :=
  congrArg Arr.tgt (proj_inf X U)

end Coker

section Box

theorem mem_box_iff_exists :
    z ∈ X.box Y U V ↔ ∃ x ∈ U, ∃ y ∈ V, X.zip Y x y = z := by
  rw [Ob.box, Cut.mem_sup]
  simp only [Arr.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem zip_mem_box_of_mem (X Y : C.Ob) (hx : x ∈ U) (hy : y ∈ V) :
    X.zip Y x y ∈ X.box Y U V :=
  mem_box_iff_exists.mpr ⟨x, hx, y, hy, rfl⟩

theorem mem_box : z ∈ X.box Y U V ↔ z ∈ (X.plus Y).full ∧
    X.fst Y z ∈ U ∧ X.snd Y z ∈ V := by
  constructor
  · rw [mem_box_iff_exists]
    rintro ⟨x, hx, y, hy, rfl⟩
    rw [Ob.fst_zip, Ob.snd_zip]
    exact ⟨Ob.zip_mem .., X.id_mem_of_mem hx, Y.id_mem_of_mem hy⟩
  · rintro ⟨hz, hx, hy⟩
    exact mem_box_iff_exists.mpr ⟨_, hx, _, hy, Ob.unzip (z := z) hz⟩

theorem zip_mem_box (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ X.box Y U V ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_box, and_iff_right (Ob.zip_mem ..), Ob.fst_zip, Ob.snd_zip,
    Ob.id_apply hx, Ob.id_apply hy]

theorem box_le_full (U V : C.Cut) : X.box Y U V ≤ (X.plus Y).full :=
  fun _ h => (mem_box.mp h).1

theorem box_eq (U V : C.Cut) :
    X.box Y U V = (X.fst Y).comap U ⊓ (X.snd Y).comap V := by
  apply Cut.ext
  intro z
  rw [Ob.mem_box, Cut.mem_inf, Arr.mem_comap, Arr.mem_comap, Ob.src_fst, Ob.src_snd,
    and_and_and_comm, and_self]

theorem box_mono {U' V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') :
    X.box Y U V ≤ X.box Y U' V' :=
  sup_le_sup (Arr.map_mono (X.inl Y) hu) (Arr.map_mono (X.inr Y) hv)

theorem box_inf (U U' V V' : C.Cut) :
    X.box Y (U ⊓ U') (V ⊓ V') = X.box Y U V ⊓ X.box Y U' V' := by
  rw [box_eq, box_eq, box_eq, Arr.comap_inf, Arr.comap_inf]
  exact inf_inf_inf_comm ..

theorem box_sup (U U' V V' : C.Cut) :
    X.box Y (U ⊔ U') (V ⊔ V') = X.box Y U V ⊔ X.box Y U' V' := by
  simp only [Ob.box, Arr.map_sup]
  exact sup_sup_sup_comm ..

@[simp] theorem box_bot_bot : X.box Y ⊥ ⊥ = ⊥ := by
  rw [Ob.box, Arr.map_bot, Arr.map_bot, sup_bot_eq]

@[simp] theorem box_full_full : X.box Y X.full Y.full = (X.plus Y).full := by
  rw [box_eq]
  change (X.fst Y).comap (X.fst Y).tgt.full ⊓ (X.snd Y).comap (X.snd Y).tgt.full =
    (X.plus Y).full
  rw [Arr.comap_full (f := X.fst Y) rfl, Arr.comap_full (f := X.snd Y) rfl,
    Ob.src_fst, Ob.src_snd, inf_idem]

theorem box_bot_right (U : C.Cut) : X.box Y U ⊥ = (X.inl Y).map U := by
  rw [Ob.box, Arr.map_bot, sup_bot_eq]

theorem box_bot_left (V : C.Cut) : X.box Y ⊥ V = (X.inr Y).map V := by
  rw [Ob.box, Arr.map_bot, bot_sup_eq]

theorem box_full_right (U : C.Cut) : X.box Y U Y.full = (X.fst Y).comap U := by
  rw [box_eq]
  change (X.fst Y).comap U ⊓ (X.snd Y).comap (X.snd Y).tgt.full = (X.fst Y).comap U
  rw [Arr.comap_full (f := X.snd Y) rfl, Ob.src_snd, inf_eq_left]
  exact Arr.comap_le_full (X.fst Y) U

theorem box_full_left (V : C.Cut) : X.box Y X.full V = (X.snd Y).comap V := by
  rw [box_eq]
  change (X.fst Y).comap (X.fst Y).tgt.full ⊓ (X.snd Y).comap V = (X.snd Y).comap V
  rw [Arr.comap_full (f := X.fst Y) rfl, Ob.src_fst, inf_eq_right]
  exact Arr.comap_le_full (X.snd Y) V

@[simp] theorem mono_inl : (X.inl Y).Mono := Arr.mono_of_left_inv Ob.fst_inl
@[simp] theorem epi_fst : (X.fst Y).Epi := Arr.epi_of_right_inv Ob.fst_inl
@[simp] theorem mono_inr : (X.inr Y).Mono := Arr.mono_of_left_inv Ob.snd_inr
@[simp] theorem epi_snd : (X.snd Y).Epi := Arr.epi_of_right_inv Ob.snd_inr

theorem im_inl : (X.inl Y).im = X.box Y X.full ⊥ := by
  rw [box_bot_right]; rfl

theorem ker_snd : (X.snd Y).ker = X.box Y X.full ⊥ := by
  rw [box_full_left]; rfl

theorem shortExact_inl_snd : ShortExact (X.inl Y) (X.snd Y) where
  mid := rfl
  eq := (im_inl (X := X) (Y := Y)).trans (ker_snd (X := X) (Y := Y)).symm
  mono := mono_inl (X := X) (Y := Y)
  epi := epi_snd (X := X) (Y := Y)

theorem im_inr : (X.inr Y).im = X.box Y ⊥ Y.full := by
  rw [box_bot_left]; rfl

theorem ker_fst : (X.fst Y).ker = X.box Y ⊥ Y.full := by
  rw [box_full_right]; rfl

theorem shortExact_inr_fst : ShortExact (X.inr Y) (X.fst Y) where
  mid := rfl
  eq := (im_inr (X := X) (Y := Y)).trans (ker_fst (X := X) (Y := Y)).symm
  mono := mono_inr (X := X) (Y := Y)
  epi := epi_fst (X := X) (Y := Y)

theorem disjoint_im_inl_inr : Disjoint (X.inl Y).im (X.inr Y).im := by
  rw [disjoint_iff, im_inl, im_inr, ← box_inf]
  simp

theorem sup_im_inl_inr : (X.inl Y).im ⊔ (X.inr Y).im = (X.plus Y).full := by
  rw [im_inl, im_inr, ← box_sup, sup_bot_eq, bot_sup_eq, box_full_full]

end Box

end Ob

namespace Charge

open Arr

variable (q : C.Charge)

theorem obj_sub [C.Reg] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full) :
    q.obj (X.sub U) = q U := by
  simpa [Charge.arr, Ob.im_incl hu, Ob.sub] using (q.arr_mono (X.mono_incl U)).symm

theorem comap_incl [C.Reg] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full) (V : C.Cut) :
    q ((X.incl U).comap V) = q (U ⊓ V) := by
  rw [q.comap_mono_arr (X.mono_incl U), Ob.im_incl hu]

theorem obj_quot [C.Coker] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full) :
    q.obj (X.quot U) = q.obj X - q U := by
  have h := eq_sub_of_add_eq (q.arr_add_ker (X.proj U))
  rw [q.arr_epi (X.epi_proj U), Ob.ker_proj hu, Ob.src_proj X U] at h
  simpa [Ob.quot] using h

theorem map_proj [C.Coker] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full)
    (V : C.Cut) (hv : V ≤ X.full) :
    q ((X.proj U).map V) = q.gap V U := by
  rw [q.map_eq_gap (by rw [Ob.src_proj]; exact hv), Ob.ker_proj hu]

theorem cell_gap [C.Ab] (X : C.Ob) (U : C.Cut) (V : C.Cut) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q.gap V U := by
  rw [Ob.cell, q.obj_quot (X.sub V) ((X.incl V).comap U) ((X.incl V).comap_le_full U),
    q.obj_sub X V hv, q.comap_incl X V hv U, Charge.gap]

theorem obj_cell [C.Ab] (X : C.Ob) (U : C.Cut) (V : C.Cut)
    (h : U ≤ V) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q V - q U := by
  rw [q.cell_gap X U V hv, Charge.gap, inf_eq_right.mpr h]

@[simp] theorem obj_plus (X Y : C.Ob) : q.obj (X.plus Y) = q.obj X + q.obj Y :=
  q.shortExact (Ob.shortExact_inl_snd (X := X) (Y := Y))

theorem box (X Y : C.Ob) (U V : C.Cut) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    q (X.box Y U V) = q U + q V := by
  rw [Ob.box]
  rw [q.sup ((Ob.disjoint_im_inl_inr (X := X) (Y := Y)).mono
      (Arr.map_le_im (X.inl Y) U) (Arr.map_le_im (X.inr Y) V)),
    q.map_mono_arr (Ob.mono_inl (X := X) (Y := Y)) hu,
    q.map_mono_arr (Ob.mono_inr (X := X) (Y := Y)) hv]

end Charge

namespace Arr

open Cut

variable {f g h : C.Arr}

theorem Mono.cancel (m : h.Mono) (mf : f.tgt = h.src) (mg : g.tgt = h.src)
    (e : h.comp f = h.comp g) : f = g :=
  Arr.ext_mem ⟨by simpa only [Arr.src_comp] using congrArg Arr.src e, mf.trans mg.symm⟩
    (fun x _ => m.inj (mf ▸ f.apply_mem x) (mg ▸ g.apply_mem x)
      (congrArg (fun a : C.Arr => a x) e))

theorem Epi.cancel (epi : h.Epi) (mf : h.tgt = f.src) (mg : h.tgt = g.src)
    (e : f.comp h = g.comp h) : f = g := by
  apply Arr.ext_mem ⟨mf.symm.trans mg, by simpa only [Arr.tgt_comp] using congrArg Arr.tgt e⟩
  rw [← mf]
  intro y hy
  obtain ⟨x, _, rfl⟩ := epi.surj hy
  exact congrArg (fun a : C.Arr => a x) e

theorem Mono.cancel_iff (m : h.Mono) (mf : f.tgt = h.src) (mg : g.tgt = h.src) :
    h.comp f = h.comp g ↔ f = g :=
  ⟨m.cancel mf mg, by rintro rfl; rfl⟩

theorem Epi.cancel_iff (epi : h.Epi) (mf : h.tgt = f.src) (mg : h.tgt = g.src) :
    f.comp h = g.comp h ↔ f = g :=
  ⟨epi.cancel mf mg, by rintro rfl; rfl⟩

namespace Exact

open Arr

variable {f g h : C.Arr} {y : C.El}

theorem comp (p : Exact f g) : g.comp f = f.src.zero g.tgt :=
  (Arr.comp_eq_zero_iff p.mid).mpr p.eq.le

theorem apply_apply (p : Exact f g) (x : C.El) : g (f x) = 0 := by
  have h := congrArg (fun a : C.Arr => a x) (Exact.comp p)
  change g (f x) = (f.src.zero g.tgt) x at h
  exact h.trans (show (f.src.zero g.tgt) x = 0 from rfl)

theorem lift (p : Exact f g) (hy : y ∈ g.src.full) (h : g y = 0) :
    ∃ x ∈ f.src.full, f x = y :=
  Arr.mem_im.mp (p.eq.symm ▸ Arr.mem_ker.mpr ⟨hy, h⟩)

theorem of_el (mid : f.tgt = g.src)
    (zero : ∀ x ∈ f.src.full, g (f x) = 0)
    (lift : ∀ y ∈ g.src.full, g y = 0 → ∃ x ∈ f.src.full, f x = y) :
    Exact f g := by
  refine ⟨mid, Cut.ext fun y => ?_⟩
  rw [Arr.mem_im, Arr.mem_ker]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨mid ▸ f.apply_mem x, zero _ hx⟩,
    fun h => lift _ h.1 h.2⟩

theorem pre (p : Exact f g) (epi : h.Epi) (mid : h.tgt = f.src) :
    Exact (f.comp h) g :=
  ⟨p.mid, (epi.im_comp mid).trans p.eq⟩

theorem post (p : Exact f g) (mono : h.Mono) (mid : g.tgt = h.src) :
    Exact f (h.comp g) :=
  ⟨p.mid, p.eq.trans (mono.ker_comp mid).symm⟩

end Exact

end Arr

namespace Ob

variable [C.Length]
variable {X Y : C.Ob} {U V : C.Cut}

theorem rk_plus (X Y : C.Ob) : Ob.rk (X.plus Y) = Ob.rk X + Ob.rk Y :=
  (Length.charge C).obj_plus X Y

theorem len_box (X Y : C.Ob) (U V : C.Cut) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (X.box Y U V) = len U + len V :=
  (Length.charge C).box X Y U V hu hv

theorem rk_sub [C.Reg] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full) :
    Ob.rk (X.sub U) = len U :=
  (Length.charge C).obj_sub X U hu

theorem len_comap_incl [C.Reg] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full) (V : C.Cut) :
    len ((X.incl U).comap V) = len (U ⊓ V) :=
  (Length.charge C).comap_incl X U hu V

theorem rk_quot [C.Coker] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full) :
    Ob.rk (X.quot U) = Ob.rk X - len U :=
  (Length.charge C).obj_quot X U hu

theorem len_map_proj [C.Coker] (X : C.Ob) (U : C.Cut) (hu : U ≤ X.full)
    (V : C.Cut) (hv : V ≤ X.full) :
    len ((X.proj U).map V) = gap V U :=
  (Length.charge C).map_proj X U hu V hv

theorem rk_cell_gap [C.Ab] (X : C.Ob) (U : C.Cut) (V : C.Cut) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = gap V U :=
  (Length.charge C).cell_gap X U V hv

theorem rk_cell [C.Ab] (X : C.Ob) (U : C.Cut) (V : C.Cut)
    (h : U ≤ V) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = len V - len U :=
  (Length.charge C).obj_cell X U V h hv

end Ob

variable [C.Length]

namespace Arr

variable {f : C.Arr}

@[simp] theorem len_graph (f : C.Arr) : len f.graph = Ob.rk f.src :=
  (Length.charge C).graph f

end Arr

end Conjectures.Bsd.SeedC03.Sheet
