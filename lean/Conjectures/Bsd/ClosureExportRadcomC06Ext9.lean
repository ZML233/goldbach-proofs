import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext8

/-!
BSD desk C06Ext9: third slice of the Cat/UP split.
Cat.Cancel adapted core (mono/epi/iso, cancellation-free order/comp API,
ker/im composition, map/comap reflection), Cat.ImageAdd minus ker_sub_eq
(neg/add/sub image and inverse-image inequalities), and the Cat.Length.Arr
subset that does not need graphs or ker_sub_eq (arr_neg, len_neg, len_add_le,
len_sub_le). Cat.Box/Cat.Sub/Cat.Graph lemmas and the Box/Sub/Coker/Ab part of
Cat.Length.Basic stay out of scope; see REPORT for the measured gap list.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic units j and i satisfy j * i = -k. -/
theorem ClosureExportRadcomC06Ext9 :
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ = -⟨0, 0, 0, 1⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {C : Sheet}

namespace Ob

variable {X : C.Ob}

theorem mono_id (X : C.Ob) : X.id.Mono := ker_id X
theorem epi_id (X : C.Ob) : X.id.Epi := im_id X
theorem iso_id (X : C.Ob) : X.id.Iso := ⟨mono_id X, epi_id X⟩

end Ob

namespace Arr

open Cut

variable {f g h : C.Arr} {U V W : C.Cut} {x y z : C.El}

theorem mono_iff :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => Cut.mem_bot.mp (Cut.mem_of_le (le_of_eq h) (mem_ker.mpr ⟨hx, e⟩)),
   fun h => bot_unique fun _ hx => Cut.mem_bot.mpr (h hx.1 hx.2)⟩

theorem Mono.inj (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp <| mono_iff.mp m (Cut.sub_mem _ hx hy)
    (by rw [f.run.map_sub, e, sub_self])

theorem Mono.inj_iff (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full) :
    f x = f y ↔ x = y :=
  ⟨m.inj hx hy, congrArg f.run⟩

theorem Mono.ker (m : f.Mono) : f.ker = ⊥ := m

theorem epi_iff :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => mem_im.mp (Cut.mem_of_le (ge_of_eq e) hy),
   fun h => le_antisymm f.im_le_full (fun _ hy => mem_im.mpr (h hy))⟩

theorem Epi.surj (e : f.Epi) (hy : y ∈ f.tgt.full) : ∃ x ∈ f.src.full, f x = y :=
  epi_iff.mp e hy

theorem Epi.im (e : f.Epi) : f.im = f.tgt.full := e

theorem Iso.mono (i : f.Iso) : f.Mono := i.1
theorem Iso.epi (i : f.Iso) : f.Epi := i.2

theorem ker_le_ker_comp (g f : C.Arr) : f.ker ≤ (g.comp f).ker := by
  intro x hx
  obtain ⟨hx, e⟩ := mem_ker.mp hx
  exact mem_ker.mpr ⟨hx, by rw [comp_apply, e, map_zero]⟩

theorem Mono.of_comp (m : (g.comp f).Mono) : f.Mono :=
  bot_unique ((ker_le_ker_comp g f).trans (le_of_eq m))

theorem Epi.of_comp (e : (g.comp f).Epi) : g.Epi :=
  le_antisymm g.im_le_full ((ge_of_eq e).trans (im_comp_le_im g f))

theorem Mono.ker_comp (m : g.Mono) (mid : f.tgt = g.src) :
    (g.comp f).ker = f.ker := by
  rw [Arr.ker_comp mid, m, comap_bot]

theorem Epi.im_comp (e : f.Epi) (mid : f.tgt = g.src) :
    (g.comp f).im = g.im := by
  rw [Arr.im_comp, e, mid, map_full rfl]

theorem Mono.comp (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    (g.comp f).Mono := (Mono.ker_comp mg mid).trans mf

theorem Epi.comp (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    (g.comp f).Epi := (Epi.im_comp ef mid).trans eg

theorem Iso.comp (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    (g.comp f).Iso :=
  ⟨Mono.comp ig.1 i.1 mid, Epi.comp ig.2 i.2 mid⟩

theorem Mono.comap_map (m : f.Mono) (h : U ≤ f.src.full) :
    f.comap (f.map U) = U :=
  comap_map_of_le ((le_of_eq m).trans bot_le) h

theorem Epi.map_comap (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.map (f.comap U) = U :=
  map_comap_of_le (h.trans (ge_of_eq e))

theorem Mono.map_le_map_iff (m : f.Mono) (h : U ≤ f.src.full) :
    f.map U ≤ f.map V ↔ U ≤ V := by
  rw [map_le_iff_le_comap h]
  have hc : f.comap (f.map V) = f.ker ⊔ (V ⊓ f.src.full) := Arr.comap_map f V
  rw [hc, m, bot_sup_eq, le_inf_iff, and_iff_left h]

theorem Epi.comap_le_comap_iff (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.comap U ≤ f.comap V ↔ U ≤ V := by
  rw [← map_le_iff_le_comap (comap_le_full ..), Epi.map_comap e h]

theorem Mono.map_inj (m : f.Mono) (hu : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    f.map U = f.map V ↔ U = V := by
  rw [le_antisymm_iff, Mono.map_le_map_iff m hu, Mono.map_le_map_iff m hv,
    ← le_antisymm_iff]

theorem Epi.comap_inj (e : f.Epi) (hu : U ≤ f.tgt.full) (hv : V ≤ f.tgt.full) :
    f.comap U = f.comap V ↔ U = V := by
  rw [le_antisymm_iff, Epi.comap_le_comap_iff e hu, Epi.comap_le_comap_iff e hv,
    ← le_antisymm_iff]

theorem Mono.map_inf (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V :=
  Arr.map_inf ((le_of_eq m).trans bot_le) U

theorem Epi.comap_sup (e : f.Epi) (U V : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  rw [← Arr.comap_inf_tgt, Cut.sup_inf_full_distrib,
    Arr.comap_sup (f := f) (h := by rw [e]; exact inf_le_right)
      (U := U ⊓ f.tgt.full) (V := V ⊓ f.tgt.full),
    Arr.comap_inf_tgt, Arr.comap_inf_tgt]

theorem Mono.apply_mem_map_iff (m : f.Mono) (hx : x ∈ f.src.full) :
    f x ∈ f.map U ↔ x ∈ U := by
  have hc := (mem_comap (x := x) (f := f) (U := f.map U))
  rw [Arr.comap_map, m, bot_sup_eq, Cut.mem_inf, and_iff_left hx, and_iff_right hx] at hc
  exact hc.symm

theorem mono_of_left_inv (e : g.comp f = f.src.id) : f.Mono :=
  Mono.of_comp (g := g) (by rw [e]; exact Ob.mono_id _)

theorem epi_of_right_inv (e : f.comp g = f.tgt.id) : f.Epi :=
  Epi.of_comp (f := g) (by rw [e]; exact Ob.epi_id _)

theorem map_neg_arr (f : C.Arr) (U : C.Cut) : (-f).map U = f.map U := by
  apply le_antisymm
  · exact map_le_iff.mpr fun _ hx => (f.map U).neg_mem (f.mem_map_of_mem hx)
  · exact map_le_iff.mpr fun _ hx => Cut.neg_mem_iff.mp ((-f).mem_map_of_mem hx)

theorem comap_neg_arr (f : C.Arr) (U : C.Cut) : (-f).comap U = f.comap U := by
  apply Cut.ext
  intro x
  simp [mem_comap, neg_apply, Cut.neg_mem_iff, src_neg]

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

end Arr

namespace Charge

variable {C : Sheet} (q : C.Charge)

theorem arr_neg (f : C.Arr) : q.arr (-f) = q.arr f :=
  congrArg q (Arr.im_neg f)

end Charge

namespace Arr

variable [C.Length]

theorem len_neg (f : C.Arr) : len (-f) = len f :=
  (Length.charge C).arr_neg f

theorem len_add_le (f g : C.Arr) : len (f + g) ≤ len f + len g :=
  (len_mono (im_add_le ..)).trans (Cut.len_sup_le ..)

theorem len_sub_le (f g : C.Arr) : len (f - g) ≤ len f + len g :=
  (len_mono (im_sub_le ..)).trans (Cut.len_sup_le ..)

end Arr

end Conjectures.Bsd.SeedC03.Sheet
