import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext7

/-!
BSD desk C06Ext8: second slice of the Cat/UP split.
Cut.extend (join extension from fiber cuts), the IsModularLattice instance on
C.Cut, the non-Box/non-Sub core of Cat.Length.Basic (Charge and Length
formulas, exactness, contractivity, Ranked zero tests), and Cat.Length.MapDefs
(Preserves, LengthPreserving). Cat.Length/Arr and full Basic (Box/Sub/Coker/Ab
lemma layer), Cat.Box/Cat.Sub, Cat.Graph/Cat.Cancel remain out of scope; see
REPORT for the measured gap list.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic units i and k satisfy i * k = -j. -/
theorem ClosureExportRadcomC06Ext8 :
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 0, 1⟩ = -⟨0, 0, 1, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

namespace Cut

variable {C : Sheet} {U V W : C.Cut} {x y z : C.El}

instance (C : Sheet) : IsModularLattice C.Cut where
  sup_inf_le_assoc_of_le := by
    intro U V W h x hx
    obtain ⟨hx, hxW⟩ := mem_inf.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    refine add_mem_sup hy ⟨hz, ?_⟩
    have hsub : (y + z) - y = z := by abel
    rw [← hsub]
    exact W.sub_mem hxW (h hy)

section Extend

variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (f : C.Ob → C.Cut → L)

/-- Join extension from fiber cuts; the data on X are only used on cuts <= X.full. -/
def extend (U : C.Cut) : L :=
  U.support.sup fun X => f X (U ⊓ X.full)

@[simp] theorem extend_bot : extend f ⊥ = ⊥ := by
  rw [extend, support_bot, Finset.sup_empty]

theorem extend_le (h : ∀ X, f X ⊥ = ⊥) {U : C.Cut} {l : L} :
    extend f U ≤ l ↔ ∀ X, f X (U ⊓ X.full) ≤ l := by
  rw [extend, Finset.sup_le_iff]
  refine ⟨fun h' X => ?_, fun h' X _ => h' X⟩
  by_cases hx : X ∈ U.support
  · exact h' X hx
  rw [not_mem_support.mp hx, h]
  exact bot_le

theorem extend_single (h : ∀ X, f X ⊥ = ⊥) (X : C.Ob) {U : C.Cut} (hu : U ≤ X.full) :
    extend f U = f X U := by
  apply le_antisymm
  · rw [extend_le f h]
    intro Y
    by_cases he : X = Y
    · subst Y
      rw [inf_of_le_left hu]
    · rw [inf_full_ne hu he, h]
      exact bot_le
  · simpa only [inf_of_le_left hu] using (extend_le f h (U := U)).mp le_rfl X

theorem extend_sup (h : ∀ X, f X ⊥ = ⊥)
    (hm : ∀ (X : C.Ob) U V, U ≤ X.full → V ≤ X.full →
      f X (U ⊔ V) = f X U ⊔ f X V)
    (U V : C.Cut) : extend f (U ⊔ V) = extend f U ⊔ extend f V := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff, extend_le f h, extend_le f h, extend_le f h, ← forall_and]
  apply forall_congr'
  intro X
  rw [sup_inf_full_distrib, hm _ _ _ inf_le_right inf_le_right, sup_le_iff]

end Extend

end Cut

namespace Arr

variable {C : Sheet} {f g : C.Arr}

/-- Image of a composite is bounded by the image of the first arrow. -/
theorem im_comp_le_im (g f : C.Arr) : (g.comp f).im ≤ g.im := by
  rw [im_comp]
  exact g.map_le_im f.im

end Arr

namespace Charge

variable {C : Sheet} (q : C.Charge)

open Arr

variable {f g : C.Arr} {U V : C.Cut} {X Y : C.Ob}

theorem full (X : C.Ob) : q X.full = q.obj X := rfl

theorem im (f : C.Arr) : q f.im = q.arr f := rfl

theorem obj_zero : q.obj 0 = 0 := by
  show q (0 : C.Ob).full = 0
  rw [Ob.full_zero]
  exact q.zero

theorem arr_zero (X Y : C.Ob) : q.arr (X.zero Y) = 0 := by
  show q (X.zero Y).im = 0
  rw [Ob.im_zero]
  exact q.zero

theorem arr_id (X : C.Ob) : q.arr X.id = q.obj X := by
  show q X.id.im = q X.full
  rw [Ob.im_id]

theorem sup {U V : C.Cut} (h : Disjoint U V) : q (U ⊔ V) = q U + q V := by
  simpa [h.eq_bot, q.zero] using q.val U V

theorem arr_add_ker (f : C.Arr) : q.arr f + q f.ker = q.obj f.src := by
  change q (f.map f.src.full) + q f.ker = q f.src.full
  simpa [inf_eq_right.mpr f.ker_le_full] using q.map f le_rfl

theorem map_eq_gap {f : C.Arr} {U : C.Cut} (h : U ≤ f.src.full) : q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (q.map f h)

theorem gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  unfold Charge.gap
  linarith [q.val U V]

theorem gap_map (f : C.Arr) {U : C.Cut} (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  rw [Charge.gap, ← map_inf_comap, q.map_eq_gap h, q.map_eq_gap (inf_le_left.trans h)]
  unfold Charge.gap
  rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]
  abel

theorem comap (f : C.Arr) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) + q f.ker := by
  simpa [Arr.map_comap, inf_eq_right.mpr (f.ker_le_comap V)] using
    (q.map f (f.comap_le_full V)).symm

theorem map_mono_arr (m : f.Mono) (h : U ≤ f.src.full) : q (f.map U) = q U := by
  have hm : f.ker = ⊥ := m
  simpa [hm, q.zero] using q.map f h

theorem comap_mono_arr (m : f.Mono) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) := by
  rw [q.comap, m, q.zero, add_zero]

theorem arr_mono (m : f.Mono) : q.arr f = q.obj f.src :=
  q.map_mono_arr m le_rfl

theorem arr_epi (e : f.Epi) : q.arr f = q.obj f.tgt := by
  rw [Charge.arr, Charge.obj, e]

theorem obj_iso (i : f.Iso) : q.obj f.src = q.obj f.tgt :=
  (q.arr_mono i.1).symm.trans (q.arr_epi i.2)

theorem arr_comp_mono (m : g.Mono) (h : f.tgt = g.src) : q.arr (g.comp f) = q.arr f := by
  rw [Charge.arr, im_comp, q.map_mono_arr m (h ▸ f.im_le_full)]
  rfl

theorem arr_comp_epi (e : f.Epi) (h : f.tgt = g.src) : q.arr (g.comp f) = q.arr g := by
  rw [Charge.arr, im_comp, e, h]
  rfl

theorem exact (h : Exact f g) : q.obj f.tgt = q.arr f + q.arr g := by
  rw [h.mid, add_comm, ← q.arr_add_ker, ← h.eq, q.im]

theorem shortExact (h : ShortExact f g) : q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  rw [q.exact h.toExact, q.arr_mono h.mono, q.arr_epi h.epi]

end Charge

variable {C : Sheet}

section Len

variable [C.Length]
variable {f g : C.Arr}

namespace Ob

variable {X Y : C.Ob}

theorem rk_zero : (0 : C.Ob).rk = 0 :=
  (Length.charge C).obj_zero

@[simp] theorem len_zero (X Y : C.Ob) : len (X.zero Y) = 0 :=
  (Length.charge C).arr_zero X Y

@[simp] theorem len_id (X : C.Ob) : len X.id = X.rk :=
  (Length.charge C).arr_id X

end Ob

namespace Cut

variable {U V : C.Cut}

theorem len_sup (h : Disjoint U V) : len (U ⊔ V) = len U + len V :=
  (Length.charge C).sup h

theorem len_sup_le (U V : C.Cut) : len (U ⊔ V) ≤ len U + len V := by
  rw [← len_val]
  exact le_add_of_nonneg_left (Cut.len_nonneg _)

end Cut

namespace Arr

theorem len_add_ker (f : C.Arr) : len f + len f.ker = f.src.rk :=
  (Length.charge C).arr_add_ker f

theorem len_map {f : C.Arr} {U : C.Cut} (h : U ≤ f.src.full) : len (f.map U) = gap U f.ker :=
  (Length.charge C).map_eq_gap h

theorem gap_map (f : C.Arr) {U : C.Cut} (h : U ≤ f.src.full) (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  (Length.charge C).gap_map f h V

theorem len_comap (f : C.Arr) (V : C.Cut) : len (f.comap V) = len (f.im ⊓ V) + len f.ker :=
  (Length.charge C).comap f V

theorem Mono.len_map (m : f.Mono) {U : C.Cut} (h : U ≤ f.src.full) : len (f.map U) = len U :=
  (Length.charge C).map_mono_arr m h

theorem Mono.len_comap (m : f.Mono) (V : C.Cut) : len (f.comap V) = len (f.im ⊓ V) :=
  (Length.charge C).comap_mono_arr m V

theorem Mono.len_eq (m : f.Mono) : len f = f.src.rk :=
  (Length.charge C).arr_mono m

theorem Epi.len_eq (e : f.Epi) : len f = f.tgt.rk :=
  (Length.charge C).arr_epi e

theorem Iso.rk_eq (i : f.Iso) : f.src.rk = f.tgt.rk :=
  (Length.charge C).obj_iso i

theorem Mono.len_comp (m : g.Mono) (h : f.tgt = g.src) : len (g.comp f) = len f :=
  (Length.charge C).arr_comp_mono m h

theorem Epi.len_comp (e : f.Epi) (h : f.tgt = g.src) : len (g.comp f) = len g :=
  (Length.charge C).arr_comp_epi e h

theorem len_map_le (f : C.Arr) (U : C.Cut) : len (f.map U) ≤ len U := by
  rw [← map_inf_src, len_map inf_le_right, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono inf_le_left)

theorem len_le_src (f : C.Arr) : len f ≤ f.src.rk := f.len_map_le _

theorem len_le_tgt (f : C.Arr) : len f ≤ f.tgt.rk := len_mono f.im_le_full

theorem Mono.rk_le (m : f.Mono) : f.src.rk ≤ f.tgt.rk :=
  (Mono.len_eq m) ▸ f.len_le_tgt

theorem Epi.rk_le (e : f.Epi) : f.tgt.rk ≤ f.src.rk :=
  (Epi.len_eq e) ▸ f.len_le_src

theorem len_comp_le_left (g f : C.Arr) : len (g.comp f) ≤ len g :=
  len_mono (im_comp_le_im g f)

theorem len_comp_le_right (g f : C.Arr) : len (g.comp f) ≤ len f := by
  rw [← Arr.len_im, im_comp]
  exact g.len_map_le _

theorem gap_map_le (f : C.Arr) (U V : C.Cut) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  rw [← f.map_inf_src U, f.gap_map inf_le_right]
  apply le_trans _ (gap_inf_right_le U V f.src.full)
  exact gap_anti_right _ (map_le_iff_inf_le_comap.mp le_rfl)

theorem gap_comap_le (f : C.Arr) (U V : C.Cut) :
    gap (f.comap U) (f.comap V) ≤ gap U V := by
  rw [← f.gap_map (comap_le_full ..), Arr.map_comap]
  exact gap_mono_left inf_le_right _

theorem dist_map_le (f : C.Arr) (U V : C.Cut) : dist (f.map U) (f.map V) ≤ dist U V := add_le_add (f.gap_map_le U V) (f.gap_map_le V U)

theorem dist_comap_le (f : C.Arr) (U V : C.Cut) : dist (f.comap U) (f.comap V) ≤ dist U V := add_le_add (f.gap_comap_le U V) (f.gap_comap_le V U)

theorem lipschitz_map (f : C.Arr) : LipschitzWith 1 f.map :=
  .of_dist_le_mul fun U V => by simpa using f.dist_map_le U V

theorem lipschitz_comap (f : C.Arr) : LipschitzWith 1 f.comap :=
  .of_dist_le_mul fun U V => by simpa using f.dist_comap_le U V

theorem continuous_map (f : C.Arr) : Continuous f.map :=
  f.lipschitz_map.continuous

theorem continuous_comap (f : C.Arr) : Continuous f.comap :=
  f.lipschitz_comap.continuous

end Arr

theorem Exact.rk_eq (h : Exact f g) : f.tgt.rk = len f + len g :=
  (Length.charge C).exact h

theorem ShortExact.rk_eq (h : ShortExact f g) : f.tgt.rk = f.src.rk + g.tgt.rk :=
  (Length.charge C).shortExact h

end Len

section Ranked

variable [C.Length] [C.Ranked]
variable {U V : C.Cut} {X : C.Ob} {f : C.Arr}

namespace Cut

theorem len_eq_zero : len U = 0 ↔ U = ⊥ := by
  rw [← Cut.len_bot (C := C)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg len⟩

end Cut

namespace Ob

theorem rk_eq_zero : X.rk = 0 ↔ X.full = ⊥ := Cut.len_eq_zero

end Ob

namespace Arr

theorem len_eq_zero : len f = 0 ↔ f = f.src.zero f.tgt :=
  Cut.len_eq_zero.trans (eq_zero_iff_im f.on_self).symm

theorem mono_of_le (h : f.src.rk ≤ len f) : f.Mono := by
  rw [← f.len_add_ker, add_le_iff_nonpos_right] at h
  exact Cut.len_eq_zero.mp (le_antisymm h f.ker.len_nonneg)

theorem epi_of_le (h : f.tgt.rk ≤ len f) : f.Epi :=
  eq_of_len f.im_le_full h

theorem mono_iff_len : f.Mono ↔ len f = f.src.rk :=
  ⟨Mono.len_eq, fun h => mono_of_le h.ge⟩

theorem epi_iff_len : f.Epi ↔ len f = f.tgt.rk :=
  ⟨Epi.len_eq, fun h => epi_of_le h.ge⟩

theorem Mono.iso_of_le (m : f.Mono) (h : f.tgt.rk ≤ f.src.rk) : f.Iso :=
  ⟨m, epi_of_le ((Mono.len_eq m).symm ▸ h)⟩

theorem Epi.iso_of_le (e : f.Epi) (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨mono_of_le ((Epi.len_eq e).symm ▸ h), e⟩

end Arr

end Ranked

namespace Map

variable {C D : Sheet} (F : C.Map D) [F.PP]

/-- The map preserves the given charges on cuts on objects in its domain. -/
def Preserves (q : C.Charge) (r : D.Charge) : Prop :=
  ∀ ⦃X U⦄, F.Dom X → U ≤ X.full → r (F.cut U) = q U

/-- The map preserves length on cuts on objects in its domain. -/
class LengthPreserving [C.Length] [D.Length] : Prop where
  len_cut {X U} : F.Dom X → U ≤ X.full → len (F.cut U) = len U

end Map

end Conjectures.Bsd.SeedC03.Sheet
