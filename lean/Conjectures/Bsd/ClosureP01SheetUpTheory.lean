import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Bsd.ClosureP01SheetUpTheory.Builder

noncomputable section

section P01LengthBasic

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {f g : C.Arr} {U V : C.Cut} {X Y : C.Ob}

namespace Charge
variable (q : C.Charge)
open Arr

@[simp] theorem valueAtBottom : q (⊥ : C.Cut) = 0 := q.zero

theorem full (X : C.Ob) : q X.full = q.obj X := rfl
theorem im (f : C.Arr) : q f.im = q.arr f := rfl

@[simp] theorem obj_zero : q.obj 0 = 0 := by simp [obj]
@[simp] theorem arr_zero (X Y : C.Ob) : q.arr (X.zero Y) = 0 := by simp [arr]
@[simp] theorem arr_id (X : C.Ob) : q.arr X.id = q.obj X := by simp [arr, obj]

theorem sup (h : Disjoint U V) : q (U ⊔ V) = q U + q V := by
  simpa [h.eq_bot] using q.val U V

theorem arr_add_ker (f : C.Arr) : q.arr f + q f.ker = q.obj f.src := by
  simpa [arr, obj, inf_eq_right.mpr f.ker_le_full] using q.map f le_rfl

theorem map_eq_gap (h : U ≤ f.src.full) : q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (q.map f h)

theorem gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  unfold gap; linarith [q.val U V]

theorem gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  rw [gap, ← map_inf_comap, q.map_eq_gap h, q.map_eq_gap (inf_le_left.trans h)]
  unfold gap
  rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]
  abel

theorem comap (f : C.Arr) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) + q f.ker := by
  simpa [map_comap, inf_eq_right.mpr (f.ker_le_comap V)] using
    (q.map f (f.comap_le_full V)).symm

theorem map_mono_arr (m : f.Mono) (h : U ≤ f.src.full) : q (f.map U) = q U := by
  simpa [m.ker] using q.map f h

theorem comap_mono_arr (m : f.Mono) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) := by
  rw [q.comap, m.ker, q.zero, add_zero]

theorem arr_mono (m : f.Mono) : q.arr f = q.obj f.src :=
  q.map_mono_arr m le_rfl

theorem arr_epi (e : f.Epi) : q.arr f = q.obj f.tgt := by
  rw [arr, e.im, q.full]

theorem obj_iso (i : f.Iso) : q.obj f.src = q.obj f.tgt :=
  (q.arr_mono i.mono).symm.trans (q.arr_epi i.epi)

theorem arr_comp_mono (m : g.Mono) (h : f.tgt = g.src) : q.arr ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) = q.arr f := by
  rw [arr, im_comp, q.map_mono_arr m (h ▸ f.im_le_full), q.im]

theorem arr_comp_epi (e : f.Epi) (h : f.tgt = g.src) : q.arr ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) = q.arr g := by
  rw [arr, e.im_comp h, q.im]

theorem exact (h : Exact f g) : q.obj f.tgt = q.arr f + q.arr g := by
  rw [h.mid, add_comm, ← q.arr_add_ker, ← h.eq, q.im]

theorem shortExact (h : ShortExact f g) : q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  rw [q.exact h.toExact, q.arr_mono h.mono, q.arr_epi h.epi]

@[simp] theorem obj_plus (X Y : C.Ob) : q.obj ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) = q.obj X + q.obj Y :=
  q.shortExact (X.shortExact_inl_snd Y)

theorem box (hu : U ≤ X.full) (hv : V ≤ Y.full) : q (X.box Y U V) = q U + q V := by
  rw [Ob.box, q.sup ((X.disjoint_im_inl_inr Y).mono (map_le_im ..) (map_le_im ..)),
    q.map_mono_arr (X.mono_inl Y) hu, q.map_mono_arr (X.mono_inr Y) hv]

@[simp] theorem arr_plus (f g : C.Arr) : q.arr ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) = q.arr f + q.arr g := by
  rw [arr, im_plus, q.box f.im_le_full g.im_le_full, q.im, q.im]

@[simp] theorem graph (f : C.Arr) : q f.graph = q.obj f.src :=
  q.arr_mono (f.src.mono_id.pair_left f)

theorem obj_sub [C.Reg] (hu : U ≤ X.full) : q.obj (X.sub U) = q U := by
  simpa [arr, Ob.im_incl hu] using (q.arr_mono (X.mono_incl U)).symm

theorem comap_incl [C.Reg] (hu : U ≤ X.full) (V : C.Cut) :
    q ((X.incl U).comap V) = q (U ⊓ V) := by
  rw [q.comap_mono_arr (X.mono_incl U), Ob.im_incl hu]

theorem obj_quot [C.Coker] (hu : U ≤ X.full) :
    q.obj (X.quot U) = q.obj X - q U := by
  simpa [q.arr_epi (X.epi_proj U), Ob.ker_proj hu]
    using eq_sub_of_add_eq (q.arr_add_ker (X.proj U))

theorem map_proj [C.Coker] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    q ((X.proj U).map V) = q.gap V U := by
  rw [q.map_eq_gap (by simpa using hv), Ob.ker_proj hu]

theorem cell_gap [C.Ab] (U : C.Cut) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q.gap V U := by
  rw [Ob.cell, q.obj_quot (X := X.sub V) ((X.incl V).comap_le_full U), q.obj_sub hv, q.comap_incl hv, gap]

theorem obj_cell [C.Ab] (h : U ≤ V) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q V - q U := by
  rw [q.cell_gap U hv, gap, inf_eq_right.mpr h]

end Charge

variable [C.Length]

@[simp] theorem Ob.rk_zero : (0 : C.Ob).rk = 0 :=
  (Length.charge C).obj_zero

@[simp] theorem Ob.len_zero (X Y : C.Ob) : len (X.zero Y) = 0 :=
  (Length.charge C).arr_zero X Y

@[simp] theorem Ob.len_id (X : C.Ob) : len X.id = Ob.rk X :=
  (Length.charge C).arr_id X

theorem Cut.len_sup (h : Disjoint U V) : len (U ⊔ V) = len U + len V :=
  (Length.charge C).sup h

theorem Arr.len_add_ker (f : C.Arr) : len f + len f.ker = Ob.rk f.src :=
  (Length.charge C).arr_add_ker f

theorem Arr.len_map (h : U ≤ f.src.full) : len (f.map U) = gap U f.ker :=
  (Length.charge C).map_eq_gap h

theorem Arr.gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  (Length.charge C).gap_map f h V

theorem Arr.len_comap (f : C.Arr) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) + len f.ker :=
  (Length.charge C).comap f V

theorem Arr.Mono.len_map (m : f.Mono) (h : U ≤ f.src.full) : len (f.map U) = len U :=
  (Length.charge C).map_mono_arr m h

theorem Arr.Mono.len_comap (m : f.Mono) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) :=
  (Length.charge C).comap_mono_arr m V

theorem Arr.Mono.len_eq (m : f.Mono) : len f = Ob.rk f.src :=
  (Length.charge C).arr_mono m

theorem Arr.Epi.len_eq (e : f.Epi) : len f = Ob.rk f.tgt :=
  (Length.charge C).arr_epi e

theorem Arr.Iso.rk_eq (i : f.Iso) : Ob.rk f.src = Ob.rk f.tgt :=
  (Length.charge C).obj_iso i

theorem Arr.Mono.len_comp (m : g.Mono) (h : f.tgt = g.src) : len ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) = len f :=
  (Length.charge C).arr_comp_mono m h

theorem Arr.Epi.len_comp (e : f.Epi) (h : f.tgt = g.src) : len ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) = len g :=
  (Length.charge C).arr_comp_epi e h

theorem Exact.rk_eq (h : Exact f g) : Ob.rk f.tgt = len f + len g :=
  (Length.charge C).exact h

theorem ShortExact.rk_eq (h : ShortExact f g) : Ob.rk f.tgt = Ob.rk f.src + Ob.rk g.tgt :=
  (Length.charge C).shortExact h

@[simp] theorem Ob.rk_plus (X Y : C.Ob) : Ob.rk ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) = Ob.rk X + Ob.rk Y :=
  (Length.charge C).obj_plus X Y

theorem Ob.len_box (hu : U ≤ X.full) (hv : V ≤ Y.full) : len (X.box Y U V) = len U + len V :=
  (Length.charge C).box hu hv

@[simp] theorem Arr.len_plus (f g : C.Arr) : len ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) = len f + len g :=
  (Length.charge C).arr_plus f g

@[simp] theorem Arr.len_graph (f : C.Arr) : len f.graph = Ob.rk f.src :=
  (Length.charge C).graph f

theorem Ob.rk_sub [C.Reg] (hu : U ≤ X.full) : Ob.rk (X.sub U) = len U :=
  (Length.charge C).obj_sub hu

theorem Ob.len_comap_incl [C.Reg] (hu : U ≤ X.full) (V : C.Cut) :
    len ((X.incl U).comap V) = len (U ⊓ V) :=
  (Length.charge C).comap_incl hu V

theorem Ob.rk_quot [C.Coker] (hu : U ≤ X.full) :
    Ob.rk (X.quot U) = Ob.rk X - len U :=
  (Length.charge C).obj_quot hu

theorem Ob.len_map_proj [C.Coker] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    len ((X.proj U).map V) = gap V U :=
  (Length.charge C).map_proj hu hv

theorem Ob.rk_cell_gap [C.Ab] (U : C.Cut) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = gap V U :=
  (Length.charge C).cell_gap U hv

theorem Ob.rk_cell [C.Ab] (h : U ≤ V) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = len V - len U :=
  (Length.charge C).obj_cell h hv

theorem Cut.len_sup_le (U V : C.Cut) : len (U ⊔ V) ≤ len U + len V := by
  rw [← len_val]
  exact le_add_of_nonneg_left (Cut.len_nonneg _)

namespace Arr

theorem len_map_le (f : C.Arr) (U : C.Cut) : len (f.map U) ≤ len U := by
  rw [← map_inf_src, len_map inf_le_right, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono inf_le_left)

theorem len_le_src (f : C.Arr) : len f ≤ f.src.rk := f.len_map_le _

theorem len_le_tgt (f : C.Arr) : len f ≤ f.tgt.rk := len_mono f.im_le_full

theorem Mono.rk_le (m : f.Mono) : f.src.rk ≤ f.tgt.rk :=
  m.len_eq ▸ f.len_le_tgt

theorem Epi.rk_le (e : f.Epi) : f.tgt.rk ≤ f.src.rk :=
  e.len_eq ▸ f.len_le_src

theorem len_comp_le_left (g f : C.Arr) : len ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) ≤ len g :=
  len_mono (g.im_comp_le_im f)

theorem len_comp_le_right (g f : C.Arr) : len ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) ≤ len f := by
  rw [← len_im, im_comp]
  exact g.len_map_le _

theorem gap_map_le (f : C.Arr) (U V : C.Cut) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  rw [← f.map_inf_src U, f.gap_map inf_le_right]
  apply le_trans _ (gap_inf_right_le U V f.src.full)
  exact gap_anti_right _ (map_le_iff_inf_le_comap.mp le_rfl)

theorem gap_comap_le (f : C.Arr) (U V : C.Cut) :
    gap (f.comap U) (f.comap V) ≤ gap U V := by
  rw [← f.gap_map (comap_le_full ..), map_comap]
  exact gap_mono_left inf_le_right _

end Arr

variable [C.Ranked]

theorem Cut.len_eq_zero : len U = 0 ↔ U = ⊥ := by
  rw [← Cut.len_bot (C := C)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg len⟩

theorem Ob.rk_eq_zero : X.rk = 0 ↔ X.full = ⊥ := Cut.len_eq_zero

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
  ⟨m, epi_of_le (m.len_eq.symm ▸ h)⟩

theorem Epi.iso_of_le (e : f.Epi) (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨mono_of_le (e.len_eq.symm ▸ h), e⟩

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01LengthBasic

section P01LengthBuild

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

@[simp] theorem fiberSum_bot : fiberSum e ⊥ = 0 := by simp [fiberSum]

include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)

end Cut

namespace Charge
open Cut

section
variable (e : C.Ob → C.Cut → ℝ)
  (hv : ∀ X U V, U ≤ X.full → V ≤ X.full →
    e X (U ⊓ V) + e X (U ⊔ V) = e X U + e X V)
  (hm : ∀ (f : C.Arr) U, U ≤ f.src.full →
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)

include hm in
theorem zero_of_map (X : C.Ob) : e X ⊥ = 0 := by
  simpa using hm X.id ⊥ bot_le

def ofFiber : C.Charge where
  eval := fiberSum e
  zero := fiberSum_bot _
  val U V := fiberSum_val e (zero_of_map e hm) U V fun X =>
    hv X _ _ inf_le_right inf_le_right
  map f U h := by
    have hz := zero_of_map e hm
    rw [fiberSum_single e hz (f.map_le_full U),
      fiberSum_single e hz (inf_le_left.trans h), fiberSum_single e hz h, hm f U h]

variable {e hv hm}

theorem ofFiber_eval (hu : U ≤ X.full) : ofFiber e hv hm U = e X U :=
  fiberSum_single e (zero_of_map e hm) hu

@[simp] theorem ofFiber_obj (X : C.Ob) : (ofFiber e hv hm).obj X = e X X.full :=
  ofFiber_eval le_rfl

end

variable (q : C.Charge)

theorem finset_sup_fiber (s : Finset C.Ob) (A : C.Ob → C.Cut)
    (h : ∀ X, A X ≤ X.full) :
    q (s.sup A) = ∑ X ∈ s, q (A X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert X s hx ih =>
    have hd : Disjoint (A X) (s.sup A) := by
      refine Disjoint.mono_left (h X) (Disjoint.symm ?_)
      rw [disjoint_iff, finset_sup_inf_full_distrib]
      refine bot_unique (Finset.sup_le fun Y hy => ?_)
      exact (inf_full_ne (h Y) (ne_of_mem_of_not_mem hy hx)).le
    rw [Finset.sup_insert, q.sup hd, ih, Finset.sum_insert hx]

theorem eq_sum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    q U = ∑ X ∈ s, q (U ⊓ X.full) :=
  (congrArg q (sup_inf_full_of_subset h)).symm.trans
    (q.finset_sup_fiber _ _ fun _ => inf_le_right)

theorem eq_sum (U : C.Cut) : q U = ∑ X ∈ U.support, q (U ⊓ X.full) :=
  q.eq_sum_subset (Finset.Subset.refl _)

theorem ext_fiber {q r : C.Charge}
    (h : ∀ (X : C.Ob) U, U ≤ X.full → q U = r U) : q = r := by
  suffices q.eval = r.eval by
    cases q
    cases r
    congr

  funext U
  rw [q.eq_sum, r.eq_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _ inf_le_right

theorem ext_obj [C.Reg] {q r : C.Charge}
    (h : ∀ X, q.obj X = r.obj X) : q = r := by
  apply ext_fiber
  intro X U hu
  rw [← q.obj_sub hu, ← r.obj_sub hu, h]

theorem mono_of_fiber
    (h : ∀ (X : C.Ob) U V, U ≤ V → V ≤ X.full → q U ≤ q V) : Monotone q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv), q.eq_sum V]
  exact Finset.sum_le_sum (fun _ _ => h _ _ _ (inf_le_inf_right _ huv) inf_le_right)

theorem strict_of_fiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → q U < q V) : StrictMono q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv.le), q.eq_sum V]
  have hl (X : C.Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ huv.le
  apply Finset.sum_lt_sum
  · intro X _
    rcases (hl X).eq_or_lt with e | e
    · exact (congrArg q e).le
    · exact (h X _ _ e inf_le_right).le
  · obtain ⟨X, hx⟩ := not_forall.mp (mt eq_of_inf_full_eq huv.ne)
    have lt := lt_of_le_of_ne (hl X) hx
    exact ⟨X, mem_support.mpr ((bot_le.trans_lt lt).ne'), h X _ _ lt inf_le_right⟩

theorem mono_of_nonneg [C.Ab] (h : ∀ X, 0 ≤ q.obj X) : Monotone q := by
  apply q.mono_of_fiber
  intro X U V huv hv
  rw [← sub_nonneg, ← q.obj_cell huv hv]
  exact h _

theorem strict_of_pos [C.Ab]
    (h : ∀ X, X.full ≠ ⊥ → 0 < q.obj X) : StrictMono q := by
  apply q.strict_of_fiber
  intro X U V huv hv
  have hu := huv.le.trans hv
  let p := X.proj U
  have hm : p.map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by simpa [p] using hv)]
    simpa [p, Ob.ker_proj hu] using huv.not_ge
  have hq : q (p.map V) = q V - q U := by
    rw [show p = X.proj U from rfl, q.map_proj hu hv, gap, inf_of_le_right huv.le]
  rw [← sub_pos, ← hq, ← q.obj_sub (p.map_le_full V)]
  apply h
  intro hx
  apply hm
  have e := (p.tgt.incl (p.map V)).map_full (p.tgt.src_incl (p.map V))
  rw [hx, Arr.map_bot, Ob.im_incl (p.map_le_full V)] at e
  exact e.symm

abbrev toLength (h : Monotone q) : C.Length := ⟨q, h⟩

end Charge

variable [C.Length]

theorem Ranked.ofFiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → len U < len V) : C.Ranked :=
  ⟨(Length.charge C).strict_of_fiber h⟩

theorem Ranked.ofPos [C.Ab]
    (h : ∀ X : C.Ob, X.full ≠ ⊥ → 0 < X.rk) : C.Ranked :=
  ⟨(Length.charge C).strict_of_pos h⟩

theorem Cut.len_eq_sum (U : C.Cut) :
    len U = ∑ X ∈ U.support, len (U ⊓ X.full) :=
  (Length.charge C).eq_sum U

end Conjectures.Bsd.SeedC03.Sheet

end P01LengthBuild

section P01BuilderCharge

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr

namespace Wires
variable {C : Sheet}

theorem nullity (w : Wires C) (e : C.Ob → C.Cut → ℝ)
    (wire : ∀ f, w.Has f → ∀ U, U ≤ f.src.full →
      e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)
    (f : C.Arr) (U : C.Cut) (hu : U ≤ f.src.full) :
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  let L := V ⊓ a.comap U
  have le : L ≤ a.src.full := inf_le_left.trans h.full
  have A : a.map L = U := by
    rw [show L = _ from rfl, map_inf_comap, h.surj, inf_eq_right.mpr hu]
  have B : b.map L = f.map U := (h.map hu).symm
  have K : a.map (L ⊓ b.ker) = U ⊓ f.ker := by
    dsimp only [L]
    rw [inf_right_comm, map_inf_comap, inf_comm U, Arr.ker, ← h.comap]; rfl
  have Z : L ⊓ b.ker ⊓ a.ker = L ⊓ a.ker := by
    rw [inf_right_comm]
    exact inf_eq_left.mpr ((inf_le_inf inf_le_left le_rfl).trans h.ker)
  rw [← K, ← B, ← h.src, ← h.tgt, ← A]
  apply add_right_cancel (b := e a.src (L ⊓ a.ker))
  rw [wire a wa L le, add_assoc, ← Z, wire a wa _ (inf_le_left.trans le),
    h.mid, wire b wb L (h.mid ▸ le)]

end Wires

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)

structure Value (s : Seed P Cut) where
  val {A} : Cut A → ℝ
  modular {A} (x y : Cut A) : val (x ⊓ y) + val (x ⊔ y) = val x + val y
  nullity {A B} (f : Hom A B) (x : Cut A) :
    val (s.map f x) + val (x ⊓ s.comap f ⊥) = val x

namespace Display.Simulation
variable {F} (h : F.Simulation) (v : s.Value)

include h

theorem exists_charge : ∃ q : C.Charge, ∀ A (x : Cut A), q (F.cut x) = v.val x := by
  let e (X : C.Ob) (U : C.Cut) := v.val (h.back (h.label X) U)
  have cut {A} (x : Cut A) : e (F.obj A) (F.cut x) = v.val x := by
    unfold e; rw [label_obj, ExactCopy.back_cut]
  refine ⟨Charge.ofFiber e ?_ ?_, fun _ x =>
    (Charge.ofFiber_eval (F.cut_full x)).trans (cut x)⟩
  · intro X U V hu hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, ← F.cut_sup, cut, cut, cut, cut, v.modular]
  · apply h.wires.nullity
    rintro _ ⟨A,B,f,rfl⟩ U hu
    rw [F.src_arr] at hu
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [F.src_arr, F.tgt_arr, ← F.cut_map, F.ker_arr,
      ← F.cut_inf, cut, cut, cut, v.nullity]

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem exists_length (strict : ∀ A, StrictMono (v.val (A := A))) :
    ∃ _ : C.Length, C.Ranked ∧ ∀ A (x : Cut A), len (F.cut x) = v.val x := by
  obtain ⟨q,hq⟩ := h.exists_charge v
  have sq : StrictMono q := by
    apply q.strict_of_fiber
    intro X U V lt hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj (lt.le.trans hv)
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [lt_iff_le_not_ge, h.cut_le, h.cut_le, ← lt_iff_le_not_ge] at lt
    rw [hq,hq]
    exact strict A lt
  let l : C.Length := { toCharge := q, mono := sq.monotone }
  exact ⟨l, ⟨sq⟩, hq⟩

end Display.Simulation
end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderCharge

section P01UPBasic

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

section Fits

theorem Fits.of_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

theorem Fits.congr (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : Fits U Y :=
  hx.of_le (h.mono fun _ he => le_of_eq (congrArg _ he.symm))

theorem Fits.of_tendsto {r : ℝ} (h : Tendsto (fun i => (X i).rk) U (𝓝 r)) :
    Fits U X := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨b, h.eventually (ge_mem_nhds hb)⟩

theorem FitsArr.of_on (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (X i) (Y i))) :
    FitsArr U f :=
  ⟨hx.congr (h.mono fun _ hf => hf.src.symm), hy.congr (h.mono fun _ hf => hf.tgt.symm)⟩

theorem FitsArr.of_par (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    FitsArr U g := .of_on hf.src hf.tgt h

theorem FitsArr.congr (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    FitsArr U g := hf.of_par (h.mono fun _ he => he ▸ .refl _)

theorem FitsCut.congr (ha : FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

theorem fits_zero : Fits U (C := C) (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by rw [Ob.rk, Ob.full_zero, Cut.len_bot]⟩

theorem Fits.id (hx : Fits U X) : FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩

theorem Fits.zero (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩

theorem Fits.full (hx : Fits U X) : FitsCut U (fun i => (X i).full) :=
  .full hx

theorem Fits.cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    FitsCut U A := hx.full.mono h

theorem FitsArr.comp (hg : FitsArr U g) (hf : FitsArr U f) :
    FitsArr U (fun i => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g i) (f i))) := ⟨hf.src, hg.tgt⟩

theorem FitsArr.neg (hf : FitsArr U f) : FitsArr U (fun i => -f i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.add (hf : FitsArr U f) : FitsArr U (fun i => f i + g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.sub (hf : FitsArr U f) : FitsArr U (fun i => f i - g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsCut.bot : FitsCut U (C := C) (fun _ => ⊥) :=
  fits_zero.cut (.of_forall fun _ => bot_le)

theorem FitsCut.inf_left (hb : FitsCut U B) : FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (.of_forall fun _ => inf_le_right)

theorem FitsCut.inf_right (ha : FitsCut U A) : FitsCut U (fun i => A i ⊓ B i) :=
  ha.mono (.of_forall fun _ => inf_le_left)

theorem FitsArr.map (hf : FitsArr U f) : FitsCut U (fun i => (f i).map (A i)) :=
  hf.tgt.cut (.of_forall fun _ => Arr.map_le_full ..)

theorem FitsArr.comap (hf : FitsArr U f) : FitsCut U (fun i => (f i).comap (A i)) :=
  hf.src.cut (.of_forall fun _ => Arr.comap_le_full ..)

theorem FitsArr.ker (hf : FitsArr U f) : FitsCut U (fun i => (f i).ker) :=
  hf.comap (A := fun _ => ⊥)

theorem FitsArr.im (hf : FitsArr U f) : FitsCut U (fun i => (f i).im) :=
  hf.map (A := fun i => (f i).src.full)

end Fits
end Conjectures.Bsd.SeedC03.Sheet.UP

end P01UPBasic

section P01UPAlgebra

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

theorem Fits.of_mono (ht : Fits U (fun i => (f i).tgt))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    Fits U (fun i => (f i).src) :=
  ht.of_le (h.mono fun _ => Arr.Mono.rk_le)

theorem Fits.of_epi (hs : Fits U (fun i => (f i).src))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    Fits U (fun i => (f i).tgt) :=
  hs.of_le (h.mono fun _ => Arr.Epi.rk_le)

theorem Fits.plus (hx : Fits U X) (hy : Fits U Y) :
    Fits U (fun i => (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (X i) (Y i))) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x+y, (hx.and hy).mono fun i h => ?_⟩
  rw [Ob.rk_plus]
  exact add_le_add h.1 h.2

theorem Fits.fst (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).fst (Y i)) :=
  ⟨hx.plus hy, hx⟩

theorem Fits.snd (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).snd (Y i)) :=
  ⟨hx.plus hy, hy⟩

theorem Fits.inl (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inl (Y i)) :=
  ⟨hx, hx.plus hy⟩

theorem Fits.inr (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inr (Y i)) :=
  ⟨hy, hx.plus hy⟩

theorem FitsArr.plus (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (f i) (g i))) :=
  ⟨hf.src.plus hg.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.pair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).pair (g i)) :=
  ⟨hf.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.copair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).copair (g i)) :=
  ⟨hf.src.plus hg.src, hf.tgt⟩

theorem FitsArr.graph (hf : FitsArr U f) :
    FitsCut U (fun i => (f i).graph) :=
  (hf.src.id.pair hf).im

theorem Fits.box (hx : Fits U X) (hy : Fits U Y) :
    FitsCut U (fun i => (X i).box (Y i) (A i) (B i)) :=
  ((hx.inl hy).map (A := A)).sup ((hx.inr hy).map (A := B))

theorem FitsArr.inv (hf : FitsArr U f) :
    FitsArr U (fun i => (f i).inv) :=
  .of_on hf.tgt hf.src (.of_forall fun _ => ⟨Arr.src_inv _, Arr.tgt_inv _⟩)

theorem Fits.incl [∀ i, (C i).Reg] (hx : Fits U X) :
    FitsArr U (fun i => (X i).incl (A i)) := by
  have ht : Fits U (fun i => ((X i).incl (A i)).tgt) := by simpa only [Ob.tgt_incl]
  exact ⟨ht.of_mono (.of_forall fun _ => Ob.mono_incl ..), ht⟩

theorem Fits.sub [∀ i, (C i).Reg] (hx : Fits U X) :
    Fits U (fun i => (X i).sub (A i)) :=
  (hx.incl (A := A)).src

theorem Fits.proj [∀ i, (C i).Coker] (hx : Fits U X) :
    FitsArr U (fun i => (X i).proj (A i)) := by
  have hs : Fits U (fun i => ((X i).proj (A i)).src) := by simpa only [Ob.src_proj]
  exact ⟨hs, hs.of_epi (.of_forall fun _ => Ob.epi_proj ..)⟩

theorem Fits.quot [∀ i, (C i).Coker] (hx : Fits U X) :
    Fits U (fun i => (X i).quot (A i)) :=
  (hx.proj (A := A)).tgt

end Conjectures.Bsd.SeedC03.Sheet.UP

end P01UPAlgebra

section P01UPFitsCut

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

open Classical in
theorem FitsCut.cover (ha : FitsCut U A) :
    ∃ S : Finset (∀ i, (C i).Ob), (∀ X ∈ S, Fits U X) ∧
      ∀ᶠ i in (U : Filter ι), ∀ x ∈ (A i).support, ∃ X ∈ S, X i = x := by
  induction ha with
  | @full X hx =>
    refine ⟨{X}, by simpa using hx, .of_forall fun i x h => ⟨X, by simp, ?_⟩⟩
    exact (Finset.mem_singleton.mp (Cut.support_singleton le_rfl h)).symm
  | sup _ _ ih ik =>
    obtain ⟨S,s,c⟩ := ih
    obtain ⟨T,t,d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c,d] with i c d x h
    rw [Cut.support_sup, Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨X,hx,rfl⟩ := c x h
      exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X,hx,rfl⟩ := d x h
      exact ⟨X, Finset.mem_union_right _ hx, rfl⟩
  | mono _ h ih =>
    obtain ⟨S,s,c⟩ := ih
    refine ⟨S,s,?_⟩
    filter_upwards [c,h] with i c h x hx
    exact c x (Cut.support_mono h hx)

theorem FitsCut.induction_sup
    {p : ∀ A : ∀ i, (C i).Cut, FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full),
      p A (hx.cut h))
    (sup : ∀ A B (ha : FitsCut U A) (hb : FitsCut U B),
      p A ha → p B hb → p _ (ha.sup hb)) (ha : FitsCut U A) :
    p A ha := by
  classical
  obtain ⟨S,s,c⟩ := ha.cover
  let part (T : Finset (∀ i, (C i).Ob)) i := T.sup fun X => A i ⊓ (X i).full
  have aux (T) (ht : T ⊆ S) : ∃ h, p (part T) h := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [part, Finset.sup_empty]
      exact ⟨.bot, single _ _ fits_zero (.of_forall fun _ => bot_le)⟩
    | @insert X T _ ih =>
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨h,pT⟩ := ih ht.2
      simp only [part, Finset.sup_insert]
      have hX := s _ ht.1
      have hi := (hX.full.inf_left (A := A))
      exact ⟨hi.sup h, sup _ _ hi h (single _ _ hX (.of_forall fun _ => inf_le_right)) pT⟩
  obtain ⟨h,pS⟩ := aux S le_rfl
  let err (i : ι) := if part S i = A i then ⊥ else A i
  have eq : (fun i => part S i ⊔ err i) = A := by
    funext i
    unfold err
    split
    · simp [*]
    · exact sup_eq_right.mpr (Finset.sup_le fun _ _ => inf_le_left)
  have e : ∀ᶠ i in (U : Filter ι), err i ≤ (0 : (C i).Ob).full := by
    filter_upwards [c] with i c
    have h' : (A i).support ⊆ S.image (fun X => X i) := fun x hx =>
      Finset.mem_image.mpr (c x hx)
    have hi : part S i = A i := by
      simpa only [part, Finset.sup_image, Function.comp_def] using
        Cut.sup_inf_full_of_subset h'
    simp [err, hi]
  have z : ∃ h, p (fun i => part S i ⊔ err i) h :=
    ⟨h.sup (fits_zero.cut e), sup _ _ h (fits_zero.cut e) pS (single _ _ fits_zero e)⟩
  rw [eq] at z
  exact z.choose_spec

end Conjectures.Bsd.SeedC03.Sheet.UP

end P01UPFitsCut

section P01UPSeed

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP.Build

open Builder

section
variable {ι : Type*} (U : Ultrafilter ι) {α : ι → Type*}

def aeSetoid : Setoid (∀ i, α i) where
  r x y := ∀ᶠ i in (U : Filter ι), x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ p => p.1.trans p.2
  }

def normAE (x : ∀ i, α i) : ∀ i, α i :=
  (Quotient.mk (aeSetoid U) x).out

theorem normAE_eq (x : ∀ i, α i) :
    ∀ᶠ i in (U : Filter ι), normAE U x i = x i :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (aeSetoid U) x))

theorem normAE_congr {x y : ∀ i, α i} (h : ∀ᶠ i in (U : Filter ι), x i = y i) :
    normAE U x = normAE U y :=
  congrArg Quotient.out (Quotient.sound h)

theorem normAE_twice (x : ∀ i, α i) : normAE U (normAE U x) = normAE U x :=
  normAE_congr U (normAE_eq U x)

end

variable {ι : Type 1} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

variable (U C) in
structure Obj where
  rep : ∀ i, (C i).Ob
  fits : Fits U rep
  norm : normAE U rep = rep

variable {x y : Obj U C}

theorem Obj.ext (h : ∀ᶠ i in (U : Filter ι), x.rep i = y.rep i) : x = y := by
  have e := x.norm.symm.trans ((normAE_congr U h).trans y.norm)
  cases x; cases y; cases e; rfl

def obj (hx : Fits U X) : Obj U C :=
  ⟨normAE U X, hx.congr ((normAE_eq U X).mono fun _ => Eq.symm), normAE_twice ..⟩

theorem rep_obj (hx : Fits U X) : ∀ᶠ i in (U : Filter ι), (obj hx).rep i = X i :=
  normAE_eq ..

instance : Zero (Obj U C) := ⟨obj fits_zero⟩

def plus (x y : Obj U C) : Obj U C := obj (x.fits.plus y.fits)

theorem rep_plus (x y : Obj U C) :
    ∀ᶠ i in (U : Filter ι), (plus x y).rep i = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (x.rep i) (y.rep i)) :=
  rep_obj ..

structure Wire (x y : Obj U C) where
  rep : ∀ i, (C i).Arr
  host : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (rep i) (x.rep i) (y.rep i))
  norm : normAE U rep = rep

theorem Wire.ext {u v : Wire x y} (h : ∀ᶠ i in (U : Filter ι), u.rep i = v.rep i) :
    u = v := by
  have e := u.norm.symm.trans ((normAE_congr U h).trans v.norm)
  cases u; cases v; cases e; rfl

def wire (h : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (x.rep i) (y.rep i))) : Wire x y where
  rep := normAE U f
  host := by filter_upwards [h,normAE_eq U f] with i hi e; rwa [e]
  norm := normAE_twice ..

theorem rep_wire (h : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (x.rep i) (y.rep i))) :
    ∀ᶠ i in (U : Filter ι), (wire h).rep i = f i :=
  normAE_eq ..

instance : Zero (Wire x y) :=
  ⟨wire (f := fun i => (x.rep i).zero (y.rep i)) (.of_forall fun _ => ⟨rfl,rfl⟩)⟩

instance : Add (Wire x y) :=
  ⟨fun u v => wire (f := fun i => u.rep i + v.rep i)
    (u.host.mono fun _ p => ⟨p.src, p.tgt⟩)⟩

instance : Neg (Wire x y) :=
  ⟨fun u => wire (f := fun i => -u.rep i) (u.host.mono fun _ p => ⟨p.src, p.tgt⟩)⟩

theorem rep_zero (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (0 : Wire x y).rep i = (x.rep i).zero (y.rep i) :=
  rep_wire _

theorem rep_add (u v : Wire x y) :
    ∀ᶠ i in (U : Filter _), (u + v).rep i = u.rep i + v.rep i :=
  rep_wire _

theorem rep_neg (u : Wire x y) :
    ∀ᶠ i in (U : Filter _), (-u).rep i = -u.rep i :=
  rep_wire _

open Arr Ob

instance : AddCommGroup (Wire x y) := by
  refine { add_assoc := ?_, add_comm := ?_, add_zero := ?_, zero_add := ?_,
           neg_add_cancel := ?_, nsmul := nsmulRec, zsmul := zsmulRec }
  · intro u v w
    exact Wire.ext (by
      filter_upwards [rep_add (u+v) w, rep_add u (v+w), rep_add u v, rep_add v w,
        u.host,v.host,w.host] with i p q r s a b c
      rw [p,q,r,s,add_assoc_of] <;> simp_all [on_iff, par_iff])
  · intro u
    exact Wire.ext (by
      filter_upwards [rep_add 0 u,rep_zero x y,u.host] with i p q a
      rw [p,q,add_comm_of,add_zero_arr] <;> simp_all [on_iff, par_iff])
  · intro u
    exact Wire.ext (by
      filter_upwards [rep_add u 0,rep_zero x y] with i p q
      rw [p,q,add_zero_arr])
  · intro u
    exact Wire.ext (by
      filter_upwards [rep_add (-u) u,rep_neg u,rep_zero x y,u.host] with i p q r a
      rw [p,q,r,add_comm_of,add_neg_arr,a.src,a.tgt] <;> simp_all [on_iff, par_iff])
  · intro u v
    exact Wire.ext (by
      filter_upwards [rep_add u v,rep_add v u,u.host,v.host] with i p q a b
      rw [p,q,add_comm_of] <;> simp_all [on_iff, par_iff])

theorem rep_sub (u v : Wire x y) :
    ∀ᶠ i in (U : Filter _), (u - v).rep i = u.rep i - v.rep i := by
  filter_upwards [rep_add u (-v),rep_neg v] with i p q
  rw [sub_eq_add_neg,p,q]; rfl

def ident (x : Obj U C) : Wire x x :=
  wire (f := fun i => (x.rep i).id) (.of_forall fun _ => ⟨rfl,rfl⟩)

def comp {z} (v : Wire y z) (u : Wire x y) : Wire x z :=
  wire (f := fun i => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (v.rep i) (u.rep i)))
    ((v.host.and u.host).mono fun _ h => h.1.comp h.2)

theorem rep_ident (x : Obj U C) :
    ∀ᶠ i in (U : Filter _), (ident x).rep i = (x.rep i).id :=
  rep_wire _

theorem rep_comp {z} (v : Wire y z) (u : Wire x y) :
    ∀ᶠ i in (U : Filter _), (comp v u).rep i = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (v.rep i) (u.rep i)) :=
  rep_wire _

def inl (x y : Obj U C) : Wire x (plus x y) :=
  wire (f := fun i => (x.rep i).inl (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_inl (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (inl x y).rep i = (x.rep i).inl (y.rep i) :=
  rep_wire _

def inr (x y : Obj U C) : Wire y (plus x y) :=
  wire (f := fun i => (x.rep i).inr (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_inr (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (inr x y).rep i = (x.rep i).inr (y.rep i) :=
  rep_wire _

def fst (x y : Obj U C) : Wire (plus x y) x :=
  wire (f := fun i => (x.rep i).fst (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_fst (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (fst x y).rep i = (x.rep i).fst (y.rep i) :=
  rep_wire _

def snd (x y : Obj U C) : Wire (plus x y) y :=
  wire (f := fun i => (x.rep i).snd (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_snd (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (snd x y).rep i = (x.rep i).snd (y.rep i) :=
  rep_wire _

variable (U C) in
def preadd : Preadd (Obj U C) Wire where
  id := ident
  comp := comp
  plus := plus
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp {_ y} u := Wire.ext (by
    filter_upwards [rep_comp (ident y) u, rep_ident y, u.host] with i p q a
    rw [p,q,id_comp] <;> simp_all [on_iff, par_iff])
  comp_id {x _} u := Wire.ext (by
    filter_upwards [rep_comp u (ident x), rep_ident x, u.host] with i p q a
    rw [p,q,comp_id] <;> simp_all [on_iff, par_iff])
  comp_assoc w v u := Wire.ext (by
    filter_upwards [rep_comp (comp w v) u,rep_comp w (comp v u),rep_comp w v,
      rep_comp v u] with i p q r s
    rw [p,q,r,s,comp_assoc])
  comp_add w u v := Wire.ext (by
    filter_upwards [rep_comp w (u+v),rep_add (comp w u) (comp w v),rep_add u v,rep_comp w u,
      rep_comp w v,u.host,v.host] with i p q r s t a b
    rw [p,q,r,s,t,comp_add] <;> simp_all [on_iff, par_iff])
  distributeAfter u v w := Wire.ext (by
    filter_upwards [rep_comp (u+v) w,rep_add (comp u w) (comp v w),rep_add u v,rep_comp u w,
      rep_comp v w,u.host,v.host] with i p q r s t a b
    rw [p,q,r,s,t,add_comp] <;> simp_all [on_iff, par_iff])
  fst_inl x y := Wire.ext (by
    filter_upwards [rep_comp (fst x y) (inl x y),rep_fst x y,rep_inl x y,
      rep_ident x] with i p q r s
    rw [p,q,r,s,fst_inl])
  fst_inr x y := Wire.ext (by
    filter_upwards [rep_comp (fst x y) (inr x y),rep_fst x y,rep_inr x y,
      rep_zero y x] with i p q r s
    rw [p,q,r,s,fst_inr])
  snd_inl x y := Wire.ext (by
    filter_upwards [rep_comp (snd x y) (inl x y),rep_snd x y,rep_inl x y,
      rep_zero x y] with i p q r s
    rw [p,q,r,s,snd_inl])
  snd_inr x y := Wire.ext (by
    filter_upwards [rep_comp (snd x y) (inr x y),rep_snd x y,rep_inr x y,
      rep_ident y] with i p q r s
    rw [p,q,r,s,snd_inr])
  biprod x y := Wire.ext (by
    filter_upwards [rep_add (comp (inl x y) (fst x y)) (comp (inr x y) (snd x y)),
      rep_comp (inl x y) (fst x y),rep_comp (inr x y) (snd x y),rep_inl x y,rep_inr x y,
      rep_fst x y,rep_snd x y,rep_ident (plus x y),rep_plus x y] with i a b c d e p q r s
    rw [a,b,c,d,e,p,q,r,s,inl_fst_add_inr_snd])

abbrev CutFam (C : ι → Sheet) := ∀ i, (C i).Cut

variable (x)

theorem exists_length (A : (CutFam C)) :
    ∃ l, Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U (𝓝 l) := by
  obtain ⟨b,h⟩ := x.fits
  obtain ⟨l,-,t⟩ := (isCompact_Icc (a := 0) (b := b)).ultrafilter_le_nhds
    (U.map fun i => len (A i ⊓ (x.rep i).full))
    (le_principal_iff.mpr (h.mono fun _ hi => ⟨Cut.len_nonneg _,(len_mono inf_le_right).trans hi⟩))
  exact ⟨l,t⟩

def v : Val (CutFam C) where
  eval A := (exists_length x A).choose
  mono A B h := le_of_tendsto_of_tendsto' (exists_length x A).choose_spec
    (exists_length x B).choose_spec (fun i => len_mono (inf_le_inf (h i) le_rfl))
  add A B :=
    tendsto_nhds_unique
      ((exists_length x (A ⊓ B)).choose_spec.add (exists_length x (A ⊔ B)).choose_spec)
      (((exists_length x A).choose_spec.add (exists_length x B).choose_spec).congr
        (fun i => by rw [← len_val,Pi.inf_apply,Pi.sup_apply,Cut.sup_inf_full_distrib,
          inf_inf_inf_comm,inf_idem]))

theorem tendsto_v (A : (CutFam C)) :
    Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U (𝓝 (v x A)) :=
  (exists_length x A).choose_spec

theorem tendsto_gap (A B : (CutFam C)) :
    Tendsto (fun i => gap (A i ⊓ (x.rep i).full) (B i ⊓ (x.rep i).full))
      U (𝓝 ((v x).gap A B)) :=
  ((tendsto_v x A).sub (tendsto_v x (A ⊓ B))).congr fun _ => by
    rw [gap_eq,inf_inf_inf_comm,inf_idem,Pi.inf_apply]

def Cell : Type 1 :=
  Set.range (fun A : (CutFam C) => {B | (v x).gap B A = 0})

instance : PartialOrder (Cell x) := by unfold Cell; infer_instance

def piece (A : (CutFam C)) : Cell x := ⟨_,A,rfl⟩

theorem piece_le : piece x A ≤ piece x B ↔ (v x).gap A B = 0 := by
  change (∀ ⦃D⦄, (v x).gap D A = 0 → (v x).gap D B = 0) ↔ _
  refine ⟨fun h => h ((v x).gap_self A), fun h D k =>
    le_antisymm (((v x).gap_triangle D A B).trans ?_) ((v x).gap_nonneg ..)⟩
  simp [k,h]

theorem piece_surj : Function.Surjective (piece x) :=
  fun ⟨_,A,e⟩ => ⟨A,Subtype.ext e⟩

theorem piece_mono : Monotone (piece x) :=
  fun _ _ h => (piece_le x).mpr ((v x).gap_of_le h)

theorem piece_lub (A B : (CutFam C)) :
    IsLUB {piece x A, piece x B} (piece x (A ⊔ B)) := by
  constructor
  · rintro _ (rfl|rfl)
    · exact piece_mono x le_sup_left
    · exact piece_mono x le_sup_right
  · intro d h
    obtain ⟨D,rfl⟩ := piece_surj x d
    have t := (v x).gap_sup_le A B D D
    rw [sup_idem, (piece_le x).mp (h (.inl rfl)),
      (piece_le x).mp (h (.inr rfl)), add_zero] at t
    exact (piece_le x).mpr (le_antisymm t ((v x).gap_nonneg ..))

theorem piece_glb (A B : (CutFam C)) :
    IsGLB {piece x A, piece x B} (piece x (A ⊓ B)) := by
  constructor
  · rintro _ (rfl|rfl)
    · exact piece_mono x inf_le_left
    · exact piece_mono x inf_le_right
  · intro d h
    obtain ⟨D,rfl⟩ := piece_surj x d
    have t := (v x).gap_inf_le D D A B
    rw [inf_idem, (piece_le x).mp (h (.inl rfl)),
      (piece_le x).mp (h (.inr rfl)), add_zero] at t
    exact (piece_le x).mpr (le_antisymm t ((v x).gap_nonneg ..))

variable {x} in
def out (a : Cell x) : (CutFam C) := (piece_surj x a).choose

@[simp] theorem piece_out (a : Cell x) : piece x (out a) = a := (piece_surj x a).choose_spec

instance : Lattice (Cell x) :=
  Lattice.ofIsLUBofIsGLB
    (fun a b => piece x (out a ⊔ out b))
    (fun a b => piece x (out a ⊓ out b))
    (fun a b => by simpa only [piece_out] using piece_lub x (out a) (out b))
    (fun a b => by simpa only [piece_out] using piece_glb x (out a) (out b))

theorem piece_inf (A B : (CutFam C)) : piece x (A ⊓ B) = piece x A ⊓ piece x B :=
  (piece_glb x A B).unique isGLB_pair

theorem piece_sup (A B : (CutFam C)) : piece x (A ⊔ B) = piece x A ⊔ piece x B :=
  (piece_lub x A B).unique isLUB_pair

theorem piece_mono' (h : ∀ᶠ i in (U : Filter _), A i ⊓ (x.rep i).full ≤ B i) :
    piece x A ≤ piece x B :=
  (piece_le x).mpr (tendsto_nhds_unique (tendsto_gap x A B)
    (tendsto_const_nhds.congr' (h.mono fun _ p => (gap_of_le (le_inf p inf_le_right)).symm)))

instance : BoundedOrder (Cell x) where
  bot := piece x ⊥
  top := piece x (fun i => (x.rep i).full)
  bot_le a := (piece_mono x bot_le).trans_eq (piece_out x a)
  le_top a := (piece_out x a).symm.trans_le (piece_mono' x (.of_forall fun _ => inf_le_right))

theorem piece_congr (h : ∀ᶠ i in (U : Filter _), A i = B i) :
    piece x A = piece x B :=
  le_antisymm
    (piece_mono' x (h.mono fun _ e => inf_le_left.trans_eq e))
    (piece_mono' x (h.mono fun _ e => inf_le_left.trans_eq e.symm))

theorem piece_clip (A : (CutFam C)) :
    piece x (fun i => A i ⊓ (x.rep i).full) = piece x A :=
  le_antisymm (piece_mono x (fun _ => inf_le_left))
    (piece_mono' x (.of_forall fun _ => le_rfl))

theorem piece_on (a : Cell x) :
    ∃ A : (CutFam C), (∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) ∧ piece x A = a :=
  ⟨_,.of_forall fun _ => inf_le_right,(piece_clip x _).trans (piece_out x a)⟩

theorem v_mono (h : piece x A ≤ piece x B) : v x A ≤ v x B :=
  sub_nonpos.mp (((v x).sub_le_gap A B).trans_eq ((piece_le x).mp h))

variable {x} in
def value (a : Cell x) : ℝ := v x (out a)

theorem value_piece (A : (CutFam C)) : value (piece x A) = v x A :=
  le_antisymm (v_mono x (piece_out x _).le) (v_mono x (piece_out x _).ge)

theorem value_tendsto (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    Tendsto (fun i => len (A i)) U (𝓝 (value (piece x A))) := by
  rw [value_piece]
  exact (tendsto_v x A).congr' (h.mono fun _ p => congrArg len (inf_eq_left.mpr p))

theorem value_strict : StrictMono (value (x := x)) := by
  intro a b h
  obtain ⟨A,rfl⟩ := piece_surj x a
  obtain ⟨B,rfl⟩ := piece_surj x b
  rw [value_piece,value_piece]
  refine lt_of_le_of_ne (v_mono x h.le) (fun e => h.not_ge ((piece_le x).mpr ?_))
  have t := (v x).gap_sub_rev B A
  rwa [(piece_le x).mp h.le, e, sub_self, sub_zero] at t

variable {x}

theorem piece_gc (u : Wire x y) (A B : (CutFam C)) :
    piece y (fun i => (u.rep i).map (A i)) ≤ piece y B ↔
      piece x A ≤ piece x (fun i => (u.rep i).comap (B i)) := by
  rw [piece_le,piece_le]
  refine eq_iff_eq_cancel_right.mpr ?_
  apply tendsto_nhds_unique (tendsto_gap ..)
  refine (tendsto_gap ..).congr' (u.host.mono fun i h => ?_)
  dsimp only
  rw [← h.src,← h.tgt,inf_eq_left.mpr (comap_le_full ..),inf_eq_left.mpr (map_le_full ..),
    ← map_inf_src,gap_map _ inf_le_right,comap_inf_tgt]

def push (u : Wire x y) (a : Cell x) : Cell y :=
  piece y (fun i => (u.rep i).map (out a i))

def pull (u : Wire x y) (b : Cell y) : Cell x :=
  piece x (fun i => (u.rep i).comap (out b i))

theorem push_piece (u : Wire x y) (A : (CutFam C)) :
    push u (piece x A) = piece y (fun i => (u.rep i).map (A i)) := by
  apply eq_of_forall_ge_iff
  intro b
  obtain ⟨B,rfl⟩ := piece_surj y b
  rw [push,piece_gc,piece_gc,piece_out]

theorem pull_piece (u : Wire x y) (B : (CutFam C)) :
    pull u (piece y B) = piece x (fun i => (u.rep i).comap (B i)) := by
  apply eq_of_forall_le_iff
  intro a
  obtain ⟨A,rfl⟩ := piece_surj x a
  rw [pull,← piece_gc,← piece_gc,piece_out]

variable (U C) in
def seed : Seed (preadd U C) Cell where
  map := push
  comap := pull
  gc u a b := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    obtain ⟨B,rfl⟩ := piece_surj _ b
    rw [push_piece,pull_piece,piece_gc]
  map_id {x} a := by
    obtain ⟨A,h,rfl⟩ := piece_on x a
    rw [show (preadd U C).id x = ident x from rfl,push_piece]
    apply piece_congr
    filter_upwards [rep_ident x,h] with i p q
    rw [p,Ob.map_id,inf_eq_left.mpr q]
  map_comp v u a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [show (preadd U C).comp v u = comp v u from rfl,push_piece,push_piece,push_piece]
    exact piece_congr _ ((rep_comp v u).mono fun _ e => by rw [e,Arr.map_comp])
  map_zero x y a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [push_piece]
    exact piece_congr y (B := ⊥) ((rep_zero x y).mono fun _ e => by rw [e,map_zero_arr]; rfl)
  map_sub u v a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [push_piece,push_piece,push_piece,← piece_sup]
    apply piece_mono'
    filter_upwards [rep_sub u v] with i e
    rw [e]
    exact inf_le_left.trans (map_sub_le ..)

theorem modular (a b : Cell x) :
    value (a ⊓ b) + value (a ⊔ b) = value a + value b := by
  obtain ⟨A,rfl⟩ := piece_surj x a
  obtain ⟨B,rfl⟩ := piece_surj x b
  rw [← piece_inf,← piece_sup,value_piece,value_piece,value_piece,value_piece]
  exact (v x).add A B

theorem nullity (u : Wire x y) (a : Cell x) :
    value (push u a) + value (a ⊓ pull u ⊥) = value a := by
  obtain ⟨A,h,rfl⟩ := piece_on x a
  have hm : ∀ᶠ i in (U : Filter _), (u.rep i).map (A i) ≤ (y.rep i).full :=
    u.host.mono fun _ p => by rw [← p.tgt]; exact map_le_full ..
  rw [push_piece,show ⊥ = piece y ⊥ from rfl,pull_piece u ⊥,← piece_inf]
  apply tendsto_nhds_unique
    ((value_tendsto y hm).add (value_tendsto x (h.mono fun _ hi => inf_le_left.trans hi)))
  refine (value_tendsto x h).congr' ?_
  filter_upwards [h,u.host] with i hi p
  exact ((u.rep i).len_map_add (p.src.symm ▸ hi)).symm

theorem rep_zero_obj :
    ∀ᶠ i in (U : Filter _), (0 : Obj U C).rep i = 0 := rep_obj _

theorem top_zero : (⊤ : Cell (0 : Obj U C)) = ⊥ :=
  piece_congr _ (rep_zero_obj.mono fun _ e => by rw [e,Ob.full_zero]; rfl)

end Conjectures.Bsd.SeedC03.Sheet.UP.Build

end P01UPSeed

section P01UPExistence

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP.Build

variable {ι : Type 1} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable {x y : Obj U C}
variable {D : Sheet} {F : (seed U C).Display D} (s : F.Simulation)

open Builder Classical

def Presents (F : (seed U C).Display D) (A : CutFam C) (a : D.Cut) : Prop :=
  ∀ x, a ⊓ (F.obj x).full = F.cut (piece x A)

include s in
theorem unique {a b} (h : Presents F A a) (k : Presents F A b) : a = b :=
  Cut.eq_of_inf_full_eq fun z => by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    rw [h x,k x]

theorem ae_ne (e : x ≠ y) : ∀ᶠ i in (U : Filter _), x.rep i ≠ y.rep i :=
  U.eventually_not.mpr (fun t => e (Obj.ext t))

include s in
theorem presents_one (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    Presents F A (F.cut (piece x A)) := by
  intro y
  by_cases e : x = y
  · subst y
    exact inf_eq_left.mpr (F.cut_full _)
  have z : piece y A = ⊥ := by
    rw [← piece_clip]
    exact piece_congr y (B := ⊥)
      ((h.and (ae_ne e)).mono fun _ t => Cut.inf_full_ne t.1 t.2)
  rw [z,F.cut_bot]
  exact Cut.inf_full_ne (F.cut_full _) (s.obj_bij.1.ne e)

theorem Presents.sup {a b} (h : Presents F A a) (k : Presents F B b) :
    Presents F (A ⊔ B) (a ⊔ b) := by
  intro x
  rw [Cut.sup_inf_full_distrib,h x,k x,piece_sup,F.cut_sup]

include s

theorem exists_pres (ha : FitsCut U A) : ∃ a, Presents F A a := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    refine ⟨_,presents_one s (x := obj hx) ?_⟩
    filter_upwards [rep_obj hx,h] with i e p
    rwa [e]
  | sup _ _ _ _ p q =>
    obtain ⟨_,h⟩ := p
    obtain ⟨_,k⟩ := q
    exact ⟨_,h.sup k⟩

def image (A : CutFam C) : D.Cut :=
  if ha : FitsCut U A then (exists_pres s ha).choose else ⊥

theorem presents (ha : FitsCut U A) : Presents F A (image s A) := by
  rw [image,dite_eq_left ha]; exact (exists_pres s ha).choose_spec

theorem image_congr (h : ∀ᶠ i in (U : Filter _), A i = B i) : image s A = image s B := by
  by_cases ha : FitsCut U A
  · refine unique s (presents s ha) (fun x => ?_)
    rw [presents s (ha.congr h) x,piece_congr x h]
  · have hb : ¬FitsCut U B := fun k => ha (k.congr (h.mono fun _ => Eq.symm))
    rw [image,image,dite_eq_right ha,dite_eq_right hb]

theorem image_one (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    image s A = F.cut (piece x A) :=
  unique s (presents s (x.fits.cut h)) (presents_one s h)

theorem image_sup (ha : FitsCut U A) (hb : FitsCut U B) :
    image s (A ⊔ B) = image s A ⊔ image s B :=
  unique s (presents s (ha.sup hb)) ((presents s ha).sup (presents s hb))

theorem image_ind (a : D.Cut) : ∃ A, FitsCut U A ∧ image s A = a := by
  induction a using Cut.induction_sup with
  | single z a ha =>
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    obtain ⟨b,rfl⟩ := s.cut_surj ha
    obtain ⟨A,h,rfl⟩ := piece_on x b
    exact ⟨A,x.fits.cut h,image_one s h⟩
  | sup _ _ p q =>
    obtain ⟨A,h,rfl⟩ := p
    obtain ⟨B,k,rfl⟩ := q
    exact ⟨_,h.sup k,image_sup s h k⟩

theorem spans (ha : FitsCut U A) :
    ∃ S : Finset (Obj U C),
      (∀ᶠ i in (U : Filter _), (A i).support ⊆ S.image (fun x => x.rep i)) ∧
      (image s A).support ⊆ S.image F.obj := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    have h' : ∀ᶠ i in (U : Filter _), A i ≤ ((obj hx).rep i).full := by
      filter_upwards [rep_obj hx,h] with i e p
      rwa [e]
    refine ⟨{obj hx}, ?_, ?_⟩
    · filter_upwards [h'] with i p
      rw [Finset.image_singleton]
      exact Cut.support_singleton p
    · rw [Finset.image_singleton,image_one s h']
      exact Cut.support_singleton (F.cut_full _)
  | sup A B h k p q =>
    obtain ⟨S,a,c⟩ := p
    obtain ⟨T,b,d⟩ := q
    refine ⟨S ∪ T,?_,?_⟩
    · filter_upwards [a,b] with i u v
      rw [Cut.support_sup,Finset.image_union]
      exact Finset.union_subset_union u v
    · change (image s (A ⊔ B)).support ⊆ _
      rw [image_sup s h k,Cut.support_sup,Finset.image_union]
      exact Finset.union_subset_union c d

omit s in
theorem len_sum {E : Sheet} [E.Length] {α : Type*} {S : Finset α} {p : α → E.Ob}
    {a : E.Cut} (h : a.support ⊆ S.image p) (k : Set.InjOn p S) :
    len a = ∑ x ∈ S, len (a ⊓ (p x).full) :=
  ((Length.charge E).eq_sum_subset h).trans (Finset.sum_image k)

theorem image_len [D.Length] (h : ∀ x (a : Cell x), len (F.cut a) = value a)
    (ha : FitsCut U A) :
    Tendsto (fun i => len (A i)) U (𝓝 (len (image s A))) := by
  obtain ⟨S,g,e⟩ := spans s ha
  have t : ∀ᶠ i in (U : Filter _), ∀ x ∈ S, ∀ y ∈ S, x.rep i = y.rep i → x = y := by
    rw [eventually_all_finset]
    intro x _
    rw [eventually_all_finset]
    intro y _
    by_cases e : x = y
    · exact .of_forall fun _ _ => e
    exact (ae_ne e).mono fun _ ne eq => (ne eq).elim
  rw [len_sum e s.obj_bij.1.injOn]
  have k (x : Obj U C) :
      Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U
        (𝓝 (len (image s A ⊓ (F.obj x).full))) := by
    rw [presents s ha x,h,value_piece]
    exact tendsto_v x A
  refine (tendsto_finsetSum S (fun x _ => k x)).congr' ?_
  filter_upwards [g,t] with i a b
  exact (len_sum a (fun x hx y hy => b x hx y hy)).symm

omit s

def label (U : Ultrafilter ι) (X : ∀ i, (C i).Ob) : Obj U C :=
  if hx : Fits U X then obj hx else 0

theorem rep_label (hx : Fits U X) :
    ∀ᶠ i in (U : Filter _), (label U X).rep i = X i := by
  rw [label,dite_eq_left hx]
  exact rep_obj hx

theorem label_eq (h : ∀ᶠ i in (U : Filter _), X i = x.rep i) : label U X = x :=
  Obj.ext ((rep_label (x.fits.congr (h.mono fun _ => Eq.symm))).and h |>.mono
    fun _ p => p.1.trans p.2)

theorem label_congr (h : ∀ᶠ i in (U : Filter _), X i = Y i) : label U X = label U Y := by
  by_cases hy : Fits U Y
  · exact label_eq ((h.and (rep_label hy)).mono fun _ p => p.1.trans p.2.symm)
  · have hx : ¬Fits U X := fun k => hy (k.congr h)
    rw [label,label,dite_eq_right hx,dite_eq_right hy]

theorem lab_host (hf : FitsArr U f) :
    ∀ᶠ i in (U : Filter _),
      (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) ((label U (fun j => (f j).src)).rep i) ((label U (fun j => (f j).tgt)).rep i)) := by
  filter_upwards [rep_label hf.src,rep_label hf.tgt] with i a b using ⟨a.symm,b.symm⟩

variable (F)

def send (f : ∀ i, (C i).Arr) : D.Arr :=
  if hf : FitsArr U f then F.arr (wire (lab_host hf)) else
    (F.obj (label U (fun i => (f i).src))).zero (F.obj (label U (fun i => (f i).tgt)))

theorem send_on (f : ∀ i, (C i).Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (send F f) (F.obj (label U (fun i => (f i).src))) (F.obj (label U (fun i => (f i).tgt)))) := by
  unfold send
  split
  · exact F.arr_on _
  · exact ⟨rfl,rfl⟩

theorem wire_lift (hf : FitsArr U f) :
    ∃ (x y : Obj U C) (u : Wire x y),
      ∀ᶠ i in (U : Filter _), f i = u.rep i :=
  ⟨_,_,_,(rep_wire (lab_host hf)).mono fun _ => Eq.symm⟩

theorem send_eq (u : Wire x y)
    (e : ∀ᶠ i in (U : Filter _), f i = u.rep i) :
    send F f = F.arr u := by
  have h : ∀ᶠ i in (U : Filter _), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (x.rep i) (y.rep i)) :=
    (u.host.and e).mono fun _ p => p.2.symm ▸ p.1
  have hf := FitsArr.of_on x.fits y.fits h
  have a := label_eq (h.mono fun _ hi => hi.src)
  have b := label_eq (h.mono fun _ hi => hi.tgt)
  subst x y
  rw [send,dite_eq_left hf]
  exact congrArg F.arr (Wire.ext (((rep_wire h).and e).mono fun _ p => p.1.trans p.2))

theorem send_congr (e : ∀ᶠ i in (U : Filter _), f i = g i) :
    send F f = send F g := by
  by_cases hg : FitsArr U g
  · obtain ⟨_,_,u,h⟩ := wire_lift hg
    rw [send_eq F u h,send_eq F u ((e.and h).mono fun _ p => p.1.trans p.2)]
  · have hf : ¬FitsArr U f := fun k => hg (k.congr e)
    rw [send,send,dite_eq_right hg,dite_eq_right hf,label_congr (e.mono fun _ => congrArg Arr.src),
      label_congr (e.mono fun _ => congrArg Arr.tgt)]

variable {F}
open Sheet.Arr

include s

theorem send_comp (hg : FitsArr U g) (hf : FitsArr U f) :
    send F (fun i => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g i) (f i))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (send F g) (send F f)) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  obtain ⟨z,w,v,q⟩ := wire_lift hg
  rw [send_eq F v q,send_eq F u p]
  by_cases e : z = y
  · subst z
    rw [← F.arr_comp]
    exact send_eq F (comp v u) (by
      filter_upwards [q,p,rep_comp v u] with i a b c
      rw [a,b,c])
  · rw [comp_of_ne (by rw [F.src_arr,F.tgt_arr]; exact s.obj_bij.1.ne e),
      F.src_arr,F.tgt_arr, ← F.arr_zero]
    apply send_eq
    filter_upwards [q,p,rep_zero x w,v.host,u.host,ae_ne e] with i a b c d h ne
    rw [a,b,c,comp_of_ne (by rwa [d.src,h.tgt]),h.src,d.tgt]

omit s in
theorem add_bad {E : Sheet} {x y z w : E.Ob} {a b : E.Arr}
    (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a x y)) (hb : (Conjectures.Bsd.SeedC03.Sheet.Arr.On b z w)) (h : z ≠ x ∨ y ≠ w) :
    a + b = a := by
  refine Arr.ext rfl rfl fun v => ?_
  change a v + a.tgt.id (b (a.src.id v)) = _
  cases h with
  | inl e => rw [b.apply_eq_zero_of_ne (by rwa [hb.src,ha.src]) (Ob.id_mem ..),map_zero,add_zero]
  | inr e => rw [Ob.id_apply_of_ne (by rwa [ha.tgt,hb.tgt]) (b.apply_mem _),add_zero]

theorem send_add (hf : FitsArr U f) (hg : FitsArr U g) :
    send F (fun i => f i + g i) = send F f + send F g := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  obtain ⟨z,w,v,q⟩ := wire_lift hg
  rw [send_eq F u p,send_eq F v q]
  by_cases e : z ≠ x ∨ y ≠ w
  · rw [add_bad (F.arr_on u) (F.arr_on v) (e.imp (s.obj_bij.1.ne) (s.obj_bij.1.ne))]
    have ne : ∀ᶠ i in (U : Filter _), z.rep i ≠ x.rep i ∨ y.rep i ≠ w.rep i :=
      e.elim (fun a => (ae_ne a).mono fun _ => Or.inl)
        (fun b => (ae_ne b).mono fun _ => Or.inr)
    apply send_eq
    filter_upwards [p,q,u.host,v.host,ne] with i a b c d k
    rw [a,b,add_bad c d k]
  · push Not at e
    obtain ⟨rfl,rfl⟩ := e
    rw [← F.arr_add]
    apply send_eq
    filter_upwards [p,q,rep_add u v] with i a b c
    rw [a,b,c]

theorem image_map (hf : FitsArr U f) (ha : FitsCut U A) :
    image s (fun i => (f i).map (A i)) = (send F f).map (image s A) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  rw [send_eq F u p,image_congr s (p.mono fun i => congrArg (fun t => Arr.map t (A i)))]
  have h : ∀ᶠ i in (U : Filter _), (u.rep i).map (A i) ≤ (y.rep i).full :=
    u.host.mono fun _ k => by rw [← k.tgt]; exact map_le_full ..
  rw [image_one s h,← push_piece,← map_inf_src,F.src_arr,presents s ha x]
  exact F.cut_map ..

theorem image_comap (hf : FitsArr U f) (ha : FitsCut U A) :
    image s (fun i => (f i).comap (A i)) = (send F f).comap (image s A) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  rw [send_eq F u p,image_congr s (p.mono fun i => congrArg (fun t => Arr.comap t (A i)))]
  have h : ∀ᶠ i in (U : Filter _), (u.rep i).comap (A i) ≤ (x.rep i).full :=
    u.host.mono fun _ k => by rw [← k.src]; exact comap_le_full ..
  rw [image_one s h,← pull_piece,← comap_inf_tgt,F.tgt_arr,presents s ha y]
  exact F.cut_comap ..

def spec [D.Length] (hz : F.obj 0 = 0) (h : ∀ x (a : Cell x), len (F.cut a) = value a) :
    Data U C D where
  ob X := F.obj (label U X)
  arr := send F
  cut := image s
  ob_congr e := congrArg F.obj (label_congr e)
  arr_congr := send_congr F
  cut_congr := image_congr s
  ob_reflect hx hy e := by
    filter_upwards [rep_label hx,rep_label hy] with i a b
    rw [← a,← b,s.obj_bij.1 e]
  ob_lift z := by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    exact ⟨_,x.fits,congrArg F.obj (label_eq (.of_forall fun _ => rfl))⟩
  cut_lift := image_ind s
  cut_len := image_len s h
  cut_bot := (image_one s (x := 0) (.of_forall fun _ => bot_le)).trans (F.cut_bot 0)
  cut_inf {A B} ha hb := by
    refine unique s (presents s hb.inf_left) (fun x => ?_)
    change _ = F.cut (piece x (A ⊓ B))
    rw [piece_inf,F.cut_inf,← presents s ha x, ← presents s hb x,
      inf_inf_inf_comm (image s _),inf_idem]
  cut_sup := image_sup s
  cut_full {X} hx := by
    rw [image_one s (x := label U X)
      ((rep_label hx).mono fun _ e => by rw [e]),
      piece_congr (label U X) ((rep_label hx).mono fun _ e => congrArg Ob.full e.symm)]
    exact F.cut_top _
  src_arr f := (send_on F f).src
  tgt_arr f := (send_on F f).tgt
  ob_zero := by rwa [label_eq (x := 0) (rep_zero_obj.mono fun _ => Eq.symm)]
  arr_id {X} hx := by
    refine (send_eq F (ident _) ?_).trans (F.arr_id (label U X))
    filter_upwards [rep_label hx, rep_ident (label U X)] with i a b
    rw [b,a]
  arr_fst {X Y} hx hy := by
    refine (send_eq F (Build.fst _ _) ?_).trans (s.arr_fst (label U X) (label U Y))
    filter_upwards [rep_label hx,rep_label hy,rep_fst (label U X) (label U Y)] with i a b c
    rw [c,a,b]
  arr_snd {X Y} hx hy := by
    refine (send_eq F (Build.snd _ _) ?_).trans (s.arr_snd (label U X) (label U Y))
    filter_upwards [rep_label hx,rep_label hy,rep_snd (label U X) (label U Y)] with i a b c
    rw [c,a,b]
  arr_comp := send_comp s
  arr_add := send_add s
  cut_map := image_map s
  cut_comap := image_comap s

theorem honest (t : F.Intersection) : D.HonestMeets where
  le_intersection z S b hb d hd h := by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    obtain ⟨a,e⟩ := s.cut_surj b.property
    rw [← e]
    let i (c : Cell x) : Set.Iic (F.obj x).full := ⟨F.cut c,F.cut_full _⟩
    refine t a (i ⁻¹' S) (fun c hc => ?_) d hd (fun c hc => h (i c) hc)
    rw [← s.cut_le,e]
    change i c ≤ b
    apply hb.2
    rintro ⟨z,hz⟩ hzS
    obtain ⟨k,rfl⟩ := s.cut_surj hz
    exact F.cut_mono (hc k hzS)

end Conjectures.Bsd.SeedC03.Sheet.UP.Build

namespace Conjectures.Bsd.SeedC03.Sheet
open UP.Build

theorem upTheory : UPTheory where
  exists_model U C _ := by
    let q : (seed U C).Value := { val := value, modular := modular, nullity := nullity }
    have pb := (seed U C).weakPB_of_rank q.val value_strict q.nullity
    obtain ⟨D,F,s,hz,t⟩ := pb.exists_simulation 0 top_zero
    obtain ⟨l,r,h⟩ := s.exists_length q value_strict
    exact ⟨{ D, length := l, ranked := r, honestMeets := honest s t,
             data := spec s hz h }⟩

end Conjectures.Bsd.SeedC03.Sheet

end P01UPExistence

theorem Conjectures.Bsd.ClosureP01SheetUpTheory : (Conjectures.Bsd.SeedC03.Sheet.UPTheory) := by
  exact Conjectures.Bsd.SeedC03.Sheet.upTheory

end

/-
Adapted from OpenAI, openai/math, family 386, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/Cat
Source modules under Cat/Length and Cat/UP. The proof uses the verified SeedC03 definitions,
expands the operators and replaces project tactics with explicit proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
