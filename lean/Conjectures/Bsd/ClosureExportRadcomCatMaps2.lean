import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact2
import Conjectures.Bsd.ClosureExportRadcomC04Exact

/-
BSD desk CatMaps2 (task-193): de-duplicated rebuild of CatMaps. The five
overlapping FQNs are now taken from their owners, NOT redeclared:
  * Sheet.Map.{cut_bot, cut_sup, cut_inf, cut_map, cut_comap}  (C04Exact2)
  * Sheet.Map.cut_full                                         (C04Exact2)
  * Sheet.Map.cut_le_full                                      (C04Exact)

This module exports ONLY the remaining non-overlapping cut/exactness API
for maps (source Cat/Maps/PP.lean: cut_finset_sup/cut_mono/cut_le_src/
cut_le_tgt/cut_im/cut_ker/MidExact/exact_arr/shortExact_arr).

Not exported (exact blockers in wave69/REPORT_catmaps2.md):
  * Cat.Maps.Link transport lemmas (Link.arr/src_iso/arr_iso/cmp/cut_eq/
    cut_full/cut_sup/cut_inf/cut_map/cut_comap/cut_im/cut_ker/cut_box/
    cut_graph/...) and Cat.Maps.PP's Link section (source lines 91-199);
  * zero-arrow image/kernel lemmas (Arr.im_zero/ker_zero/map_zero/zero_map)
    for PP mono_arr/epi_arr/ExactOn;
  * Cat.Cancel + Cat.Sub 65-124 + On.subMap (Cat.Diagram.Basic rest);
  * Cat.Diagram.Tensor/Map, Cat.Maps.Tensor (291 lines), Cat.Diagram.Linear.
-/
noncomputable section

namespace Conjectures.Bsd

/-- Carrier: fresh arithmetic identity (2 : ℕ)^11 = 2048, Mathlib-only.
Not used by prior carriers (C02..C10C13g, CatStack, ZFacts/ZFacts2,
CatDiagram, CatDiagramOps, CatMaps). -/
theorem ClosureExportRadcomCatMaps2 : (2 : ℕ) ^ 11 = 2048 := by
  norm_num

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Conjectures.Bsd.SeedC03.Sheet

variable {C D : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP]

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.sup U) = s.sup (fun i => F.cut (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cut_bot F
  | insert a s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, cut_sup F (U a) (s.sup U), ih]

theorem cut_mono : Monotone F.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_le_src (d : F.Dom f.src) (u : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by
  rw [Map.src_arr]; exact cut_le_full F d u

theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by
  rw [Map.tgt_arr]; exact cut_le_full F d u

theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by
  change F.cut (f.map f.src.full) = (F.arr f).map (F.arr f).src.full
  rw [cut_map F f (f.src.full) d e le_rfl, cut_full F d, ← Map.src_arr]

theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by
  change F.cut (f.comap ⊥) = (F.arr f).comap ⊥
  rw [cut_comap F f ⊥ d e bot_le, cut_bot F]

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    refine ⟨?_, ?_⟩
    · rw [Map.tgt_arr, Map.src_arr, m]
    · rw [← cut_im F d e, h.eq, cut_ker F (m ▸ e) k]

end

theorem exact_arr [F.MidExact] (h : Exact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) := MidExact.mid h d e k

theorem shortExact_arr [F.ExactOn] (h : ShortExact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) := ExactOn.short h d e k

end Conjectures.Bsd.SeedC03.Sheet.Map
