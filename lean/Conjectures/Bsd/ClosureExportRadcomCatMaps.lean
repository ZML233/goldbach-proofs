import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC06Ext12
import Conjectures.Bsd.ClosureExportRadcomC06Ext11
import Conjectures.Bsd.ClosureExportRadcomC06Ext10
import Conjectures.Bsd.ClosureExportRadcomCatDiagram
import Conjectures.Bsd.ClosureExportRadcomCatDiagramOps

/-
BSD desk CatMaps (task-184, feasible slice as probed): the base part of
Cat.Maps.PP (cut preservation for maps): cut_bot/sup/finset_sup/full/mono/
le_full/le_src/le_tgt/inf/map/comap/im/ker, the MidExact instance, and
exact_arr/shortExact_arr.

Probed already present in the union env (wave67/build/olean; from
C03V2/C02/CatStackC providers), so NOT redeclared here:
  * Cat.Tensor.Defs: Tensor + obMonoid/arrMonoid/braid, Ob.swap/Apart/Flat/
    tag/enter, RightExact/Biexact/Rectangle/FlatRects/PureRects/StrictZero/Tag;
  * Cat.Maps.Defs: Map structure, Total/PP/cut/Link/ExactOn/MidExact/
    StrictAdd/StrictSub/StrictQuot/Faithful/Full/Trans/EssSurj/Reflects/
    CutSurj/Embeds/IsEquiv;
  * Cat.Maps.Sym (CatStackC): Splits/Sym/Rect/StrictMul/StrictTag/Strict/
    Trans.Monoidal, splits/unit/split.

NOT exported (exact blockers in wave68/REPORT_catmaps.md):
  * Cat.Maps.Link transport lemmas (Link.arr/src_iso/arr_iso/cmp/cut_eq/
    cut_full/cut_sup/cut_inf/cut_map/cut_comap/cut_im/cut_ker/cut_box/
    cut_graph/...) and Cat.Maps.PP's Link section (source lines 91-199);
  * zero-arrow image/kernel lemmas (Arr.im_zero/ker_zero/map_zero/zero_map)
    for PP's mono_arr/epi_arr/ExactOn instance;
  * Cat.Cancel + Cat.Sub 65-124 + On.subMap etc. (Cat.Diagram.Basic rest);
  * Cat.Diagram.Tensor/Map, Cat.Maps.Tensor, Cat.Diagram.Linear (Rack/RackMap).
-/
noncomputable section

namespace Conjectures.Bsd

/-- Carrier: fresh arithmetic identity (2 : ℕ)^10 = 1024, Mathlib-only.
Not used by any prior carrier in the closure (C02..C10C13g, CatStack,
ZFacts/ZFacts2, CatDiagram, CatDiagramOps). -/
theorem ClosureExportRadcomCatMaps : (2 : ℕ) ^ 10 = 1024 := by
  norm_num

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Conjectures.Bsd.SeedC03.Sheet

/-! ## Cat.Maps.PP: cut preservation (base part) -/

variable {C D : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP]

@[simp] theorem cut_bot : F.cut ⊥ = ⊥ := PP.bot

theorem cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := PP.sup U V

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.sup U) = s.sup (fun i => F.cut (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [cut_sup, ih]

@[simp] theorem cut_full (d : F.Dom X) : F.cut X.full = (F.ob X).full := PP.full X d

theorem cut_mono : Monotone F.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_le_full (d : F.Dom X) (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full := by
  rw [← F.cut_full d]; exact F.cut_mono u

theorem cut_le_src (d : F.Dom f.src) (u : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by
  rw [Map.src_arr]; exact cut_le_full F d u

theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by
  rw [Map.tgt_arr]; exact cut_le_full F d u

theorem cut_inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := PP.inf U V d u v

theorem cut_map (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := PP.map f U d e u

theorem cut_comap (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := PP.comap f U d e u

theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by
  change F.cut (f.map f.src.full) = (F.arr f).map (F.arr f).src.full
  rw [cut_map F d e le_rfl, cut_full F d, ← Map.src_arr F f]

theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by
  change F.cut (f.comap ⊥) = (F.arr f).comap ⊥
  rw [cut_comap F d e bot_le, cut_bot]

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
