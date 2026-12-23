import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext11

/-!
BSD desk C06Ext12: the Cat.Plus Arr plus/im layer (plus, plus_apply, plus_inl,
plus_inr, map_plus_box, im_plus) with Charge.arr_plus and Arr.len_plus, plus the
remaining Cat.Graph functional-relation lemmas (graph_le_full, graph_le_iff,
graph_inj). Exact.rk_eq/ShortExact.rk_eq and Ob.rk_zero/len_zero are already in
the carrier and are only probed here.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic unit k satisfies k * (-k) = 1. -/
theorem ClosureExportRadcomC06Ext12 :
    (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * ⟨0, 0, 0, -1⟩ = ⟨1, 0, 0, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {C : Sheet}

namespace Arr

variable {f g : C.Arr} {X Y : C.Ob} {U V : C.Cut} {x y : C.El}

/-- Binary direct sum of arrows (the carrier's HasPlus instance written out). -/
def plus (f g : C.Arr) : C.Arr :=
  (f.comp (f.src.fst g.src)).pair (g.comp (f.src.snd g.src))

@[simp] theorem src_plus (f g : C.Arr) : (f.plus g).src = f.src.plus g.src := rfl
@[simp] theorem tgt_plus (f g : C.Arr) : (f.plus g).tgt = f.tgt.plus g.tgt := rfl

theorem plus_apply (f g : C.Arr) (z : C.El) :
    (f.plus g) z = f.tgt.zip g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) := by
  unfold plus
  exact pair_apply (f := f.comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src)) rfl z

@[simp] theorem plus_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    (f.plus g) (X.inl Y x) = f.tgt.inl g.tgt (f x) := by
  rw [plus_apply, hf, hg, Ob.fst_inl_apply, Ob.snd_inl_apply, Arr.apply_id hf x,
    map_zero, Ob.zip_zero_right]

@[simp] theorem plus_inl (hf : f.src = X) (hg : g.src = Y) :
    (f.plus g).comp (X.inl Y) = (f.tgt.inl g.tgt).comp f := by
  refine extA ((f.plus g).comp (X.inl Y)) ((f.tgt.inl g.tgt).comp f) ?_ rfl ?_
  · rw [Arr.src_comp, Arr.src_comp, Ob.src_inl]
    exact hf.symm
  · intro x
    exact plus_inl_apply hf hg x

@[simp] theorem plus_inr_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    (f.plus g) (X.inr Y x) = f.tgt.inr g.tgt (g x) := by
  rw [plus_apply, hf, hg, Ob.fst_inr_apply, Ob.snd_inr_apply, map_zero,
    Arr.apply_id hg x, Ob.zip_zero_left]

@[simp] theorem plus_inr (hf : f.src = X) (hg : g.src = Y) :
    (f.plus g).comp (X.inr Y) = (f.tgt.inr g.tgt).comp g := by
  refine extA ((f.plus g).comp (X.inr Y)) ((f.tgt.inr g.tgt).comp g) ?_ rfl ?_
  · rw [Arr.src_comp, Arr.src_comp, Ob.src_inr]
    exact hg.symm
  · intro x
    exact plus_inr_apply hf hg x

theorem map_plus_box (f g : C.Arr) (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    (f.plus g).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
    plus_inl hf hg, plus_inr hf hg, Arr.map_comp, Arr.map_comp, Ob.box]

theorem im_plus (f g : C.Arr) : (f.plus g).im = f.tgt.box g.tgt f.im g.im := by
  rw [Arr.im, src_plus, ← Ob.box_full_full,
    map_plus_box (f := f) (g := g) (X := f.src) (Y := g.src) rfl rfl]
  rfl

theorem graph_le_full (f : C.Arr) : f.graph ≤ (f.src.plus f.tgt).full :=
  fun _ hz => (Arr.mem_graph.mp hz).1

theorem On.graph_le_full (hf : f.On X Y) : f.graph ≤ (X.plus Y).full := by
  rw [← hf.src, ← hf.tgt]
  exact Arr.graph_le_full f

theorem graph_le_iff (h : f.Par g) : f.graph ≤ g.graph ↔ f = g := by
  constructor
  · intro hle
    refine Arr.ext h.src h.tgt fun x => ?_
    have hx : f.src.zip f.tgt x (f x) ∈ g.graph :=
      hle ((Arr.zip_mem_graph (f := f) (y := f x) (f.apply_mem x)).mpr rfl)
    have hy : g.src.zip g.tgt x (f x) ∈ g.graph := by
      simpa only [h.src, h.tgt] using hx
    exact ((Arr.zip_mem_graph (f := g) (y := f x) (h.tgt ▸ f.apply_mem x)).mp hy).symm
  · rintro rfl
    exact le_rfl

theorem graph_inj (h : f.Par g) : f.graph = g.graph ↔ f = g :=
  ⟨fun he => (graph_le_iff h).mp he.le, congrArg Arr.graph⟩

end Arr

namespace Charge

open Arr

variable (q : C.Charge)

theorem arr_plus (f g : C.Arr) : q.arr (f.plus g) = q.arr f + q.arr g := by
  change q (f.plus g).im = q f.im + q g.im
  rw [Arr.im_plus, q.box f.tgt g.tgt f.im g.im f.im_le_full g.im_le_full]

end Charge

namespace Arr

variable [C.Length]
variable {f g : C.Arr}

@[simp] theorem len_plus (f g : C.Arr) : len (f.plus g) = len f + len g :=
  (Length.charge C).arr_plus f g

end Arr

end Conjectures.Bsd.SeedC03.Sheet
