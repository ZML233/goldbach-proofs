import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext9

/-!
BSD desk C06Ext10: fourth slice of the Cat/UP split.
Cat.Plus element/zip API (zip and its projection laws), the pair evaluation
laws, Graph membership and On.zip_mem_graph, Mono.pair_left, Cat.ImageAdd
ker_sub_eq, the graph part of Cat.Length.Arr (graph_inf, gap_graph,
arr_sub_comm, len_sub_comm, len_graph_inf, gap_graph, dist_graph), and the
remaining Charge/Length graph formulas.
Cat.Box/Cat.Sub/Cat.Graph beyond these minimal lemmas and the Box/Sub/Coker/Ab
block of Cat.Length.Basic remain out of scope; see REPORT for measured gaps.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic units k and i satisfy k * i = j. -/
theorem ClosureExportRadcomC06Ext10 :
    (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {C : Sheet}

namespace Ob

variable {X Y : C.Ob}

theorem src_fst (X Y : C.Ob) : (X.fst Y).src = X.plus Y := rfl
theorem tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
theorem src_snd (X Y : C.Ob) : (X.snd Y).src = X.plus Y := rfl
theorem tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
theorem src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
theorem tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = X.plus Y := rfl
theorem src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
theorem tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = X.plus Y := rfl

theorem fst_mem (z : C.El) : X.fst Y z ∈ X.full := (X.fst Y).apply_mem z
theorem snd_mem (z : C.El) : X.snd Y z ∈ Y.full := (X.snd Y).apply_mem z

def zip (X Y : C.Ob) (x y : C.El) : C.El := X.inl Y x + X.inr Y y

@[simp] theorem zip_mem (x y : C.El) : X.zip Y x y ∈ (X.plus Y).full :=
  Cut.add_mem _ ((X.inl Y).apply_mem x) ((X.inr Y).apply_mem y)

@[simp] theorem fst_zip (x y : C.El) : X.fst Y (X.zip Y x y) = X.id x :=
  C.fst_pair X Y x y

@[simp] theorem snd_zip (x y : C.El) : X.snd Y (X.zip Y x y) = Y.id y :=
  C.snd_pair X Y x y

@[simp] theorem zip_fst_snd (z : C.El) :
    X.zip Y (X.fst Y z) (X.snd Y z) = (X.plus Y).id z :=
  C.pair_fst_snd X Y z

@[simp] theorem zip_zero_right (x : C.El) : X.zip Y x 0 = X.inl Y x := by
  simp [zip]

@[simp] theorem zip_zero_left (y : C.El) : X.zip Y 0 y = X.inr Y y := by
  simp [zip]

theorem zip_zero_zero : X.zip Y 0 0 = 0 := by simp

@[simp] theorem id_zip (x y : C.El) : (X.plus Y).id (X.zip Y x y) = X.zip Y x y :=
  Ob.id_apply (zip_mem x y)

@[simp] theorem zip_id_left (x y : C.El) : X.zip Y (X.id x) y = X.zip Y x y := by
  rw [zip, Arr.apply_id (src_inl X Y)]
  rfl

@[simp] theorem zip_id_right (x y : C.El) : X.zip Y x (Y.id y) = X.zip Y x y := by
  rw [zip, Arr.apply_id (src_inr X Y)]
  rfl

theorem zip_add (x x' y y' : C.El) :
    X.zip Y (x + x') (y + y') = X.zip Y x y + X.zip Y x' y' := by
  simp only [zip, map_add]
  exact add_add_add_comm ..

theorem zip_neg (x y : C.El) : X.zip Y (-x) (-y) = -X.zip Y x y := by
  rw [zip, zip, map_neg, map_neg, neg_add]

@[simp] theorem fst_inl_apply (x : C.El) : X.fst Y (X.inl Y x) = X.id x := by
  rw [← zip_zero_right (X := X) (Y := Y) (x := x), fst_zip]

@[simp] theorem fst_inl : (X.fst Y).comp (X.inl Y) = X.id := by
  refine Arr.extA ((X.fst Y).comp (X.inl Y)) X.id rfl rfl ?_
  intro x
  exact fst_inl_apply x

@[simp] theorem fst_inr_apply (x : C.El) : X.fst Y (X.inr Y x) = 0 := by
  rw [← zip_zero_left (X := X) (Y := Y) (y := x), fst_zip]
  exact map_zero (X.id.run)

@[simp] theorem fst_inr : (X.fst Y).comp (X.inr Y) = Y.zero X := by
  refine Arr.extA ((X.fst Y).comp (X.inr Y)) (Y.zero X) rfl rfl ?_
  intro x
  exact fst_inr_apply x

@[simp] theorem snd_inl_apply (x : C.El) : X.snd Y (X.inl Y x) = 0 := by
  rw [← zip_zero_right (X := X) (Y := Y) (x := x), snd_zip]
  exact map_zero (Y.id.run)

@[simp] theorem snd_inl : (X.snd Y).comp (X.inl Y) = X.zero Y := by
  refine Arr.extA ((X.snd Y).comp (X.inl Y)) (X.zero Y) rfl rfl ?_
  intro x
  exact snd_inl_apply x

@[simp] theorem snd_inr_apply (x : C.El) : X.snd Y (X.inr Y x) = Y.id x := by
  rw [← zip_zero_left (X := X) (Y := Y) (y := x), snd_zip]

@[simp] theorem snd_inr : (X.snd Y).comp (X.inr Y) = Y.id := by
  refine Arr.extA ((X.snd Y).comp (X.inr Y)) Y.id rfl rfl ?_
  intro x
  exact snd_inr_apply x

theorem unzip (z : C.El) (hz : z ∈ (X.plus Y).full) :
    X.zip Y (X.fst Y z) (X.snd Y z) = z := by
  rw [zip_fst_snd, Ob.id_apply hz]

end Ob

namespace Arr

open Cut

variable {f g : C.Arr} {X Y : C.Ob} {U V : C.Cut} {x y z : C.El}

@[simp] theorem src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem tgt_pair (f g : C.Arr) : (f.pair g).tgt = f.tgt.plus g.tgt := rfl

theorem pair_apply' (f g : C.Arr) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g (f.src.id x)) := by
  unfold Ob.zip
  exact congrArg (fun t => f.tgt.inl g.tgt (f x) + t)
    (id_apply_apply (f := f.tgt.inr g.tgt) rfl (g (f.src.id x)))

theorem pair_apply (h : f.src = g.src) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g x) := by
  rw [pair_apply', apply_id (f := g) h.symm]

theorem pair_apply_id (f : C.Arr) (x : C.El) :
    f.src.id.pair f x = f.src.zip f.tgt (f.src.id x) (f x) := by
  rw [pair_apply' (f := f.src.id) (g := f) x, Ob.tgt_id, Ob.src_id, apply_id (f := f) rfl x]

theorem fst_comp_pair (f g : C.Arr) :
    (f.tgt.fst g.tgt).comp (f.pair g) = f := by
  refine extA ((f.tgt.fst g.tgt).comp (f.pair g)) f rfl rfl ?_
  intro x
  change f.tgt.fst g.tgt ((f.pair g) x) = f x
  rw [pair_apply' (f := f) (g := g) x, Ob.fst_zip, Ob.id_apply (f.apply_mem x)]

theorem Mono.pair_left (hf : f.Mono) (g : C.Arr) : (f.pair g).Mono :=
  Mono.of_comp (g := f.tgt.fst g.tgt) (by rw [fst_comp_pair]; exact hf)

theorem mem_graph : z ∈ f.graph ↔ z ∈ (f.src.plus f.tgt).full ∧
    f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, f.src.id.pair f x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    constructor
    · rw [pair_apply_id f x]
      exact Ob.zip_mem (X := f.src) (Y := f.tgt) (f.src.id x) (f x)
    · rw [pair_apply_id f x, Ob.fst_zip, Ob.snd_zip,
        Ob.id_apply (f.src.id_mem x), Ob.id_apply (f.apply_mem x),
        apply_id (f := f) rfl x]
  · rintro ⟨hz, he⟩
    refine ⟨f.src.fst f.tgt z, Ob.fst_mem z, ?_⟩
    rw [pair_apply_id f (f.src.fst f.tgt z), Ob.id_apply (Ob.fst_mem z), he]
    exact Ob.unzip (z := z) hz

theorem On.mem_graph (hf : f.On X Y) : z ∈ f.graph ↔ z ∈ (X.plus Y).full ∧
    f (X.fst Y z) = X.snd Y z := by
  rw [Arr.mem_graph, hf.src, hf.tgt]

theorem On.zip_mem_graph (hf : f.On X Y) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ f.graph ↔ f x = y := by
  rw [hf.mem_graph, and_iff_right (Ob.zip_mem (X := X) (Y := Y) x y),
    Ob.fst_zip, Ob.snd_zip, apply_id (f := f) hf.src x, Ob.id_apply hy]

theorem zip_mem_graph (hy : y ∈ f.tgt.full) :
    f.src.zip f.tgt x y ∈ f.graph ↔ f x = y :=
  (Arr.on_self f).zip_mem_graph hy

theorem ker_sub_eq (p : f.Par g) :
    (f - g).ker = (f.src.id.pair f).comap g.graph := by
  apply Cut.ext
  intro x
  rw [mem_ker, mem_comap, src_pair, Ob.src_id]
  have hz : x ∈ f.src.full ∧ (f - g) x = 0 ↔
      x ∈ f.src.full ∧ (f.src.id.pair f) x ∈ g.graph := by
    rw [pair_apply_id f x]
    have hzg : f.src.zip f.tgt (f.src.id x) (f x) ∈ g.graph ↔ g (f.src.id x) = f x :=
      On.zip_mem_graph (f := g) (X := f.src) (Y := f.tgt)
        (x := f.src.id x) (y := f x) ⟨p.src.symm, p.tgt.symm⟩ (f.apply_mem x)
    rw [hzg, apply_id (f := g) p.src.symm x, sub_apply p x, sub_eq_zero]
    exact and_congr Iff.rfl eq_comm
  exact hz

end Arr

namespace Charge

open Arr

variable (q : C.Charge)
variable {f g : C.Arr}

theorem graph (f : C.Arr) : q f.graph = q.obj f.src :=
  q.arr_mono (Mono.pair_left (f.src.mono_id) f)

theorem graph_inf (p : f.Par g) : q (f.graph ⊓ g.graph) = q (f - g).ker := by
  rw [Arr.ker_sub_eq p, q.comap_mono_arr (Mono.pair_left (f.src.mono_id) f)]
  rfl

theorem gap_graph (p : f.Par g) : q.gap f.graph g.graph = q.arr (f - g) := by
  rw [Charge.gap, q.graph_inf p, q.graph]
  exact (eq_sub_of_add_eq (q.arr_add_ker (f - g))).symm

theorem arr_sub_comm (p : f.Par g) : q.arr (f - g) = q.arr (g - f) := by
  rw [← q.gap_graph p, ← q.gap_graph p.symm, Charge.gap, Charge.gap,
    inf_comm, q.graph, q.graph, p.src]

end Charge

namespace Arr

variable [C.Length]
variable {f g : C.Arr}

theorem len_sub_comm (p : f.Par g) : len (f - g) = len (g - f) :=
  (Length.charge C).arr_sub_comm p

theorem len_graph_inf (p : f.Par g) : len (f.graph ⊓ g.graph) = len (f - g).ker :=
  (Length.charge C).graph_inf p

theorem gap_graph (p : f.Par g) : gap f.graph g.graph = len (f - g) :=
  (Length.charge C).gap_graph p

theorem dist_graph (p : f.Par g) : dist f.graph g.graph = 2 * len (f - g) := by
  rw [Cut.dist_eq, d1_eq, gap_graph p, gap_graph p.symm, len_sub_comm p, two_mul]

end Arr

end Conjectures.Bsd.SeedC03.Sheet
