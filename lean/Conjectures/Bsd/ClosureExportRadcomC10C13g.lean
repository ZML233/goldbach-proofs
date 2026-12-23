import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13f
import Conjectures.Bsd.ClosureExportRadcomC10C13e
import Conjectures.Bsd.ClosureExportRadcomC10C13d
import Conjectures.Bsd.ClosureExportRadcomC10C13c
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC06Ext12
import Conjectures.Bsd.ClosureExportRadcomC06Ext11

/-!
BSD desk C10C13g: graph recognition and inverse laws after C10C13f.

Carrier: num (source ST/CheapProof.lean:16), inlined Mathlib-only: a linear
real-arithmetic implication obtained by linarith.

Exported pieces:
* zip extensionality: Ob.zip_eq_iff, Ob.zip_sub, Ob.exists_zip,
  Cut.ext_zip;
* graph recognition: Arr.On.mem_graph_apply, Arr.mem_graph_apply,
  Ob.exists_arr (functional relation gives an arrow by graph admissibility,
  source Cat/Graph.lean:81), Ob.IsGraph, Ob.IsGraph.exists_unique,
  Ob.IsGraph.exists_arr, Ob.isGraph_iff, Ob.ofGraph and its typings,
  Ob.graph_ofGraph, Ob.ofGraph_graph, Ob.ofGraph_apply, Arr.On.isGraph,
  Arr.isGraph;
* factorization: Arr.comp_into, Arr.apply_into_apply, Arr.into_eq,
  Arr.exists_comp_eq_iff, Arr.outOf, Arr.src_outOf, Arr.tgt_outOf,
  Arr.outOf_comp, Arr.outOf_apply_apply, Arr.outOf_eq, Arr.exists_eq_comp_iff
  (source Cat/Factor.lean);
* inverses: Arr.Iso.comp_inv, Arr.Iso.inv_comp, Arr.Iso.inv,
  Arr.Iso.inv_eq_of_right, Arr.Iso.inv_eq_of_left, Arr.Iso.inv_inv,
  Arr.Iso.inv_comp_apply, Arr.Iso.comp_inv_apply, Arr.Iso.inv_apply_apply,
  Arr.Iso.apply_inv_apply, Arr.inv_comp_eq, Arr.Iso.mul, Arr.Iso.inv_mul
  (source Cat/Factor.lean, Cat/Tensor/Wt.lean), Ob.inv_swap, Arr.inv_one_arr.

Blocked and disclosed in REPORT_c10c13g.md: weave_iso / Route.complete /
reTen_iso / wordRename_iso / wordSplit_iso / wordGroup_iso (need Route
completeness, source Cat/Tensor/Route.lean and Cat/Weave/Group.lean tail),
Weave.Good law instances, WordGrid.Valid constructors and the
Reindex/Group/Transport layer, Chart repart/Columns, GridRich.
-/

noncomputable section

open scoped Classical BigOperators
open Set Topology

namespace Conjectures.Bsd

/-- Linear real-arithmetic bound (source ST/CheapProof.lean:16, num, inlined
Mathlib-only). -/
theorem ClosureExportRadcomC10C13g :
    ∀ (ρ g t D x b₀ b y y' L z a M : ℝ),
      0 < ρ → t * g ≤ L → L = z + y' - x - y → z ≤ 0 →
      y' - y ≤ b₀ + D * g → -x / ρ ≤ a → b₀ / ρ ≤ b + M →
      g / ρ * (t - D) ≤ a + b + M := by
  intro ρ g t D x b₀ b y y' L z a M p lower loss hz upper ha hb
  rw [div_mul_eq_mul_div, div_le_iff₀ p]
  linarith [(div_le_iff₀ p).mp ha, (div_le_iff₀ p).mp hb]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03
open Ob Arr

variable {C : Sheet} [C.Tensor]
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

/-! ### zip extensionality and graph recognition -/

namespace Ob

theorem zip_eq_iff {X Y : C.Ob} {x x' y y' : C.El}
    (hx : x ∈ X.full) (hy : y ∈ Y.full) (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro e
    constructor
    · have h1 := congrArg (X.fst Y) e
      rw [Ob.fst_zip, Ob.fst_zip, Ob.id_apply hx, Ob.id_apply hx'] at h1
      exact h1
    · have h2 := congrArg (X.snd Y) e
      rw [Ob.snd_zip, Ob.snd_zip, Ob.id_apply hy, Ob.id_apply hy'] at h2
      exact h2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem zip_sub (x y x' y' : C.El) :
    X.zip Y x y - X.zip Y x' y' = X.zip Y (x - x') (y - y') := by
  rw [sub_eq_add_neg, ← Ob.zip_neg, ← Ob.zip_add, sub_eq_add_neg, sub_eq_add_neg]

theorem exists_zip {X Y : C.Ob} {z : C.El} (hz : z ∈ (X.plus Y).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨X.fst Y z, Ob.fst_mem z, X.snd Y z, Ob.snd_mem z, Ob.unzip z hz⟩

end Ob

namespace Cut

theorem ext_zip {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ (X.plus Y).full) (hV : V ≤ (X.plus Y).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V := by
  refine Cut.ext (fun z => ?_)
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip (hU hz)
    exact (h x hx y hy).mp hz
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip (hV hz)
    exact (h x hx y hy).mpr hz

end Cut

namespace Arr

theorem src_copair (f g : C.Arr) : (f.copair g).src = f.src.plus g.src := by
  unfold Arr.copair
  rfl

theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := by
  unfold Arr.copair
  rfl

theorem On.mem_graph_apply {X Y : C.Ob} {f : C.Arr} (hf : f.On X Y) (x : C.El) :
    X.zip Y x (f x) ∈ f.graph := by
  rw [hf.zip_mem_graph (x := x) (y := f x)
    (show f x ∈ Y.full from hf.tgt ▸ f.apply_mem x)]

theorem mem_graph_apply (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt x (f x) ∈ f.graph := by
  rw [Arr.zip_mem_graph (f := f) (x := x) (y := f x) (f.apply_mem x)]

end Arr

namespace Ob

/-- Functional relation gives an arrow, by graph admissibility
(source Cat/Graph.lean:81). -/
theorem exists_arr (X Y : C.Ob) (U : C.Cut) (hu : U ≤ (X.plus Y).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f : C.Arr, f.On X Y ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [Ob.zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem Y.full) (by rw [Ob.zip_zero_zero]; exact Cut.zero_mem U)
    map_add' := fun x x' => uniq (Cut.add_mem Y.full (mem x) (mem x')) (by
      rw [Ob.zip_add]
      exact Cut.add_mem U (zipval x) (zipval x'))
  }
  have hshift (a b : C.El) : X.zip Y (C.pr X a) b = X.zip Y a b := by
    show X.zip Y (X.id a) b = X.zip Y a b
    exact Ob.zip_id_left (x := a) (y := b)
  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro a
      exact uniq (mem a) (by rw [hshift]; exact zipval a)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ a ∈ X.full, X.zip Y a (val a) = z) ↔ z ∈ U
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact zipval a
        · intro hz
          obtain ⟨a, ha, b, hb, rfl⟩ := Ob.exists_zip (hu hz)
          exact ⟨a, ha, by rw [uniq hb hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : f.On X Y := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro a _ b hb
  rw [hf.zip_mem_graph hb]
  change val a = b ↔ X.zip Y a b ∈ U
  constructor
  · intro e
    rw [← e]
    exact zipval a
  · exact uniq hb

/-- Lattice characterization of graphs (source Cat/Graph.lean:122). -/
structure IsGraph (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ (X.plus Y).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

namespace IsGraph

variable {X Y : C.Ob} {U : C.Cut}

theorem exists_unique (h : X.IsGraph Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
  have hx' : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := hx'
  have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [Ob.unzip z (h.le_full hz)]
    exact hz
  refine ⟨X.snd Y z, ⟨Ob.snd_mem z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub : X.zip Y (X.fst Y z) y - X.zip Y (X.fst Y z) (X.snd Y z) ∈ U :=
    Cut.sub_mem U hzip' hzip
  rw [Ob.zip_sub, sub_self, Ob.zip_zero_left] at hsub
  have hmem : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem Y.full hy (Ob.snd_mem z), hsub⟩
  rwa [h.single, Cut.mem_bot, sub_eq_zero] at hmem

theorem exists_arr (h : X.IsGraph Y U) : ∃ f : C.Arr, f.On X Y ∧ f.graph = U :=
  Ob.exists_arr X Y U h.le_full fun _ hx => h.exists_unique hx

end IsGraph

end Ob

namespace Arr

theorem On.isGraph {X Y : C.Ob} {f : C.Arr} (hf : f.On X Y) : X.IsGraph Y f.graph := by
  refine ⟨hf.graph_le_full, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact Ob.fst_mem z
  · intro x hx
    exact ⟨X.zip Y x (f x), hf.mem_graph_apply x, by rw [Ob.fst_zip, Ob.id_apply hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← Ob.zip_zero_left, hf.zip_mem_graph hy.1, map_zero] at hz
    exact Cut.mem_bot.mpr hz.symm

theorem isGraph (f : C.Arr) : f.src.IsGraph f.tgt f.graph := (on_self f).isGraph

end Arr

namespace Ob

theorem isGraph_iff {X Y : C.Ob} {U : C.Cut} :
    X.IsGraph Y U ↔ ∃ f : C.Arr, f.On X Y ∧ f.graph = U := by
  refine ⟨fun h => h.exists_arr, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact hf.isGraph

/-- Arrow determined by U interpreted as graph, or zero on failure
(source Cat/Graph.lean:172). -/
def ofGraph (X Y : C.Ob) (U : C.Cut) : C.Arr :=
  if h : X.IsGraph Y U then h.exists_arr.choose else X.zero Y

theorem on_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).On X Y := by
  unfold ofGraph
  split
  · rename_i h
    exact h.exists_arr.choose_spec.1
  · exact ⟨rfl, rfl⟩

@[simp] theorem src_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).src = X :=
  (on_ofGraph X Y U).src

@[simp] theorem tgt_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).tgt = Y :=
  (on_ofGraph X Y U).tgt

theorem graph_ofGraph (h : X.IsGraph Y U) : (X.ofGraph Y U).graph = U := by
  rw [ofGraph, dite_eq_left h]
  exact h.exists_arr.choose_spec.2

@[simp] theorem ofGraph_graph {X Y : C.Ob} {f : C.Arr} (hf : f.On X Y) :
    X.ofGraph Y f.graph = f :=
  (graph_inj ⟨(on_ofGraph X Y f.graph).src.trans hf.src.symm,
    (on_ofGraph X Y f.graph).tgt.trans hf.tgt.symm⟩).mp (graph_ofGraph hf.isGraph)

theorem ofGraph_apply (h : X.IsGraph Y U) (hy : y ∈ Y.full) :
    X.ofGraph Y U x = y ↔ X.zip Y x y ∈ U := by
  rw [← (on_ofGraph X Y U).zip_mem_graph hy, graph_ofGraph h]

end Ob

namespace Arr

/-! ### Factorization through monos and epis (source Cat/Factor.lean) -/

section Factor

variable {i p : C.Arr}

/-- Factor through a mono on the left, provided the image fits. -/
theorem comp_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    Arr.comp i (f.into i) = f := by
  unfold Arr.into
  apply Arr.pick_spec (X := f.src) (Y := i.src) (P := fun g => Arr.comp i g = f)
  let R : C.Cut := (f.copair (-i)).ker
  have mem {x y : C.El} : f.src.zip i.src x y ∈ R ↔ f x = i y := by
    have hmem : f.src.zip i.src x y ∈ (f.copair (-i)).src.full := by
      rw [src_copair, Arr.src_neg]
      exact Ob.zip_mem (X := f.src) (Y := i.src) x y
    rw [show R = (f.copair (-i)).ker from rfl, Arr.mem_ker, and_iff_right hmem]
    have hc : (f.copair (-i)) (f.src.zip i.src x y) = f x - i y := by
      have hneg : (-i).src = i.src := Arr.src_neg i
      unfold Arr.copair
      rw [Arr.add_apply (f := Arr.comp f (f.src.fst (-i).src))
        (g := Arr.comp (-i) (f.src.snd (-i).src)) ⟨rfl, t⟩]
      rw [Arr.comp_apply f (f.src.fst (-i).src) (f.src.zip i.src x y),
        Arr.comp_apply (-i) (f.src.snd (-i).src) (f.src.zip i.src x y)]
      rw [hneg, Ob.fst_zip, Ob.snd_zip, Arr.neg_apply,
        Arr.apply_id (f := f) rfl x, Arr.apply_id (f := i) rfl y, sub_eq_add_neg]
    rw [hc, sub_eq_zero]
  have total (x : C.El) :
      ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ R := by
    obtain ⟨y, hy, e⟩ := Arr.mem_im.mp (h (Arr.apply_mem_im f x))
    exact ⟨y, ⟨hy, mem.mpr e.symm⟩,
      fun _ hy' => m.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g, hg, he⟩ := Ob.exists_arr f.src i.src R
    (by
      show (f.copair (-i)).ker ≤ (f.src.plus i.src).full
      rw [show f.src.plus i.src = (f.copair (-i)).src by rw [src_copair, Arr.src_neg]]
      exact Arr.ker_le_full (f.copair (-i)))
    (fun x _ => total x)
  have eq : Arr.comp i g = f := by
    refine Arr.ext hg.src t.symm (fun x => ?_)
    exact (mem.mp (he ▸ hg.mem_graph_apply x)).symm
  exact ⟨g, ⟨hg, eq⟩, fun _ hh => m.cancel hh.1.tgt hg.tgt (hh.2.trans eq.symm)⟩

theorem apply_into_apply (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) (x : C.El) :
    i (f.into i x) = f x := Arr.congr_apply (comp_into m t h) x

theorem into_eq (m : i.Mono) (mid : g.tgt = i.src) (e : Arr.comp i g = f) : f.into i = g := by
  subst f
  exact m.cancel (Arr.tgt_into (Arr.comp i g) i) mid
    (comp_into (i := i) (f := Arr.comp i g) m rfl (Arr.im_comp_le_im i g))

theorem exists_comp_eq_iff (m : i.Mono) (t : f.tgt = i.tgt) :
    (∃ g, g.On f.src i.src ∧ Arr.comp i g = f) ↔ f.im ≤ i.im := by
  constructor
  · rintro ⟨g, _, rfl⟩
    exact Arr.im_comp_le_im i g
  · intro h
    exact ⟨f.into i, ⟨Arr.src_into f i, Arr.tgt_into f i⟩, comp_into m t h⟩

/-- Factor f out of the target of p, solving ? ⊚ p = f (source Cat/Sub.lean:35). -/
def outOf (f p : C.Arr) : C.Arr :=
  pick p.tgt f.tgt (fun g => Arr.comp g p = f)

@[simp] theorem src_outOf (f p : C.Arr) : (f.outOf p).src = p.tgt := (pick_on ..).src
@[simp] theorem tgt_outOf (f p : C.Arr) : (f.outOf p).tgt = f.tgt := (pick_on ..).tgt

/-- Factor through an epi on the right, provided kernel containment. -/
theorem outOf_comp (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    Arr.comp (f.outOf p) p = f := by
  unfold Arr.outOf
  apply Arr.pick_spec (X := p.tgt) (Y := f.tgt) (P := fun g => Arr.comp g p = f)
  let R : C.Cut := (p.pair f).im
  have mem (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ R := by
    show p.tgt.zip f.tgt (p x) (f x) ∈ (p.pair f).im
    rw [← Arr.pair_apply (f := p) (g := f) s.symm x]
    exact Arr.apply_mem_im (p.pair f) x
  have total (y : C.El) (hy : y ∈ p.tgt.full) :
      ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ R := by
    obtain ⟨x, hx, rfl⟩ := e.surj hy
    refine ⟨f x, ⟨f.apply_mem x, mem x⟩, ?_⟩
    rintro z ⟨hz, hz'⟩
    obtain ⟨x', hx', eq⟩ := Arr.mem_im.mp hz'
    rw [Arr.pair_apply (f := p) (g := f) s.symm x',
      Ob.zip_eq_iff (p.apply_mem x') (f.apply_mem x') hy hz] at eq
    have hk : x' - x ∈ p.ker := Arr.mem_ker.mpr
      ⟨Cut.sub_mem p.src.full hx' hx, by rw [map_sub, eq.1, sub_self]⟩
    simpa only [map_sub, eq.2, sub_eq_zero] using (Arr.mem_ker.mp (h hk)).2
  obtain ⟨g, hg, he⟩ := p.tgt.exists_arr f.tgt R
    (by
      show (p.pair f).im ≤ (p.tgt.plus f.tgt).full
      rw [show p.tgt.plus f.tgt = (p.pair f).tgt by rw [Arr.tgt_pair]]
      exact Arr.im_le_full (p.pair f)) total
  have eq : Arr.comp g p = f := by
    refine Arr.ext s.symm hg.tgt (fun x => ?_)
    exact (hg.zip_mem_graph (f.apply_mem x)).mp (he.symm ▸ mem x)
  exact ⟨g, ⟨hg, eq⟩, fun _ hh => e.cancel hh.1.src.symm hg.src.symm (hh.2.trans eq.symm)⟩

theorem outOf_apply_apply (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) (x : C.El) :
    f.outOf p (p x) = f x := Arr.congr_apply (outOf_comp e s h) x

theorem outOf_eq (e : p.Epi) (mid : p.tgt = g.src) (he : Arr.comp g p = f) :
    f.outOf p = g := by
  subst f
  exact e.cancel (Arr.src_outOf (Arr.comp g p) p).symm mid
    (outOf_comp (f := Arr.comp g p) e rfl (Arr.ker_le_ker_comp g p))

theorem exists_eq_comp_iff (e : p.Epi) (s : f.src = p.src) :
    (∃ g, g.On p.tgt f.tgt ∧ Arr.comp g p = f) ↔ p.ker ≤ f.ker := by
  constructor
  · rintro ⟨g, _, rfl⟩
    exact Arr.ker_le_ker_comp g p
  · intro h
    exact ⟨f.outOf p, ⟨Arr.src_outOf f p, Arr.tgt_outOf f p⟩, outOf_comp e s h⟩

end Factor

/-! ### Inverse of an isomorphism (source Cat/Factor.lean, Cat/Tensor/Wt.lean) -/

section Iso

theorem Iso.comp_inv (i : f.Iso) : Arr.comp f f.inv = f.tgt.id :=
  comp_into (i := f) (f := f.tgt.id) i.mono rfl (by rw [Ob.im_id, i.epi.im])

theorem Iso.inv_comp (i : f.Iso) : Arr.comp f.inv f = f.src.id := by
  apply i.mono.cancel (by rw [Arr.tgt_comp, Arr.tgt_inv]) (by rw [Ob.tgt_id])
  rw [← Arr.comp_assoc, i.comp_inv]
  rw [Arr.id_comp (f := f) (X := f.tgt) rfl, Arr.comp_id (f := f) (X := f.src) rfl]

theorem Iso.inv (i : f.Iso) : f.inv.Iso := by
  refine ⟨Arr.mono_of_left_inv (f := f.inv) (g := f) ?_,
    Arr.epi_of_right_inv (f := f.inv) (g := f) ?_⟩
  · rw [i.comp_inv, Arr.src_inv]
  · rw [i.inv_comp, Arr.tgt_inv]

theorem Iso.inv_eq_of_right (i : f.Iso) (mid : g.tgt = f.src)
    (e : Arr.comp f g = f.tgt.id) : f.inv = g :=
  into_eq i.mono mid e

theorem Iso.inv_eq_of_left (i : f.Iso) (mid : f.tgt = g.src)
    (e : Arr.comp g f = f.src.id) : f.inv = g :=
  i.epi.cancel (Arr.src_inv f).symm mid (i.inv_comp.trans e.symm)

theorem Iso.inv_inv (i : f.Iso) : f.inv.inv = f :=
  i.inv.inv_eq_of_right (Arr.src_inv f).symm (by rw [i.inv_comp, Arr.tgt_inv])

theorem Iso.inv_comp_apply (i : f.Iso) (x : C.El) : f.inv (f x) = f.src.id x :=
  Arr.congr_apply i.inv_comp x

theorem Iso.comp_inv_apply (i : f.Iso) (y : C.El) : f (f.inv y) = f.tgt.id y :=
  Arr.congr_apply i.comp_inv y

theorem Iso.inv_apply_apply (i : f.Iso) (hx : x ∈ f.src.full) : f.inv (f x) = x :=
  (i.inv_comp_apply x).trans (Ob.id_apply hx)

theorem Iso.apply_inv_apply (i : f.Iso) (hy : y ∈ f.tgt.full) : f (f.inv y) = y :=
  (i.comp_inv_apply y).trans (Ob.id_apply hy)

theorem inv_comp_eq (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    (Arr.comp g f).inv = Arr.comp f.inv g.inv := by
  apply (ig.comp i mid).inv_eq_of_right
    (by rw [Arr.tgt_comp, Arr.tgt_inv, Arr.src_comp])
  rw [Arr.comp_assoc g f (Arr.comp f.inv g.inv), ← Arr.comp_assoc f f.inv g.inv,
    i.comp_inv, mid, Arr.id_comp (f := g.inv) (X := g.src) (Arr.tgt_inv g), ig.comp_inv]
  rfl

theorem Iso.mul (hf : f.Iso) (hg : g.Iso) : (f * g).Iso := by
  constructor
  · apply Arr.mono_of_left_inv (g := f.inv * g.inv)
    rw [← (inferInstance : C.Tensor).comp_mul_comp (f := f.inv) (g := f) (h := g.inv) (k := g)
      (Arr.src_inv f).symm (Arr.src_inv g).symm,
      hf.inv_comp, hg.inv_comp, (inferInstance : C.Tensor).src_mul,
      (inferInstance : C.Tensor).id_mul]
  · apply Arr.epi_of_right_inv (g := f.inv * g.inv)
    rw [← (inferInstance : C.Tensor).comp_mul_comp (f := f) (g := f.inv) (h := g) (k := g.inv)
      (Arr.tgt_inv f) (Arr.tgt_inv g),
      hf.comp_inv, hg.comp_inv, (inferInstance : C.Tensor).tgt_mul,
      (inferInstance : C.Tensor).id_mul]

theorem Iso.inv_mul (hf : f.Iso) (hg : g.Iso) : (f * g).inv = f.inv * g.inv := by
  apply (hf.mul hg).inv_eq_of_right
    (by rw [(inferInstance : C.Tensor).tgt_mul, Arr.tgt_inv, Arr.tgt_inv,
      (inferInstance : C.Tensor).src_mul])
  rw [← (inferInstance : C.Tensor).comp_mul_comp (f := f) (g := f.inv) (h := g) (k := g.inv)
    (Arr.tgt_inv f) (Arr.tgt_inv g),
    hf.comp_inv, hg.comp_inv, (inferInstance : C.Tensor).tgt_mul,
    (inferInstance : C.Tensor).id_mul]

end Iso

end Arr

namespace Ob

theorem inv_swap (X Y : C.Ob) : (X.swap Y).inv = Y.swap X := by
  refine (iso_swap X Y).inv_eq_of_right ?_ ?_
  · rw [show (Y.swap X).tgt = X * Y from ((inferInstance : C.Tensor).braid_on Y X).tgt,
      show (X.swap Y).src = X * Y from ((inferInstance : C.Tensor).braid_on X Y).src]
  · rw [show (X.swap Y).tgt = Y * X from ((inferInstance : C.Tensor).braid_on X Y).tgt,
      ← (inferInstance : C.Tensor).braid_braid X Y]
    rfl

end Ob

namespace Arr

theorem inv_one_arr : (1 : C.Arr).inv = 1 := by
  have hsrc : (1 : C.Arr).src = 1 := by
    rw [← (inferInstance : C.Tensor).id_one]
    exact Ob.src_id (1 : C.Ob)
  have htgt : (1 : C.Arr).tgt = 1 := by
    rw [← (inferInstance : C.Tensor).id_one]
    exact Ob.tgt_id (1 : C.Ob)
  have hiso : (1 : C.Arr).Iso := by
    rw [← (inferInstance : C.Tensor).id_one]
    exact Arr.iso_one (1 : C.Ob)
  refine hiso.inv_eq_of_right ?_ ?_
  · rw [htgt, hsrc]
  · rw [htgt, ← (inferInstance : C.Tensor).id_one]
    exact Arr.id_comp (f := (1 : C.Ob).id) (X := (1 : C.Ob)) (Ob.tgt_id (1 : C.Ob))

end Arr

end Conjectures.Bsd.SeedC03.Sheet
