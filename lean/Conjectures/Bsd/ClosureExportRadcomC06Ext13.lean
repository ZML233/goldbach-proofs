import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext12

/-!
BSD desk C06Ext13: Cat.Plus projection laws (fst_plus, snd_plus) and the
associated Box/plus laws (comap_plus_box, ker_plus), the pair kernel
(ker_pair, Mono.pair_right), and the remainder of Cat.Sub (proj_eq_zero
through ker_cls/map_ker_cls).
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: (-1) * j = -j in the quaternions. -/
theorem ClosureExportRadcomC06Ext13 :
    (-1 : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, -1, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {C : Sheet}

namespace Arr

variable {f g : C.Arr} {X Y : C.Ob} {U V : C.Cut} {x : C.El}

theorem ker_pair (h : f.src = g.src) : (f.pair g).ker = f.ker ⊓ g.ker := by
  apply Cut.ext
  intro x
  rw [Arr.mem_ker, Cut.mem_inf, Arr.mem_ker, Arr.mem_ker, Arr.pair_apply h x]
  have hz : f.tgt.zip g.tgt (f x) (g x) = 0 ↔ f x = 0 ∧ g x = 0 := by
    constructor
    · intro h0
      constructor
      · have h := congrArg (f.tgt.fst g.tgt) h0
        rw [Ob.fst_zip, map_zero] at h
        rwa [Ob.id_apply (f.apply_mem x)] at h
      · have h := congrArg (f.tgt.snd g.tgt) h0
        rw [Ob.snd_zip, map_zero] at h
        rwa [Ob.id_apply (g.apply_mem x)] at h
    · rintro ⟨hfx, hgx⟩
      rw [hfx, hgx, Ob.zip_zero_zero]
  constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨hfx, hgx⟩ := hz.mp h0
    exact ⟨⟨hx, hfx⟩, ⟨h ▸ hx, hgx⟩⟩
  · rintro ⟨⟨hx, hfx⟩, ⟨_, hgx⟩⟩
    exact ⟨hx, hz.mpr ⟨hfx, hgx⟩⟩

theorem Mono.pair_right (hg : g.Mono) (h : f.src = g.src) : (f.pair g).Mono := by
  rw [Mono, ker_pair h, hg.ker, inf_bot_eq]

theorem fst_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y ((f.plus g) x) = f (f.src.fst g.src x) := by
  rw [plus_apply, hf, hg, Ob.fst_zip]
  exact Ob.id_apply (hf ▸ f.apply_mem (f.src.fst g.src x))

theorem fst_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    (X.fst Y).comp (f.plus g) = f.comp (f.src.fst g.src) := by
  refine extA ((X.fst Y).comp (f.plus g)) (f.comp (f.src.fst g.src)) rfl hf.symm ?_
  intro x
  exact fst_plus_apply hf hg x

theorem snd_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.snd Y ((f.plus g) x) = g (f.src.snd g.src x) := by
  rw [plus_apply, hf, hg, Ob.snd_zip]
  exact Ob.id_apply (hg ▸ g.apply_mem (f.src.snd g.src x))

theorem snd_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    (X.snd Y).comp (f.plus g) = g.comp (f.src.snd g.src) := by
  refine extA ((X.snd Y).comp (f.plus g)) (g.comp (f.src.snd g.src)) rfl hg.symm ?_
  intro x
  exact snd_plus_apply hf hg x

theorem comap_plus_box (f g : C.Arr) (hf : f.tgt = X) (hg : g.tgt = Y) (U V : C.Cut) :
    (f.plus g).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  have h1 : (f.plus g).comap ((X.fst Y).comap U) =
      (f.src.fst g.src).comap (f.comap U) := by
    rw [← Arr.comap_comp (f := f.plus g) (g := X.fst Y) (by rw [tgt_plus, hf, hg, Ob.src_fst]) U,
      fst_plus hf hg]
    exact Arr.comap_comp (f := f.src.fst g.src) (g := f) rfl U
  have h2 : (f.plus g).comap ((X.snd Y).comap V) =
      (f.src.snd g.src).comap (g.comap V) := by
    rw [← Arr.comap_comp (f := f.plus g) (g := X.snd Y) (by rw [tgt_plus, hf, hg, Ob.src_snd]) V,
      snd_plus hf hg]
    exact Arr.comap_comp (f := f.src.snd g.src) (g := g) rfl V
  rw [Ob.box_eq, Arr.comap_inf, h1, h2, Ob.box_eq]

theorem ker_plus (f g : C.Arr) : (f.plus g).ker = f.src.box g.src f.ker g.ker := by
  rw [Arr.ker, ← Ob.box_bot_bot (X := f.tgt) (Y := g.tgt),
    comap_plus_box (f := f) (g := g) (X := f.tgt) (Y := g.tgt) rfl rfl ⊥ ⊥]
  rfl

end Arr

namespace Ob

variable {X Y : C.Ob} {U V : C.Cut} {x y z : C.El}

section SubRemainder

variable [C.Ab]

theorem proj_eq_zero (X : C.Ob) (hx : x ∈ X.full) :
    X.proj U x = 0 ↔ x ∈ U := by
  have h := Arr.mem_ker (f := X.proj U) (x := x)
  rw [ker_proj_inf X U, src_proj X U, Cut.mem_inf, and_iff_left hx,
    and_iff_right hx] at h
  exact h.symm

theorem proj_apply_eq_zero (X : C.Ob) (hx : x ∈ U) : X.proj U x = 0 := by
  rw [← Arr.apply_id (f := X.proj U) (src_proj X U)]
  exact (proj_eq_zero (X := X) (U := U) (x := X.id x) (X.id_mem x)).mpr
    (X.id_mem_of_mem hx)

theorem proj_eq_proj (X : C.Ob) (hx : x ∈ X.full) (hy : y ∈ X.full) :
    X.proj U x = X.proj U y ↔ x - y ∈ U := by
  rw [← sub_eq_zero, ← map_sub]
  exact proj_eq_zero (X := X) (U := U) (x := x - y) (Cut.sub_mem X.full hx hy)

@[simp] theorem map_proj_self (X : C.Ob) (U : C.Cut) : (X.proj U).map U = ⊥ := by
  apply bot_unique
  rw [Arr.map_le_iff]
  intro x hx
  exact Cut.mem_bot.mpr (proj_apply_eq_zero (X := X) (U := U) (x := x) hx)

@[simp] theorem iso_proj_bot (X : C.Ob) : (X.proj ⊥).Iso :=
  ⟨ker_proj (X := X) (U := ⊥) bot_le, epi_proj X ⊥⟩

theorem exact_incl_proj (X : C.Ob) (U : C.Cut) : Exact (X.incl U) (X.proj U) where
  mid := by rw [tgt_incl, src_proj]
  eq := by rw [im_incl_inf, ker_proj_inf]

theorem shortExact (X : C.Ob) (U : C.Cut) : ShortExact (X.incl U) (X.proj U) where
  mid := by rw [tgt_incl, src_proj]
  eq := by rw [im_incl_inf, ker_proj_inf]
  mono := mono_incl X U
  epi := epi_proj X U

@[simp] theorem proj_comp_incl (X : C.Ob) (U : C.Cut) :
    (X.proj U).comp (X.incl U) = (X.sub U).zero (X.quot U) :=
  Arr.Exact.comp (exact_incl_proj X U)

@[simp] theorem src_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).src = X.sub V :=
  src_proj (X.sub V) ((X.incl V).comap U)

@[simp] theorem tgt_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).tgt = X.cell U V := rfl

@[simp] theorem epi_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).Epi :=
  epi_proj (X.sub V) ((X.incl V).comap U)

theorem ker_cls (X : C.Ob) (U V : C.Cut) :
    (X.cls U V).ker = (X.incl V).comap U :=
  ker_proj (X := X.sub V) (U := (X.incl V).comap U)
    (Arr.comap_le_full (X.incl V) U)

theorem map_ker_cls (h : U ≤ V) (hv : V ≤ X.full) :
    (X.incl V).map (X.cls U V).ker = U := by
  rw [ker_cls]
  apply le_antisymm
  · rw [Arr.map_le_iff]
    intro x hx
    exact (Arr.mem_comap.mp hx).2
  · intro y hy
    have hyV : y ∈ V := h hy
    have hym : y ∈ (X.incl V).im := by rw [im_incl hv]; exact hyV
    obtain ⟨x, hxsrc, hxy⟩ := Arr.mem_im.mp hym
    exact (Arr.mem_map).mpr ⟨x, Arr.mem_comap.mpr ⟨hxsrc, hxy ▸ hy⟩, hxy⟩

end SubRemainder

end Ob

end Conjectures.Bsd.SeedC03.Sheet
