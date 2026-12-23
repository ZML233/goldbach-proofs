import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.ClosureP15RfLocalIso : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) [F.Total]
    {p : Nat.Primes} {f : W.C.Arr} (h : (W.place p).LocalIso f), (V.place p).LocalIso (F.arr f)) := by
  intro W V hw hv F z H ht p f h d hd
  rw [← H.redArr]
  let a := (W.place p).redArr d f
  have ha : a.Iso := h d hd
  have ex (x : W.C.El) := ha.2.surj (a.tgt.id_mem x)
  choose g hg he using ex

  let b : W.C.El →+ W.C.El := {
    toFun := g
    map_zero' := by
      apply ha.1.inj (hg _) (Cut.zero_mem _)
      rw [he, map_zero, map_zero]
    map_add' := by
      intro x y
      apply ha.1.inj (hg _) (Cut.add_mem _ (hg _) (hg _))
      rw [he, map_add, map_add, he, he]
  }
  have left (x : W.C.El) : g (a x) = a.src.id x := by
    apply ha.1.inj (hg _) (a.src.id_mem x)
    rw [he, Ob.id_apply (a.apply_mem x), Arr.apply_id (f := a) rfl]
  have good : b ∈ W.C.arrows a.tgt a.src := by
    refine W.C.graph_rule a.tgt a.src b ?_ hg ?_
    · intro x
      change g (a.tgt.id x) = g x
      ·
        apply ha.1.inj (hg _) (hg _)
        rw [he, he, Ob.id_apply (a.tgt.id_mem x)]
    · have eq : (W.C.fiber a.tgt).map
          (W.C.inl a.tgt a.src + (W.C.inr a.tgt a.src).comp b) = (a.pair a.src.id).im.sg := by
        ext t
        change (∃ x ∈ a.tgt.full, a.tgt.zip a.src x (g x) = t) ↔ t ∈ (a.pair a.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨g x, hg x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, he, Ob.id_apply hx,
            Ob.id_apply (hg x), Ob.tgt_id]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨a x, a.apply_mem x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, Ob.tgt_id, left]
      rw [eq]
      exact (a.pair a.src.id).im.adm
  let i : W.C.Arr := ⟨a.tgt, a.src, b, good⟩
  have li : Arr.comp i a = a.src.id := Arr.extA _ _ rfl rfl left
  have ri : Arr.comp a i = a.tgt.id := Arr.extA _ _ rfl rfl he
  change (F.arr a).Iso
  constructor
  · apply Arr.mono_of_left_inv (g := F.arr i)
    rw [← F.arr_compT i a rfl, li, F.arr_idT, F.src_arr]
  · apply Arr.epi_of_right_inv (g := F.arr i)
    rw [← F.arr_compT a i rfl, ri, F.arr_idT, F.tgt_arr]
