import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Compiler

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP
namespace PR
open Primrec
variable {α : Type} [Primcodable α] {S : α → Sheet}

theorem raw_prim : Primrec raw :=
  list_flatMap (g:=fun (_ : List ℕ) n => List.replicate n false ++ [true]) .id
    (list_append.comp (blacks .snd) (.const [true])).to₂

theorem rotated_prim : Primrec rotated :=
  list_flatMap (g:=fun (_ : List ℕ) n => true :: List.replicate n false) .id
    (list_cons.comp (.const true) (blacks .snd)).to₂

theorem glyphs (ht : Primrec (fun a => (S a).t)) (hd : Primrec (fun a => (S a).d))
    {b : α → Bool} (hb : Primrec b) :
    Primrec (fun a => (S a).glyph (b a)) := by
  have h₁ : Primrec (fun a => (S a).gap true) :=
    nat_sub.comp (nat_mul.comp (.const 1) hd) (.const 1)
  have h₂ : Primrec (fun a => (S a).gap false) :=
    nat_sub.comp (nat_mul.comp (nat_add.comp ht (.const 1)) hd) (.const 1)
  exact Primrec.ite (Primrec.eq.comp hb (.const true))
    (list_cons.comp h₁ (.const [])) (list_cons.comp h₂ (replicate_prim.comp
      (nat_sub.comp ht (.const 1)) h₁))

theorem tiles (ht : Primrec (fun a => (S a).t)) (hd : Primrec (fun a => (S a).d))
    (hw : Primrec (fun a => (S a).W)) : Primrec (fun a => (S a).tiles) := by
  have hh : Primrec (fun a => (S a).header) :=
    list_append.comp (whites (nat_sub.comp ht (.const 1))) hw
  have he : Primrec (fun a => (S a).encode (S a).header) :=
    list_flatMap (g:=fun a => (S a).glyph) hh
      (glyphs (S:=fun p : α × Bool => S p.1) (ht.comp .fst) (hd.comp .fst) .snd).to₂
  have hp (i : ℕ) : Primrec (fun a => ((S a).top i,(S a).bot i)) := by
    apply Primrec.pair (rotated_prim.comp (glyphs ht hd (.const (bit i))))
    unfold Sheet.bot;split
    · exact list_cons.comp (.const true) (raw_prim.comp he)
    · exact .const _
  exact list_cons.comp (hp 0) (list_cons.comp (hp 1) (list_cons.comp (hp 2) (.const [])))
end PR

def buffer (L : Loom) := (Finset.range L.p).sup (fun i =>
  22 + (L.table i).length*(4102*(qSize*L.p)))

def capacity (L : Loom) (w : List ℕ) :=
  (1000000000 + buffer L + w.length*(4102*(qSize*L.p))) * (qSize*L.p)

theorem capacity_bound (L : Loom) (w : List ℕ) :
    1000000000 + buffer L + w.length*(4102*(qSize*L.p)) ≤ capacity L w :=
  Nat.le_mul_of_pos_right _ (Nat.mul_pos (by unfold qSize;decide) L.pos)

def design (L : Loom) (w : List ℕ) : Design where
  L := L
  seed := w
  R := capacity L w
  big := by have := capacity_bound L w;omega
  div := dvd_mul_left _ _
  first := by have := capacity_bound L w;omega
  room := by
    intro i hi
    have h : 22 + (L.table i).length*(4102*(qSize*L.p)) ≤ buffer L :=
      Finset.le_sup (f:=fun j => 22 + (L.table j).length*(4102*(qSize*L.p))) (Finset.mem_range.mpr hi)
    have := capacity_bound L w;omega

theorem build (L : Loom) : Primrec (fun w => (design L w).board.sheet.tiles) := by
  have hr : Primrec (capacity L) :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp
      Primrec.list_length (.const _))) (.const _)
  have ht : Primrec (fun w => (design L w).board.sheet.t) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 256) hr) (.const 1)
  exact PR.tiles ht (Primrec.nat_mul.comp (.const (qSize*L.p)) ht)
    (PR.designs (G:=design L) (L:=L) (fun _ => rfl) hr .id)

theorem undecidable : ¬ ComputablePred solves := by
  apply from_loom
  intro L _ _
  exact ⟨_,(build L).to_comp,fun w h => (design L w).correct h⟩

end ThreePCP
