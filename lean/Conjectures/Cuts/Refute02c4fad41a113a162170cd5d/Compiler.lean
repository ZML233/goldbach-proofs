import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Primitive

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.PR
open Primrec
variable {α : Type} [Primcodable α] {t R : α → ℕ} {w : α → List ℕ}

theorem interiors (D i target : ℕ) (table : ℕ → List ℕ)
    (ht : Primrec t) (hR : Primrec R) (hw : Primrec w) :
    Primrec (fun a => interior D (t a) (R a) i (w a) target table) := by
  unfold interior
  split_ifs
  · exact draws _ _ _ _ _ _ ht hR hw
  · exact copies_prim.comp (nat_sub.comp ht (.const 2)) (meshes ht)
  · exact draws _ _ _ _ _ _ ht hR (.const _)
  · exact whites (nat_mul.comp (nat_sub.comp ht (.const 2)) (nat_add.comp ht (.const 1)))
  · exact draws _ _ _ _ _ _ ht hR (.const _)

theorem arrangements (D i : ℕ) {f : α → ℕ → Word} (hf : Primrec (fun a => f a i))
    {j : α → ℕ} (ht : Primrec t) (hj : Primrec j) :
    Primrec (fun a => arrange D (t a) (f a) i (j a)) := by
  have h := nat_add.comp ht (.const 1)
  unfold arrange
  apply Primrec.ite (Primrec.eq.comp hj (nat_sub.comp ht (.const 1)))
  · split
    · exact whites h
    · exact meshes ht
  apply Primrec.ite (Primrec.eq.comp hj (nat_sub.comp ht (.const 2))) (whites h)
  split
  · exact whites h
  split
  · apply tab h
    exact ((list_getD false).comp (hf.comp .fst)
      (nat_add.comp ((nat_mul.comp hj h).comp .fst) .snd)).to₂
  · exact blacks h

theorem inks {B : α → Board} {D : ℕ} (hd : ∀ a, (B a).D = D)
    (ht : Primrec (fun a => (B a).t))
    (hc : ∀ i, ∀ j : α → ℕ, Primrec j → Primrec (fun a => (B a).col i (j a)))
    {y : α → ℕ} (hy : Primrec y) :
    Primrec (fun a => (B a).ink (y a)) := by
  have hd' : Primrec (fun a => (B a).D) := (Primrec.const D).of_eq (fun a => (hd a).symm)
  have hd0 : Primrec (fun a => (B a).d) := nat_mul.comp hd' ht
  let m := fun a => (y a+(B a).t-2) % (B a).d
  have hm : Primrec m := nat_mod.comp (nat_sub.comp (nat_add.comp hy ht) (.const 2)) hd0
  have hbound (a : α) : m a / (B a).t < D := by
    rw [← hd a,Nat.div_lt_iff_lt_mul (B a).tpos]
    exact Nat.mod_lt _ (show 0 < (B a).d from lt_of_lt_of_le (by decide) (B a).dlarge)
  have hcol := choose (f:=fun i a => (B a).col i (m a % (B a).t))
    (fun i => hc i _ (nat_mod.comp hm ht)) (nat_div.comp hm ht) D hbound
  exact (list_getD false).comp hcol (nat_div.comp (nat_add.comp hy ht) hd0)

theorem designs {G : α → Design} {L : Loom} (hl : ∀ a, (G a).L = L)
    (hr : Primrec (fun a => (G a).R)) (hw : Primrec (fun a => (G a).seed)) :
    Primrec (fun a => (G a).board.sheet.W) := by
  have ht : Primrec (fun a => (G a).board.t) :=
    nat_add.comp (nat_mul.comp (.const 256) hr) (.const 1)
  have hd (a : α) : (G a).board.D = qSize*L.p := by change qSize*(G a).L.p = _;rw [hl]
  have he : Primrec (fun a => (G a).board.D) :=
    (Primrec.const _).of_eq (fun a => (hd a).symm)
  have h := nat_add.comp ht (.const 1)
  apply tab (nat_sub.comp (nat_mul.comp h (nat_mul.comp he ht)) h)
  change Primrec (fun a : α × ℕ => (G a.1).board.ink a.2)
  refine inks (B:=fun a : α × ℕ => (G a.1).board) (fun a => hd a.1) (ht.comp .fst) ?_ .snd
  intro i j hj
  have hf : Primrec (fun a : α × ℕ => (G a.1).free i) := by
    refine (interiors (qSize*L.p) i L.target L.table (ht.comp .fst) (hr.comp .fst) (hw.comp .fst)).of_eq ?_
    intro a
    unfold Design.free Design.D
    rw [hl]
    rfl
  exact arrangements (qSize*L.p) i (f:=fun a => (G a.1).free) hf (ht.comp .fst) hj |>.of_eq
    (fun a => by change _ = arrange (G a.1).board.D _ _ _ _;rw [hd];rfl)

end ThreePCP.PR
