import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Transmission

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.PR
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {n m t R : α → ℕ} {x : α → Word}

theorem tab {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => tabulate (n a) (f a)) := list_map (list_range.comp hn) hf

theorem choose {f : ℕ → α → β} (hf : ∀ i, Primrec (f i)) (hn : Primrec n)
    (N : ℕ) (hb : ∀ a, n a < N) : Primrec (fun a => f (n a) a) := by
  have aux (k : ℕ) : Primrec (fun a => if n a < k then f (n a) a else f 0 a) := by
    induction k with
    | zero => simpa using hf 0
    | succ k ih =>
      refine (Primrec.ite (Primrec.eq.comp hn (.const k)) (hf k) ih).of_eq ?_
      intro a
      by_cases h : n a = k
      · simp [h]
      · simp [h,show n a < k+1 ↔ n a < k by omega]
  exact (aux N).of_eq (fun a => ite_eq_left (hb a))

theorem whites (hn : Primrec n) : Primrec (fun a => white (n a)) :=
  replicate_prim.comp hn (.const true)
theorem blacks (hn : Primrec n) : Primrec (fun a => black (n a)) :=
  replicate_prim.comp hn (.const false)

theorem meshes (ht : Primrec t) : Primrec (fun a => mesh (t a)) := by
  apply tab (nat_add.comp ht (.const 1))
  have hp : PrimrecPred (fun p : α × ℕ => Pin (t p.1) p.2) :=
    (Primrec.eq.comp .snd (.const 0)).or
      ((Primrec.eq.comp .snd (nat_sub.comp (ht.comp .fst) (.const 2))).or
      (Primrec.eq.comp .snd (nat_sub.comp (ht.comp .fst) (.const 1))))
  exact hp.not.decide.to₂

theorem tally : Primrec (fun w : Word => w.count true) := by
  have hf : Primrec (fun w : Word => w.map (fun b => if b then 1 else (0 : ℕ))) :=
    list_map .id (Primrec.ite (Primrec.eq.comp .snd (.const true)) (.const 1) (.const 0)).to₂
  refine (list_sum hf).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih,Nat.add_comm]

theorem cells (D k : ℕ) : Primrec (cell D k) := by
  have hw : Primrec (waitFor D k) :=
    nat_add.comp (.const _) (nat_mod.comp (nat_mul.comp (.const qSize) .id) (.const D))
  exact list_append.comp (list_append.comp (blacks hw) (.const pulse))
    (blacks (nat_sub.comp (.const _) (nat_add.comp hw (.const packSize))))

theorem pages (D k : ℕ) (pre : Word) {l : α → List ℕ}
    (hm : Primrec m) (hn : Primrec n) (hl : Primrec l) :
    Primrec (fun a => page D k (m a) (n a) pre (l a)) := by
  let b := fun a => pre ++ payload D (k+pre.length) (l a)
  have hb : Primrec b := list_append.comp (.const pre)
    (list_flatMap (g:=fun _ => cell D (k+pre.length)) hl ((cells _ _).comp .snd).to₂)
  have he : Primrec (fun a => extras (k+(b a).length) (n a-(b a).count true)) :=
    list_append.comp (blacks (nat_sub.comp (.const 35)
      (nat_mod.comp (nat_add.comp (.const k) (list_length.comp hb)) (.const 32))))
      (copies_prim.comp (nat_sub.comp hn (tally.comp hb)) (.const group32))
  have h := list_append.comp hb he
  exact list_append.comp h (blacks (nat_sub.comp hm (list_length.comp h)))

theorem sketches (ht : Primrec t) (hx : Primrec x) :
    Primrec (fun a => sketch (t a) (x a)) :=
  list_flatMap (g:=fun a => block (t a)) hx
    (Primrec.ite (Primrec.eq.comp .snd (.const true)) (whites (ht.comp .fst))
      (list_append.comp (blacks (ht.comp .fst)) (.const [true]))).to₂

theorem paintings (mode : ℕ) (ht : Primrec t) (hx : Primrec x) :
    Primrec (fun a => paint (t a) mode 0 (x a)) := by
  unfold paint
  by_cases e : mode = 2
  · simp only [e,ite_true];exact whites (list_length.comp hx)
  simp only [e,ite_false]
  by_cases h : mode=1
  · simp only [h,ite_true,Nat.zero_add]
    apply tab (list_length.comp hx)
    exact (Primrec.ite (Primrec.eq.comp
      (nat_mod.comp .snd (nat_add.comp (ht.comp .fst) (.const 1))) (.const 0))
      (.const true) ((list_getD false).comp (hx.comp .fst) .snd)).to₂
  simp only [h,ite_false];exact hx

theorem totals (c l : ℕ) (hR : Primrec R) : Primrec (fun a => total (R a) c l) := by
  unfold total;split_ifs
  · exact .const _
  · exact nat_mul.comp (.const _) hR
  · exact nat_mul.comp (.const _) (nat_add.comp (nat_mul.comp (.const 256) hR) (.const 2))

theorem lanes (c l : ℕ) (hR : Primrec R) : Primrec (fun a => lane (R a) c l) :=
  nat_sub.comp (totals c l hR)
    (nat_mul.comp (.const _) (nat_add.comp (nat_mul.comp (.const 256) hR) (.const 2)))

theorem draws (D c l k mode : ℕ) (pre : Word) {u : α → List ℕ}
    (ht : Primrec t) (hR : Primrec R) (hu : Primrec u) :
    Primrec (fun a => draw D (t a) (R a) c l k mode pre (u a)) := by
  have hs : Primrec (fun a => slots (t a) c l) :=
    nat_add.comp (nat_sub.comp ht (.const 2)) (.const _)
  have hp := pages D k pre hs (nat_sub.comp (totals c (l+1) hR) (totals c l hR)) hu
  exact list_drop.comp (lanes c l hR) (paintings mode ht
    (list_append.comp (sketches ht hp) (blacks (lanes c (l+1) hR))))

end ThreePCP.PR
