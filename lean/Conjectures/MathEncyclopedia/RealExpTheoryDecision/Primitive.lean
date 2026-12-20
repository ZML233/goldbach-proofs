import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Compiler

/- SPDX-License-Identifier: Apache-2.0
Both passes are primitive recursive on the encodings of lists and products.
-/

namespace RealExpDecision

open Primrec

private theorem head_prim {α : Type} [Primcodable α] (d : α) :
    Primrec (fun l : List α => l.headD d) :=
  (option_getD.comp list_head? (Primrec.const d)).of_eq
    (fun _ => List.headD_eq_head?_getD.symm)

private theorem fold_prim {α β : Type} [Primcodable α] [Primcodable β]
    {step : α → β → α} (hs : Primrec₂ step) (init : α) :
    Primrec (fun l : List β => l.foldl step init) :=
  list_foldl (h := fun _ q => step q.1 q.2) Primrec.id (Primrec.const init)
    (Primrec₂.mk (hs.comp (fst.comp snd) (snd.comp snd)))

private theorem one_prim {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → β} (h : Primrec f) : Primrec fun x => [f x] :=
  list_cons.comp h (Primrec.const [])

private theorem imply_prim {α : Type} [Primcodable α]
    {f g : α → Script} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => imply (f x) (g x) :=
  list_cons.comp (Primrec.const ((1, []) : Token)) (list_append.comp hf hg)

private theorem negate_prim {α : Type} [Primcodable α]
    {f : α → Script} (hf : Primrec f) : Primrec fun x => negate (f x) :=
  imply_prim hf (Primrec.const falsity)

set_option maxHeartbeats 800000 in
theorem front_prim : Primrec₂ front := by
  apply Primrec₂.mk
  have ht : Primrec fun s : Stacks × ℕ => s.1.1 := fst.comp fst
  have hf : Primrec fun s : Stacks × ℕ => s.1.2 := snd.comp fst
  have hj : Primrec fun s : Stacks × ℕ => s.2 := snd
  have ha := (head_prim zWord).comp ht
  have hb := (head_prim zWord).comp (list_tail.comp ht)
  have hp := (head_prim falsity).comp hf
  have hq := (head_prim falsity).comp (list_tail.comp hf)
  have hbin (i : ℕ) := list_cons.comp (Primrec.const (lit i)) (list_append.comp ha hb)
  have huni (i : ℕ) := list_cons.comp (Primrec.const (lit i)) ha
  have hd := list_drop.comp (Primrec.const 2) ht
  have hle := list_cons.comp (Primrec.const ((2, []) : Token))
    (list_cons.comp ((Primrec.const 3).pair ha) (one_prim ((Primrec.const 3).pair hb)))
  have hand := negate_prim (imply_prim hp (negate_prim hq))
  have hk := nat_sub.comp hj (Primrec.const 9)
  have hi := nat_div.comp hk (Primrec.const 2)
  have hv := one_prim ((Primrec.const true).pair hi)
  have hall := list_cons.comp ((nat_add.comp (Primrec.const 5) hi).pair
    (Primrec.const ([] : Word))) (list_append.comp hp (Primrec.const [(4, [])]))
  have heq (i : ℕ) := Primrec.eq.comp hj (Primrec.const i)
  exact Primrec.ite (heq 0) ((list_cons.comp (Primrec.const zWord) ht).pair hf) <|
    Primrec.ite (heq 1) ((list_cons.comp (Primrec.const oWord) ht).pair hf) <|
    Primrec.ite (heq 2) ((list_cons.comp (hbin 1) hd).pair hf) <|
    Primrec.ite (heq 3) ((list_cons.comp (hbin 5) hd).pair hf) <|
    Primrec.ite (heq 4) ((list_cons.comp (huni 9) (list_tail.comp ht)).pair hf) <|
    Primrec.ite (heq 5) ((list_cons.comp (huni 3) (list_tail.comp ht)).pair hf) <|
    Primrec.ite (heq 6) (hd.pair (list_cons.comp hle hf)) <|
    Primrec.ite (heq 7) (ht.pair (list_cons.comp (negate_prim hp) (list_tail.comp hf))) <|
    Primrec.ite (heq 8) (ht.pair (list_cons.comp hand (list_drop.comp (Primrec.const 2) hf))) <|
    Primrec.ite (Primrec.eq.comp (nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0))
      ((list_cons.comp hv ht).pair hf) (ht.pair (list_cons.comp hall (list_tail.comp hf)))

theorem pass_prim : Primrec pass :=
  (head_prim falsity).comp (snd.comp (fold_prim front_prim ([], [])))

theorem resolve_prim : Primrec₂ resolve := by
  apply Primrec₂.mk
  have he : Primrec fun s : List ℕ × Atom => s.1 := fst
  have hx : Primrec fun s : List ℕ × Atom => s.2.2 := snd.comp snd
  have hj := list_idxOf.comp hx he
  have hn := list_length.comp he
  have hl := nat_sub.comp hn (nat_add.comp hj (Primrec.const 1))
  exact Primrec.cond (fst.comp snd)
    (Primrec.ite (nat_lt.comp hj hn) (nat_mul.comp (Primrec.const 2)
      (nat_add.comp (nat_mul.comp (Primrec.const 2) hl) (Primrec.const 1)))
      (Primrec.const 13)) hx

theorem resolveTerm_prim : Primrec₂ resolveTerm := by
  apply Primrec₂.mk
  exact list_map (g := fun p : List ℕ × Word => resolve p.1) snd
    (Primrec₂.mk (resolve_prim.comp (fst.comp fst) snd))

set_option maxHeartbeats 600000 in
theorem emit_prim : Primrec₂ emit := by
  apply Primrec₂.mk
  have he : Primrec fun s : Tape × Token => s.1.1 := fst.comp fst
  have ho : Primrec fun s : Tape × Token => s.1.2 := snd.comp fst
  have hj : Primrec fun s : Tape × Token => s.2.1 := fst.comp snd
  have hw : Primrec fun s : Tape × Token => s.2.2 := snd.comp snd
  have hk := list_length.comp he
  have hfour := nat_mul.comp (Primrec.const 4) hk
  have hbot := one_prim (nat_add.comp hfour (Primrec.const 11))
  have hle := list_cons.comp (Primrec.const 13) (one_prim (nat_add.comp hfour (Primrec.const 3)))
  have hcode := Primrec.encode.comp (resolveTerm_prim.comp he hw)
  have hterm := one_prim (nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp hk hcode))
  have heq (i : ℕ) := Primrec.eq.comp hj (Primrec.const i)
  exact Primrec.ite (heq 0) (he.pair (list_append.comp ho hbot)) <|
    Primrec.ite (heq 1) (he.pair (list_append.comp ho (Primrec.const [3]))) <|
    Primrec.ite (heq 2) (he.pair (list_append.comp ho hle)) <|
    Primrec.ite (heq 3) (he.pair (list_append.comp ho hterm)) <|
    Primrec.ite (heq 4) ((list_tail.comp he).pair ho)
      ((list_cons.comp (nat_sub.comp hj (Primrec.const 5)) he).pair
        (list_append.comp ho (Primrec.const [7])))

theorem compile_prim : Primrec compileCode :=
  Primrec.encode.comp (snd.comp ((fold_prim emit_prim ([], [])).comp pass_prim))

end RealExpDecision
