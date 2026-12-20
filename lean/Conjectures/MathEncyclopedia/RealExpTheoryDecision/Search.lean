import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Trace

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Search.lean
section
namespace OMA.TarskiH3
open FirstOrder FirstOrder.Language Encodable

section PrimrecHelpers

lemma primrec_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a = true then f a else g a :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases h : c a <;> simp

lemma primrec_bool_not : Primrec Bool.not := Primrec.dom_bool Bool.not
lemma primrec_bool_and : Primrec₂ Bool.and := Primrec.dom_bool₂ Bool.and
lemma primrec_bool_or : Primrec₂ Bool.or := Primrec.dom_bool₂ Bool.or

lemma primrec_beq_nat : Primrec₂ (fun a b : ℕ => a == b) := Primrec.beq

lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have hstep : Primrec₂ fun a (x : Bool × β) => x.1 || p a x.2 := by
    refine (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const true)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).of_eq ?_
    rintro ⟨a, ⟨b1, b2⟩⟩; cases b1 <;> rfl
  refine (Primrec.list_foldl hf (Primrec.const false) hstep).of_eq fun a => ?_
  have key : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc || p a b) init = (init || l.any (p a)) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons b t ih => intro init; simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa using key (f a) false

lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have hstep : Primrec₂ fun a (x : Bool × β) => x.1 && p a x.2 := by
    refine (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const false)).of_eq ?_
    rintro ⟨a, ⟨b1, b2⟩⟩; cases b1 <;> rfl
  refine (Primrec.list_foldl hf (Primrec.const true) hstep).of_eq fun a => ?_
  have key : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc && p a b) init = (init && l.all (p a)) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons b t ih => intro init; simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simpa using key (f a) true

lemma primrec_listContains {α β : Type*} [Primcodable α] [Primcodable β] [BEq β] [LawfulBEq β]
    {f : α → List β} {x : α → β} (hf : Primrec f) (hx : Primrec x) :
    Primrec fun a => listContains (f a) (x a) := by
  let : DecidableEq β := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq
  refine (primrec_list_any hf
    ((@Primrec.beq β _ this).comp Primrec.snd (hx.comp Primrec.fst)).to₂).of_eq fun a => ?_
  unfold listContains
  congr 1

lemma primrec_iterate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} {f : α → β → β}
    (hn : Primrec n) (hx : Primrec x) (hf : Primrec₂ f) :
    Primrec fun a => (f a)^[n a] (x a) := by
  have h1 : Primrec fun a => (n a).rec (motive := fun _ => β) (x a) (fun _ ih => f a ih) :=
    Primrec.nat_rec' hn hx (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine h1.of_eq fun a => ?_
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ← ih]

lemma primrec_strong_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α → ℕ → σ) (g : α → List σ → ℕ → σ)
    (hg : Primrec fun p : (α × List σ) × ℕ => g p.1.1 p.1.2 p.2)
    (H : ∀ a n, g a ((List.range n).map (f a)) n = f a n) :
    Primrec₂ f := by
  refine Primrec.nat_strong_rec f (g := fun a l => some (g a l l.length)) ?_ ?_
  · exact (Primrec.option_some.comp (hg.comp (Primrec.id.pair (Primrec.list_length.comp Primrec.snd)))).to₂
  · intro a n
    simp [H a n]

lemma primrec_strong_rec₁ {σ : Type*} [Primcodable σ]
    (f : ℕ → σ) (g : List σ → ℕ → σ)
    (hg : Primrec₂ g)
    (H : ∀ n, g ((List.range n).map f) n = f n) :
    Primrec f := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => f n) :=
    primrec_strong_rec (fun _ n => f n) (fun _ l n => g l n)
      (hg.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (fun _ n => H n)
  exact h2.comp (Primrec.const ()) Primrec.id

lemma primrec_unpair_fst : Primrec (fun n : ℕ => n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

lemma primrec_unpair_snd : Primrec (fun n : ℕ => n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

lemma primrec_sub1 : Primrec (fun n : ℕ => n - 1) :=
  Primrec.nat_sub.comp Primrec.id (Primrec.const 1)

lemma primrec_pair_succ : Primrec₂ (fun a b : ℕ => Nat.pair a b + 1) :=
  (Primrec.succ.comp Primrec₂.natPair).to₂

lemma primrec_nat_cases9 {α β : Type*} [Primcodable α] [Primcodable β]
    {tag : α → ℕ} {f0 f1 f2 f3 f4 f5 f6 f7 fd : α → β}
    (ht : Primrec tag) (h0 : Primrec f0) (h1 : Primrec f1) (h2 : Primrec f2)
    (h3 : Primrec f3) (h4 : Primrec f4) (h5 : Primrec f5) (h6 : Primrec f6)
    (h7 : Primrec f7) (hd : Primrec fd) :
    Primrec fun a =>
      match tag a with
      | 0 => f0 a | 1 => f1 a | 2 => f2 a | 3 => f3 a
      | 4 => f4 a | 5 => f5 a | 6 => f6 a | 7 => f7 a | _ => fd a := by
  have h :=
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 0)) h0 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 1)) h1 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 2)) h2 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 3)) h3 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 4)) h4 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 5)) h5 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 6)) h6 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 7)) h7 hd
  refine h.of_eq fun a => ?_
  rcases tag a with _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

lemma primrec_nat_cases6 {α β : Type*} [Primcodable α] [Primcodable β]
    {tag : α → ℕ} {f0 f1 f2 f3 f4 fd : α → β}
    (ht : Primrec tag) (h0 : Primrec f0) (h1 : Primrec f1) (h2 : Primrec f2)
    (h3 : Primrec f3) (h4 : Primrec f4) (hd : Primrec fd) :
    Primrec fun a =>
      match tag a with
      | 0 => f0 a | 1 => f1 a | 2 => f2 a | 3 => f3 a
      | 4 => f4 a | _ => fd a := by
  have h :=
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 0)) h0 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 1)) h1 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 2)) h2 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 3)) h3 <|
    primrec_ite_bool (Primrec.beq.comp ht (Primrec.const 4)) h4 hd
  refine h.of_eq fun a => ?_
  rcases tag a with _ | _ | _ | _ | _ | k <;> rfl

lemma primrec_isValidTCode : Primrec isValidTCode := by
  refine primrec_strong_rec₁ isValidTCode isValidTStep ?_ isValidTCode_rec
  have hn : Primrec fun p : List Bool × ℕ => p.2 := Primrec.snd
  have hl : Primrec fun p : List Bool × ℕ => p.1 := Primrec.fst
  have hp1 : Primrec fun p : List Bool × ℕ => (p.2 - 1).unpair.1 :=
    primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 : Primrec fun p : List Bool × ℕ => (p.2 - 1).unpair.2 :=
    primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha : Primrec fun p : List Bool × ℕ => (p.2 - 1).unpair.2.unpair.1 :=
    primrec_unpair_fst.comp hp2
  have hb : Primrec fun p : List Bool × ℕ => (p.2 - 1).unpair.2.unpair.2 :=
    primrec_unpair_snd.comp hp2
  have hget2 := (Primrec.list_getD false).comp hl hp2
  have hgeta := (Primrec.list_getD false).comp hl ha
  have hgetb := (Primrec.list_getD false).comp hl hb
  have hpair := primrec_bool_and.comp hgeta hgetb
  exact (primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const false)
    (primrec_nat_cases9 hp1 (Primrec.const true) (Primrec.const true)
      (Primrec.beq.comp hp2 (Primrec.const 0)) (Primrec.beq.comp hp2 (Primrec.const 0))
      hget2 hget2 hpair hpair (Primrec.const false))).to₂

lemma primrec_noBVarTCode : Primrec noBVarTCode := by
  refine primrec_strong_rec₁ noBVarTCode noBVarTStep ?_ noBVarTCode_rec
  have hn : Primrec fun p : List Bool × ℕ => p.2 := Primrec.snd
  have hl : Primrec fun p : List Bool × ℕ => p.1 := Primrec.fst
  have hp1 : Primrec fun p : List Bool × ℕ => (p.2 - 1).unpair.1 :=
    primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 : Primrec fun p : List Bool × ℕ => (p.2 - 1).unpair.2 :=
    primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hget2 := (Primrec.list_getD false).comp hl hp2
  have hpair := primrec_bool_and.comp ((Primrec.list_getD false).comp hl ha)
    ((Primrec.list_getD false).comp hl hb)
  exact (primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const false)
    (primrec_nat_cases9 hp1 (Primrec.const true) (Primrec.const false)
      (Primrec.beq.comp hp2 (Primrec.const 0)) (Primrec.beq.comp hp2 (Primrec.const 0))
      hget2 hget2 hpair hpair (Primrec.const false))).to₂

lemma primrec_isBoundedTCode : Primrec₂ isBoundedTCode := by
  refine primrec_strong_rec isBoundedTCode isBoundedTStep ?_ isBoundedTCode_rec
  have hk : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : (ℕ × List Bool) × ℕ => p.2 := Primrec.snd
  have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hget2 := (Primrec.list_getD false).comp hl hp2
  have hpair := primrec_bool_and.comp ((Primrec.list_getD false).comp hl ha)
    ((Primrec.list_getD false).comp hl hb)
  have hlt : Primrec fun p : (ℕ × List Bool) × ℕ => decide ((p.2 - 1).unpair.2 < p.1.1) :=
    (PrimrecRel.decide Primrec.nat_lt).comp hp2 hk
  exact primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const false)
    (primrec_nat_cases9 hp1 (Primrec.const false) hlt
      (Primrec.beq.comp hp2 (Primrec.const 0)) (Primrec.beq.comp hp2 (Primrec.const 0))
      hget2 hget2 hpair hpair (Primrec.const false))

lemma primrec_hasFVarTCode : Primrec₂ hasFVarTCode := by
  refine primrec_strong_rec hasFVarTCode hasFVarTStep ?_ hasFVarTCode_rec
  have hv : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : (ℕ × List Bool) × ℕ => p.2 := Primrec.snd
  have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hget2 := (Primrec.list_getD false).comp hl hp2
  have hpair := primrec_ite_bool
    (primrec_bool_and.comp (primrec_isValidTCode.comp ha) (primrec_isValidTCode.comp hb))
    (primrec_bool_or.comp ((Primrec.list_getD false).comp hl ha)
      ((Primrec.list_getD false).comp hl hb))
    (Primrec.const false)
  exact primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const false)
    (primrec_nat_cases9 hp1 (Primrec.beq.comp hp2 hv) (Primrec.const false)
      (Primrec.const false) (Primrec.const false)
      hget2 hget2 hpair hpair (Primrec.const false))

lemma primrec_substBTCode' : Primrec₂ substBTCode' := by
  have hinner : Primrec₂ fun (ku : ℕ × ℕ) (n : ℕ) =>
      if isValidTCode ku.2 then substBTCode ku n else 0 := by
    let g (ku : ℕ × ℕ) (l : List ℕ) (n : ℕ) : ℕ :=
      if isValidTCode ku.2 then substBTStep ku l n else 0
    refine primrec_strong_rec (fun ku n => if isValidTCode ku.2 then substBTCode ku n else 0) g ?_ ?_
    · have hku : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
      have hk := Primrec.fst.comp hku
      have hu := Primrec.snd.comp hku
      have hl : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
      have hn : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.2 := Primrec.snd
      have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
      have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
      have ha := primrec_unpair_fst.comp hp2
      have hb := primrec_unpair_snd.comp hp2
      have hga := (Primrec.list_getD 0).comp hl ha
      have hgb := (Primrec.list_getD 0).comp hl hb
      have hg2 := (Primrec.list_getD 0).comp hl hp2
      have hstep : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => substBTStep p.1.1 p.1.2 p.2 :=
        primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const 0)
          (primrec_nat_cases9 hp1 hn
            (primrec_ite_bool (Primrec.beq.comp hp2 hk) hu hn)
            (primrec_ite_bool (Primrec.beq.comp hp2 (Primrec.const 0)) hn (Primrec.const 0))
            (primrec_ite_bool (Primrec.beq.comp hp2 (Primrec.const 0)) hn (Primrec.const 0))
            (primrec_ite_bool (Primrec.beq.comp hg2 (Primrec.const 0)) (Primrec.const 0)
              (primrec_pair_succ.comp (Primrec.const 4) hg2))
            (primrec_ite_bool (Primrec.beq.comp hg2 (Primrec.const 0)) (Primrec.const 0)
              (primrec_pair_succ.comp (Primrec.const 5) hg2))
            (primrec_ite_bool
              (primrec_bool_or.comp (Primrec.beq.comp hga (Primrec.const 0))
                (Primrec.beq.comp hgb (Primrec.const 0)))
              (Primrec.const 0)
              (primrec_pair_succ.comp (Primrec.const 6) (Primrec₂.natPair.comp hga hgb)))
            (primrec_ite_bool
              (primrec_bool_or.comp (Primrec.beq.comp hga (Primrec.const 0))
                (Primrec.beq.comp hgb (Primrec.const 0)))
              (Primrec.const 0)
              (primrec_pair_succ.comp (Primrec.const 7) (Primrec₂.natPair.comp hga hgb)))
            (Primrec.const 0))
      exact primrec_ite_bool (primrec_isValidTCode.comp hu) hstep (Primrec.const 0)
    · intro ku n
      dsimp only [g]
      by_cases hku : isValidTCode ku.2 = true
      · simp only [hku, ↓reduceIte]
        exact substBTCode_rec ku hku n
      · simp [hku]
  exact hinner

lemma primrec_tListEncCode : Primrec tListEncCode := by
  refine primrec_strong_rec₁ tListEncCode tListEncStep ?_ tListEncCode_rec
  have hl : Primrec fun p : List (List ℕ) × ℕ => p.1 := Primrec.fst
  have hn : Primrec fun p : List (List ℕ) × ℕ => p.2 := Primrec.snd
  have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hg2 := (Primrec.list_getD ([] : List ℕ)).comp hl hp2
  have hga := (Primrec.list_getD ([] : List ℕ)).comp hl ha
  have hgb := (Primrec.list_getD ([] : List ℕ)).comp hl hb
  have happ := Primrec.list_append.comp hga hgb
  have hbvar : Primrec fun p : List (List ℕ) × ℕ => [2 * (2 * (p.2 - 1).unpair.2 + 1)] :=
    Primrec.list_cons.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hp2)))
      (Primrec.const [])
  exact (primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const [])
    (primrec_nat_cases9 hp1 (Primrec.const []) hbvar
      (primrec_ite_bool (Primrec.beq.comp hp2 (Primrec.const 0)) (Primrec.const [13]) (Primrec.const []))
      (primrec_ite_bool (Primrec.beq.comp hp2 (Primrec.const 0)) (Primrec.const [17]) (Primrec.const []))
      (primrec_ite_bool (primrec_isValidTCode.comp hp2) (Primrec.list_cons.comp (Primrec.const 9) hg2) (Primrec.const []))
      (primrec_ite_bool (primrec_isValidTCode.comp hp2) (Primrec.list_cons.comp (Primrec.const 3) hg2) (Primrec.const []))
      (primrec_ite_bool (primrec_bool_and.comp (primrec_isValidTCode.comp ha) (primrec_isValidTCode.comp hb))
        (Primrec.list_cons.comp (Primrec.const 1) happ) (Primrec.const []))
      (primrec_ite_bool (primrec_bool_and.comp (primrec_isValidTCode.comp ha) (primrec_isValidTCode.comp hb))
        (Primrec.list_cons.comp (Primrec.const 5) happ) (Primrec.const []))
      (Primrec.const []))).to₂

lemma primrec_isValidFCode : Primrec isValidFCode := by
  refine primrec_strong_rec₁ isValidFCode isValidFStep ?_ isValidFCode_rec
  have hl : Primrec fun p : List Bool × ℕ => p.1 := Primrec.fst
  have hn : Primrec fun p : List Bool × ℕ => p.2 := Primrec.snd
  have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hvt := primrec_bool_and.comp (primrec_isValidTCode.comp ha) (primrec_isValidTCode.comp hb)
  have hvf := primrec_bool_and.comp ((Primrec.list_getD false).comp hl ha)
    ((Primrec.list_getD false).comp hl hb)
  have hvb := (Primrec.list_getD false).comp hl hb
  exact (primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const false)
    (primrec_nat_cases6 hp1 (Primrec.beq.comp hp2 (Primrec.const 0)) hvt hvt hvf hvb
      (Primrec.const false))).to₂

lemma primrec_hasFVarFCode : Primrec₂ hasFVarFCode := by
  refine primrec_strong_rec hasFVarFCode hasFVarFStep ?_ hasFVarFCode_rec
  have hv : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : (ℕ × List Bool) × ℕ => p.2 := Primrec.snd
  have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hft := primrec_ite_bool
    (primrec_bool_and.comp (primrec_isValidTCode.comp ha) (primrec_isValidTCode.comp hb))
    (primrec_bool_or.comp (primrec_hasFVarTCode.comp hv ha)
      (primrec_hasFVarTCode.comp hv hb))
    (Primrec.const false)
  have hff := primrec_ite_bool
    (primrec_bool_and.comp (primrec_isValidFCode.comp ha) (primrec_isValidFCode.comp hb))
    (primrec_bool_or.comp ((Primrec.list_getD false).comp hl ha)
      ((Primrec.list_getD false).comp hl hb))
    (Primrec.const false)
  have hfb := (Primrec.list_getD false).comp hl hb
  exact primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const false)
    (primrec_nat_cases6 hp1 (Primrec.const false) hft hft hff hfb (Primrec.const false))

lemma primrec_substBFCode : Primrec₂ substBFCode := by
  refine primrec_strong_rec substBFCode substBFStep ?_ substBFCode_rec
  have hku : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hk := Primrec.fst.comp hku
  have hu := Primrec.snd.comp hku
  have hl : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.2 := Primrec.snd
  have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hn)
  have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hn)
  have ha := primrec_unpair_fst.comp hp2
  have hb := primrec_unpair_snd.comp hp2
  have hta := primrec_substBTCode'.comp hku ha
  have htb := primrec_substBTCode'.comp hku hb
  have hga := (Primrec.list_getD 0).comp hl ha
  have hgb := (Primrec.list_getD 0).comp hl hb
  have h0 := primrec_ite_bool
    (primrec_bool_and.comp (Primrec.beq.comp hp2 (Primrec.const 0)) (primrec_isValidTCode.comp hu))
    hn (Primrec.const 0)
  have h1 := primrec_ite_bool
    (primrec_bool_or.comp (Primrec.beq.comp hta (Primrec.const 0)) (Primrec.beq.comp htb (Primrec.const 0)))
    (Primrec.const 0) (primrec_pair_succ.comp (Primrec.const 1) (Primrec₂.natPair.comp hta htb))
  have h2 := primrec_ite_bool
    (primrec_bool_or.comp (Primrec.beq.comp hta (Primrec.const 0)) (Primrec.beq.comp htb (Primrec.const 0)))
    (Primrec.const 0) (primrec_pair_succ.comp (Primrec.const 2) (Primrec₂.natPair.comp hta htb))
  have h3 := primrec_ite_bool
    (primrec_bool_or.comp (Primrec.beq.comp hga (Primrec.const 0)) (Primrec.beq.comp hgb (Primrec.const 0)))
    (Primrec.const 0) (primrec_pair_succ.comp (Primrec.const 3) (Primrec₂.natPair.comp hga hgb))
  have h4 := primrec_ite_bool (Primrec.beq.comp ha hk)
    (primrec_ite_bool
      (primrec_bool_and.comp (primrec_isValidFCode.comp hb) (primrec_isValidTCode.comp hu))
      hn (Primrec.const 0))
    (primrec_ite_bool (Primrec.beq.comp hgb (Primrec.const 0)) (Primrec.const 0)
      (primrec_pair_succ.comp (Primrec.const 4) (Primrec₂.natPair.comp ha hgb)))
  exact primrec_ite_bool (Primrec.beq.comp hn (Primrec.const 0)) (Primrec.const 0)
    (primrec_nat_cases6 hp1 h0 h1 h2 h3 h4 (Primrec.const 0))

lemma primrec_encStep : Primrec encStep := by
  let S := (Bool × List (ℕ × ℕ)) × List ℕ
  have hok : Primrec fun st : S => st.1.1 := Primrec.fst.comp Primrec.fst
  have hstk : Primrec fun st : S => st.1.2 := Primrec.snd.comp Primrec.fst
  have hout : Primrec fun st : S => st.2 := Primrec.snd
  have hcons : Primrec fun p : S × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
      let st := p.1
      let revOut := st.2
      let tag := p.2.1.1
      let val := p.2.1.2
      let rest := p.2.2
      if tag == 0 then ((true, rest), val :: revOut)
      else if tag == 1 then
        let k := val.unpair.1
        let c := val.unpair.2
        if c == 0 then ((false, []), revOut)
        else
          let q := (c - 1).unpair
          match q.1 with
          | 0 =>
            if q.2 == 0 then ((true, (0, 4 * k + 11) :: rest), revOut)
            else ((false, []), revOut)
          | 1 =>
            let a := q.2.unpair.1
            let b := q.2.unpair.2
            if isBoundedTCode k a && isBoundedTCode k b then
              ((true, (0, 2 * Nat.pair k (encode (tListEncCode a))) ::
                      (0, 2 * Nat.pair k (encode (tListEncCode b))) :: rest), revOut)
            else ((false, []), revOut)
          | 2 =>
            let a := q.2.unpair.1
            let b := q.2.unpair.2
            if isBoundedTCode k a && isBoundedTCode k b then
              ((true, (0, 13) :: (0, 4 * k + 3) ::
                      (0, 2 * Nat.pair k (encode (tListEncCode a))) ::
                      (0, 2 * Nat.pair k (encode (tListEncCode b))) :: rest), revOut)
            else ((false, []), revOut)
          | 3 =>
            let a := q.2.unpair.1
            let b := q.2.unpair.2
            ((true, (0, 3) :: (1, Nat.pair k a) :: (1, Nat.pair k b) :: rest), revOut)
          | 4 =>
            let m := q.2.unpair.1
            let body := q.2.unpair.2
            if m == k then ((true, (0, 7) :: (1, Nat.pair (k + 1) body) :: rest), revOut)
            else ((false, []), revOut)
          | _ => ((false, []), revOut)
      else ((false, []), revOut) := by
    let P := S × ((ℕ × ℕ) × List (ℕ × ℕ))
    have hrev : Primrec fun p : P => p.1.2 := Primrec.snd.comp Primrec.fst
    have htag : Primrec fun p : P => p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hval : Primrec fun p : P => p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hrest : Primrec fun p : P => p.2.2 := Primrec.snd.comp Primrec.snd
    have hfail : Primrec fun p : P => ((false, ([] : List (ℕ × ℕ))), p.1.2) :=
      (Primrec.const (false, ([] : List (ℕ × ℕ)))).pair hrev
    have hk := primrec_unpair_fst.comp hval
    have hc := primrec_unpair_snd.comp hval
    have hq1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hq2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have ha := primrec_unpair_fst.comp hq2
    have hb := primrec_unpair_snd.comp hq2
    have htokA : Primrec fun p : P =>
        2 * Nat.pair p.2.1.2.unpair.1 (encode (tListEncCode (p.2.1.2.unpair.2 - 1).unpair.2.unpair.1)) :=
      Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec₂.natPair.comp hk (Primrec.encode.comp (primrec_tListEncCode.comp ha)))
    have htokB : Primrec fun p : P =>
        2 * Nat.pair p.2.1.2.unpair.1 (encode (tListEncCode (p.2.1.2.unpair.2 - 1).unpair.2.unpair.2)) :=
      Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec₂.natPair.comp hk (Primrec.encode.comp (primrec_tListEncCode.comp hb)))
    have hbdAB := primrec_bool_and.comp (primrec_isBoundedTCode.comp hk ha)
      (primrec_isBoundedTCode.comp hk hb)
    have hitem0 : ∀ {f : P → ℕ}, Primrec f → Primrec fun p : P => ((0 : ℕ), f p) :=
      fun hf => (Primrec.const 0).pair hf
    have hitem1 : ∀ {f : P → ℕ}, Primrec f → Primrec fun p : P => ((1 : ℕ), f p) :=
      fun hf => (Primrec.const 1).pair hf
    have hmk : ∀ {f : P → List (ℕ × ℕ)}, Primrec f → Primrec fun p : P => ((true, f p), p.1.2) :=
      fun hf => ((Primrec.const true).pair hf).pair hrev
    have hc0 := primrec_ite_bool (Primrec.beq.comp hq2 (Primrec.const 0))
      (hmk (Primrec.list_cons.comp
        (hitem0 (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hk) (Primrec.const 11)))
        hrest))
      hfail
    have hc1 := primrec_ite_bool hbdAB
      (hmk (Primrec.list_cons.comp (hitem0 htokA) (Primrec.list_cons.comp (hitem0 htokB) hrest)))
      hfail
    have hc2 := primrec_ite_bool hbdAB
      (hmk (Primrec.list_cons.comp (Primrec.const (0, 13))
        (Primrec.list_cons.comp
          (hitem0 (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hk) (Primrec.const 3)))
          (Primrec.list_cons.comp (hitem0 htokA) (Primrec.list_cons.comp (hitem0 htokB) hrest)))))
      hfail
    have hc3 := hmk (Primrec.list_cons.comp (Primrec.const (0, 3))
      (Primrec.list_cons.comp (hitem1 (Primrec₂.natPair.comp hk ha))
        (Primrec.list_cons.comp (hitem1 (Primrec₂.natPair.comp hk hb)) hrest)))
    have hc4 := primrec_ite_bool (Primrec.beq.comp ha hk)
      (hmk (Primrec.list_cons.comp (Primrec.const (0, 7))
        (Primrec.list_cons.comp (hitem1 (Primrec₂.natPair.comp (Primrec.succ.comp hk) hb)) hrest)))
      hfail
    have htag1 := primrec_ite_bool (Primrec.beq.comp hc (Primrec.const 0)) hfail
      (primrec_nat_cases6 hq1 hc0 hc1 hc2 hc3 hc4 hfail)
    exact primrec_ite_bool (Primrec.beq.comp htag (Primrec.const 0))
      (((Primrec.const true).pair hrest).pair (Primrec.list_cons.comp hval hrev))
      (primrec_ite_bool (Primrec.beq.comp htag (Primrec.const 1)) htag1 hfail)
  have hmatch := Primrec.list_casesOn hstk Primrec.id hcons.to₂
  exact (primrec_ite_bool (primrec_bool_not.comp hok) Primrec.id hmatch).of_eq fun st => by
    unfold encStep
    cases st.1.1 <;> cases st.1.2 <;> rfl

lemma primrec_encodeIfBounded : Primrec encodeIfBounded := by
  have hsteps : Primrec fun c : ℕ => 5 * c + 5 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id) (Primrec.const 5)
  have hinit : Primrec fun c : ℕ => ((true, [(1, Nat.pair 0 c)]), ([] : List ℕ)) :=
    ((Primrec.const true).pair
      (Primrec.list_cons.comp ((Primrec.const 1).pair (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
        (Primrec.const []))).pair (Primrec.const [])
  have hres : Primrec fun c : ℕ => encStep^[5 * c + 5] ((true, [(1, Nat.pair 0 c)]), []) :=
    primrec_iterate hsteps hinit (primrec_encStep.comp Primrec.snd).to₂
  have hemp : Primrec fun c : ℕ =>
      (encStep^[5 * c + 5] ((true, [(1, Nat.pair 0 c)]), [])).1.2.isEmpty :=
    (Primrec.beq.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp hres)))
      (Primrec.const 0)).of_eq fun c => by
      cases (encStep^[5 * c + 5] ((true, [(1, Nat.pair 0 c)]), [])).1.2 <;> rfl
  exact primrec_ite_bool
    (primrec_bool_and.comp (Primrec.fst.comp (Primrec.fst.comp hres)) hemp)
    (Primrec.option_some.comp (Primrec.encode.comp (Primrec.list_reverse.comp (Primrec.snd.comp hres))))
    (Primrec.const none)

lemma primrec_mkEqCode : Primrec₂ mkEqCode :=
  (primrec_pair_succ.comp (Primrec.const 1) Primrec₂.natPair).to₂

lemma primrec_mkLeCode : Primrec₂ mkLeCode :=
  (primrec_pair_succ.comp (Primrec.const 2) Primrec₂.natPair).to₂

lemma primrec_mkImpCode : Primrec₂ mkImpCode :=
  (primrec_pair_succ.comp (Primrec.const 3) Primrec₂.natPair).to₂

lemma primrec_mkNegCode : Primrec mkNegCode :=
  primrec_pair_succ.comp (Primrec.const 4) Primrec.id

lemma primrec_mkExpCode : Primrec mkExpCode :=
  primrec_pair_succ.comp (Primrec.const 5) Primrec.id

lemma primrec_mkAddCode : Primrec₂ mkAddCode :=
  (primrec_pair_succ.comp (Primrec.const 6) Primrec₂.natPair).to₂

lemma primrec_mkMulCode : Primrec₂ mkMulCode :=
  (primrec_pair_succ.comp (Primrec.const 7) Primrec₂.natPair).to₂

lemma primrec_validStep : Primrec₂ validStep := by
  let A := List (List ℕ × List ℕ) × ((List ℕ × List ℕ) × ℕ)
  have hprev : Primrec fun a : A => a.1 := Primrec.fst
  have hΓ : Primrec fun a : A => a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hΔ : Primrec fun a : A => a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ht : Primrec fun a : A => a.2.2 := Primrec.snd.comp Primrec.snd
  have hwf : Primrec fun a : A =>
      (a.2.1.1.all isValidFCode) && (a.2.1.2.all isValidFCode) && isValidTCode a.2.2 :=
    primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_list_all hΓ (primrec_isValidFCode.comp Primrec.snd).to₂)
        (primrec_list_all hΔ (primrec_isValidFCode.comp Primrec.snd).to₂))
      (primrec_isValidTCode.comp ht)
  have hr1 : Primrec fun a : A => a.2.1.1.any (fun c => listContains a.2.1.2 c) :=
    primrec_list_any hΓ (primrec_listContains (hΔ.comp Primrec.fst) Primrec.snd).to₂
  have hr2 : Primrec fun a : A => listContains a.2.1.1 mkBotCode :=
    primrec_listContains hΓ (Primrec.const mkBotCode)
  have hr3 : Primrec fun a : A =>
      a.2.1.1.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 3) &&
        listContains a.1 (a.2.1.1, p.2.unpair.1 :: a.2.1.2) &&
        listContains a.1 (p.2.unpair.2 :: a.2.1.1, a.2.1.2)) := by
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have ha := primrec_unpair_fst.comp hp2
    have hb := primrec_unpair_snd.comp hp2
    exact primrec_list_any hΓ
      (primrec_bool_and.comp
        (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 3))
          (primrec_listContains (hprev.comp Primrec.fst)
            ((hΓ.comp Primrec.fst).pair (Primrec.list_cons.comp ha (hΔ.comp Primrec.fst)))))
        (primrec_listContains (hprev.comp Primrec.fst)
          ((Primrec.list_cons.comp hb (hΓ.comp Primrec.fst)).pair (hΔ.comp Primrec.fst)))).to₂
  have hr4 : Primrec fun a : A =>
      a.2.1.2.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 3) &&
        listContains a.1 (p.2.unpair.1 :: a.2.1.1, p.2.unpair.2 :: a.2.1.2)) := by
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have ha := primrec_unpair_fst.comp hp2
    have hb := primrec_unpair_snd.comp hp2
    exact primrec_list_any hΔ
      (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 3))
        (primrec_listContains (hprev.comp Primrec.fst)
          ((Primrec.list_cons.comp ha (hΓ.comp Primrec.fst)).pair
            (Primrec.list_cons.comp hb (hΔ.comp Primrec.fst))))).to₂
  have hr5 : Primrec fun a : A =>
      noBVarTCode a.2.2 &&
      a.2.1.1.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 4) &&
        listContains a.1 (substBFCode (p.2.unpair.1, a.2.2) p.2.unpair.2 :: a.2.1.1, a.2.1.2)) := by
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have hk := primrec_unpair_fst.comp hp2
    have hbody := primrec_unpair_snd.comp hp2
    have hsub := primrec_substBFCode.comp (hk.pair (ht.comp Primrec.fst)) hbody
    exact primrec_bool_and.comp (primrec_noBVarTCode.comp ht)
      (primrec_list_any hΓ
        (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 4))
          (primrec_listContains (hprev.comp Primrec.fst)
            ((Primrec.list_cons.comp hsub (hΓ.comp Primrec.fst)).pair (hΔ.comp Primrec.fst)))).to₂)
  have hr6 : Primrec fun a : A =>
      let pt := (a.2.2 - 1).unpair
      (pt.1 == 0) &&
      !(a.2.1.1.any (fun c => hasFVarFCode pt.2 c)) &&
      !(a.2.1.2.any (fun c => hasFVarFCode pt.2 c)) &&
      a.2.1.2.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 4) &&
        listContains a.1 (a.2.1.1, substBFCode (p.2.unpair.1, a.2.2) p.2.unpair.2 :: a.2.1.2)) := by
    have hpt1 := primrec_unpair_fst.comp (primrec_sub1.comp ht)
    have hpt2 := primrec_unpair_snd.comp (primrec_sub1.comp ht)
    have hfvΓ := primrec_bool_not.comp
      (primrec_list_any hΓ (primrec_hasFVarFCode.comp (hpt2.comp Primrec.fst) Primrec.snd).to₂)
    have hfvΔ := primrec_bool_not.comp
      (primrec_list_any hΔ (primrec_hasFVarFCode.comp (hpt2.comp Primrec.fst) Primrec.snd).to₂)
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have hk := primrec_unpair_fst.comp hp2
    have hbody := primrec_unpair_snd.comp hp2
    have hsub := primrec_substBFCode.comp (hk.pair (ht.comp Primrec.fst)) hbody
    have hallΔ := primrec_list_any hΔ
      (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 4))
        (primrec_listContains (hprev.comp Primrec.fst)
          ((hΓ.comp Primrec.fst).pair (Primrec.list_cons.comp hsub (hΔ.comp Primrec.fst))))).to₂
    exact primrec_bool_and.comp
      (primrec_bool_and.comp (primrec_bool_and.comp (Primrec.beq.comp hpt1 (Primrec.const 0)) hfvΓ) hfvΔ)
      hallΔ
  have hr7 : Primrec fun a : A =>
      noBVarTCode a.2.2 && listContains a.1 (mkEqCode a.2.2 a.2.2 :: a.2.1.1, a.2.1.2) :=
    primrec_bool_and.comp (primrec_noBVarTCode.comp ht)
      (primrec_listContains hprev ((Primrec.list_cons.comp (primrec_mkEqCode.comp ht ht) hΓ).pair hΔ))
  have hr8 : Primrec fun a : A =>
      a.2.1.1.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 1) && listContains a.1 (mkEqCode p.2.unpair.2 p.2.unpair.1 :: a.2.1.1, a.2.1.2)) := by
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have ha := primrec_unpair_fst.comp hp2
    have hb := primrec_unpair_snd.comp hp2
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 1))
        (primrec_listContains (hprev.comp Primrec.fst)
          ((Primrec.list_cons.comp (primrec_mkEqCode.comp hb ha) (hΓ.comp Primrec.fst)).pair
            (hΔ.comp Primrec.fst)))).to₂
  have hr9 : Primrec fun a : A =>
      a.2.1.1.any (fun c₁ =>
        let p₁ := (c₁ - 1).unpair
        (p₁.1 == 1) &&
        a.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) && (p₁.2.unpair.2 == p₂.2.unpair.1) &&
          listContains a.1 (mkEqCode p₁.2.unpair.1 p₂.2.unpair.2 :: a.2.1.1, a.2.1.2))) := by
    have hc₁ : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp₁1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₁)
    have hp₁2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₁)
    have hinner : Primrec fun x : A × ℕ =>
        x.1.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) && ((x.2 - 1).unpair.2.unpair.2 == p₂.2.unpair.1) &&
          listContains x.1.1 (mkEqCode (x.2 - 1).unpair.2.unpair.1 p₂.2.unpair.2 :: x.1.2.1.1, x.1.2.1.2)) := by
      have hc₂ : Primrec fun y : (A × ℕ) × ℕ => y.2 := Primrec.snd
      have hp₂1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₂)
      have hp₂2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₂)
      have ha₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.1 :=
        (primrec_unpair_fst.comp hp₁2).comp Primrec.fst
      have hb₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.2 :=
        (primrec_unpair_snd.comp hp₁2).comp Primrec.fst
      have ha₂ := primrec_unpair_fst.comp hp₂2
      have hb₂ := primrec_unpair_snd.comp hp₂2
      have hA : Primrec fun y : (A × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
      exact primrec_list_any (hΓ.comp Primrec.fst)
        (primrec_bool_and.comp
          (primrec_bool_and.comp (Primrec.beq.comp hp₂1 (Primrec.const 1)) (Primrec.beq.comp hb₁ ha₂))
          (primrec_listContains (hprev.comp hA)
            ((Primrec.list_cons.comp (primrec_mkEqCode.comp ha₁ hb₂) (hΓ.comp hA)).pair (hΔ.comp hA)))).to₂
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp₁1 (Primrec.const 1)) hinner).to₂
  have hr10 : Primrec fun a : A =>
      a.2.1.1.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 1) &&
        listContains a.1 (mkEqCode (mkNegCode p.2.unpair.1) (mkNegCode p.2.unpair.2) :: a.2.1.1, a.2.1.2)) := by
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have ha := primrec_mkNegCode.comp (primrec_unpair_fst.comp hp2)
    have hb := primrec_mkNegCode.comp (primrec_unpair_snd.comp hp2)
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 1))
        (primrec_listContains (hprev.comp Primrec.fst)
          ((Primrec.list_cons.comp (primrec_mkEqCode.comp ha hb) (hΓ.comp Primrec.fst)).pair
            (hΔ.comp Primrec.fst)))).to₂
  have hr11 : Primrec fun a : A =>
      a.2.1.1.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 1) &&
        listContains a.1 (mkEqCode (mkExpCode p.2.unpair.1) (mkExpCode p.2.unpair.2) :: a.2.1.1, a.2.1.2)) := by
    have hc : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp1 := primrec_unpair_fst.comp (primrec_sub1.comp hc)
    have hp2 := primrec_unpair_snd.comp (primrec_sub1.comp hc)
    have ha := primrec_mkExpCode.comp (primrec_unpair_fst.comp hp2)
    have hb := primrec_mkExpCode.comp (primrec_unpair_snd.comp hp2)
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp1 (Primrec.const 1))
        (primrec_listContains (hprev.comp Primrec.fst)
          ((Primrec.list_cons.comp (primrec_mkEqCode.comp ha hb) (hΓ.comp Primrec.fst)).pair
            (hΔ.comp Primrec.fst)))).to₂
  have hr12 : Primrec fun a : A =>
      a.2.1.1.any (fun c₁ =>
        let p₁ := (c₁ - 1).unpair
        (p₁.1 == 1) &&
        a.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) &&
          listContains a.1
            (mkEqCode (mkAddCode p₁.2.unpair.1 p₂.2.unpair.1)
                      (mkAddCode p₁.2.unpair.2 p₂.2.unpair.2) :: a.2.1.1, a.2.1.2))) := by
    have hc₁ : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp₁1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₁)
    have hp₁2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₁)
    have hinner : Primrec fun x : A × ℕ =>
        x.1.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) &&
          listContains x.1.1
            (mkEqCode (mkAddCode (x.2 - 1).unpair.2.unpair.1 p₂.2.unpair.1)
                      (mkAddCode (x.2 - 1).unpair.2.unpair.2 p₂.2.unpair.2) :: x.1.2.1.1, x.1.2.1.2)) := by
      have hc₂ : Primrec fun y : (A × ℕ) × ℕ => y.2 := Primrec.snd
      have hp₂1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₂)
      have hp₂2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₂)
      have ha₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.1 :=
        (primrec_unpair_fst.comp hp₁2).comp Primrec.fst
      have hb₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.2 :=
        (primrec_unpair_snd.comp hp₁2).comp Primrec.fst
      have ha₂ := primrec_unpair_fst.comp hp₂2
      have hb₂ := primrec_unpair_snd.comp hp₂2
      have hA : Primrec fun y : (A × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
      exact primrec_list_any (hΓ.comp Primrec.fst)
        (primrec_bool_and.comp (Primrec.beq.comp hp₂1 (Primrec.const 1))
          (primrec_listContains (hprev.comp hA)
            ((Primrec.list_cons.comp
              (primrec_mkEqCode.comp (primrec_mkAddCode.comp ha₁ ha₂) (primrec_mkAddCode.comp hb₁ hb₂))
              (hΓ.comp hA)).pair (hΔ.comp hA)))).to₂
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp₁1 (Primrec.const 1)) hinner).to₂
  have hr13 : Primrec fun a : A =>
      a.2.1.1.any (fun c₁ =>
        let p₁ := (c₁ - 1).unpair
        (p₁.1 == 1) &&
        a.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) &&
          listContains a.1
            (mkEqCode (mkMulCode p₁.2.unpair.1 p₂.2.unpair.1)
                      (mkMulCode p₁.2.unpair.2 p₂.2.unpair.2) :: a.2.1.1, a.2.1.2))) := by
    have hc₁ : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp₁1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₁)
    have hp₁2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₁)
    have hinner : Primrec fun x : A × ℕ =>
        x.1.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) &&
          listContains x.1.1
            (mkEqCode (mkMulCode (x.2 - 1).unpair.2.unpair.1 p₂.2.unpair.1)
                      (mkMulCode (x.2 - 1).unpair.2.unpair.2 p₂.2.unpair.2) :: x.1.2.1.1, x.1.2.1.2)) := by
      have hc₂ : Primrec fun y : (A × ℕ) × ℕ => y.2 := Primrec.snd
      have hp₂1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₂)
      have hp₂2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₂)
      have ha₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.1 :=
        (primrec_unpair_fst.comp hp₁2).comp Primrec.fst
      have hb₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.2 :=
        (primrec_unpair_snd.comp hp₁2).comp Primrec.fst
      have ha₂ := primrec_unpair_fst.comp hp₂2
      have hb₂ := primrec_unpair_snd.comp hp₂2
      have hA : Primrec fun y : (A × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
      exact primrec_list_any (hΓ.comp Primrec.fst)
        (primrec_bool_and.comp (Primrec.beq.comp hp₂1 (Primrec.const 1))
          (primrec_listContains (hprev.comp hA)
            ((Primrec.list_cons.comp
              (primrec_mkEqCode.comp (primrec_mkMulCode.comp ha₁ ha₂) (primrec_mkMulCode.comp hb₁ hb₂))
              (hΓ.comp hA)).pair (hΔ.comp hA)))).to₂
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp₁1 (Primrec.const 1)) hinner).to₂
  have hr14 : Primrec fun a : A =>
      a.2.1.1.any (fun c₁ =>
        let p₁ := (c₁ - 1).unpair
        (p₁.1 == 1) &&
        a.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) &&
          listContains a.2.1.1 (mkLeCode p₁.2.unpair.1 p₂.2.unpair.1) &&
          listContains a.1 (mkLeCode p₁.2.unpair.2 p₂.2.unpair.2 :: a.2.1.1, a.2.1.2))) := by
    have hc₁ : Primrec fun x : A × ℕ => x.2 := Primrec.snd
    have hp₁1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₁)
    have hp₁2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₁)
    have hinner : Primrec fun x : A × ℕ =>
        x.1.2.1.1.any (fun c₂ =>
          let p₂ := (c₂ - 1).unpair
          (p₂.1 == 1) &&
          listContains x.1.2.1.1 (mkLeCode (x.2 - 1).unpair.2.unpair.1 p₂.2.unpair.1) &&
          listContains x.1.1 (mkLeCode (x.2 - 1).unpair.2.unpair.2 p₂.2.unpair.2 :: x.1.2.1.1, x.1.2.1.2)) := by
      have hc₂ : Primrec fun y : (A × ℕ) × ℕ => y.2 := Primrec.snd
      have hp₂1 := primrec_unpair_fst.comp (primrec_sub1.comp hc₂)
      have hp₂2 := primrec_unpair_snd.comp (primrec_sub1.comp hc₂)
      have ha₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.1 :=
        (primrec_unpair_fst.comp hp₁2).comp Primrec.fst
      have hb₁ : Primrec fun y : (A × ℕ) × ℕ => (y.1.2 - 1).unpair.2.unpair.2 :=
        (primrec_unpair_snd.comp hp₁2).comp Primrec.fst
      have ha₂ := primrec_unpair_fst.comp hp₂2
      have hb₂ := primrec_unpair_snd.comp hp₂2
      have hA : Primrec fun y : (A × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
      exact primrec_list_any (hΓ.comp Primrec.fst)
        (primrec_bool_and.comp
          (primrec_bool_and.comp (Primrec.beq.comp hp₂1 (Primrec.const 1))
            (primrec_listContains (hΓ.comp hA) (primrec_mkLeCode.comp ha₁ ha₂)))
          (primrec_listContains (hprev.comp hA)
            ((Primrec.list_cons.comp (primrec_mkLeCode.comp hb₁ hb₂) (hΓ.comp hA)).pair (hΔ.comp hA)))).to₂
    exact primrec_list_any hΓ
      (primrec_bool_and.comp (Primrec.beq.comp hp₁1 (Primrec.const 1)) hinner).to₂
  have hor :=
    primrec_bool_or.comp (primrec_bool_or.comp (primrec_bool_or.comp
    (primrec_bool_or.comp (primrec_bool_or.comp (primrec_bool_or.comp
    (primrec_bool_or.comp (primrec_bool_or.comp (primrec_bool_or.comp
    (primrec_bool_or.comp (primrec_bool_or.comp (primrec_bool_or.comp
    (primrec_bool_or.comp hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14
  exact (primrec_bool_and.comp hwf hor).to₂

lemma primrec_validTrace : Primrec validTrace := by
  let S := Bool × List (List ℕ × List ℕ)
  let stepFn : S → ((List ℕ × List ℕ) × ℕ) → S :=
    fun acc st => (acc.1 && validStep acc.2 st, st.1 :: acc.2)
  have hstep : Primrec₂ stepFn :=
    ((primrec_bool_and.comp (Primrec.fst.comp Primrec.fst)
        (primrec_validStep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).pair
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂
  have hfold : Primrec fun tr : List ((List ℕ × List ℕ) × ℕ) =>
      (tr.foldl stepFn (true, [])).1 :=
    Primrec.fst.comp (Primrec.list_foldl Primrec.id (Primrec.const (true, ([] : List (List ℕ × List ℕ))))
      (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  refine hfold.of_eq fun tr => ?_
  have key : ∀ (l : List ((List ℕ × List ℕ) × ℕ)) (b : Bool) (prev : List (List ℕ × List ℕ)),
      (l.foldl stepFn (b, prev)).1 = (b && validTraceAux prev l) := by
    intro l
    induction l with
    | nil => intro b prev; simp [validTraceAux]
    | cons st rest ih =>
      intro b prev
      simp only [List.foldl_cons, stepFn, ih, validTraceAux, Bool.and_assoc]
  simpa [validTrace] using key tr true []

end PrimrecHelpers

lemma computable_list_all_nat {p : ℕ → Bool} (hp : Computable p) :
    Computable (fun l : List ℕ => l.all p) := by
  let g : List ℕ → ℕ → Bool := fun l i => decide (l.length ≤ i) || !(p (l.getD i 0))
  have hg : Computable₂ g := by
    have hle : Primrec₂ (fun (l : List ℕ) (i : ℕ) => decide (l.length ≤ i)) :=
      ((PrimrecRel.decide Primrec.nat_le).comp
        (Primrec.list_length.comp Primrec.fst) Primrec.snd).to₂
    have hget : Primrec₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) :=
      ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to₂
    exact (primrec_bool_or.to_comp.comp hle.to_comp
      (primrec_bool_not.to_comp.comp (hp.comp hget.to_comp))).to₂
  have hr : Partrec (fun l : List ℕ => Nat.rfind (fun i => Part.some (g l i))) :=
    Partrec.rfind hg.partrec
  have hle_p : Primrec₂ (fun (l : List ℕ) (i : ℕ) => decide (l.length ≤ i)) :=
    ((PrimrecRel.decide Primrec.nat_le).comp
      (Primrec.list_length.comp Primrec.fst) Primrec.snd).to₂
  have hmap : Partrec (fun l : List ℕ =>
      (Nat.rfind (fun i => Part.some (g l i))).bind (fun i => Part.some (decide (l.length ≤ i)))) :=
    Partrec.bind hr hle_p.to_comp.partrec.to₂
  refine hmap.of_eq fun l => ?_
  have hdom : (Nat.rfind (fun i => Part.some (g l i))).Dom := by
    rw [Nat.rfind_dom (p := (fun i => Part.some (g l i) : ℕ →. Bool))]
    refine ⟨l.length, ?_, fun _ => Part.some_dom _⟩
    simp [g]
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
  rw [Part.eq_some_iff.mpr hk, Part.bind_some]
  congr 1
  have hk_spec : g l k = true := by simpa using Nat.rfind_spec hk
  have hk_min : ∀ j < k, g l j = false := fun j hj => by
    have := Nat.rfind_min hk hj
    simpa using this
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro hle x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjk : j < k := lt_of_lt_of_le hj hle
    have hgj := hk_min j hjk
    simp only [g, Bool.or_eq_false_iff, Bool.not_eq_false'] at hgj
    rw [List.getD_eq_getElem _ _ hj] at hgj; exact hgj.2
  · intro hall
    by_contra hlt
    push Not at hlt
    have hgk : g l k = false := by
      simp only [g, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, Bool.not_eq_false']
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact hall _ (List.getElem_mem hlt)
    rw [hgk] at hk_spec
    exact Bool.false_ne_true hk_spec

def checkWitnessStatic (b : Bool) (n m : ℕ) : Bool :=
  let φc := m.unpair.1
  let Γcode := m.unpair.2.unpair.1
  let trCode := m.unpair.2.unpair.2
  let target := if b then φc else mkImpCode φc mkBotCode
  match decode (α := List ℕ) Γcode, decode (α := List ((List ℕ × List ℕ) × ℕ)) trCode with
  | some Γc, some tr =>
    (encodeIfBounded φc == some n) && validTrace tr && listContains (tr.map Prod.fst) (Γc, [target])
  | _, _ => false

def checkWitnessOracle (f : ℕ → Bool) (m : ℕ) : Bool :=
  match decode (α := List ℕ) m.unpair.2.unpair.1 with
  | none => false
  | some Γc => Γc.all (fun c => match encodeIfBounded c with | none => false | some code => f code)

def checkWitness (f : ℕ → Bool) (b : Bool) (n m : ℕ) : Bool :=
  checkWitnessStatic b n m && checkWitnessOracle f m

lemma primrec_encEq : Primrec₂ (fun (n φc : ℕ) => encodeIfBounded φc == some n) := by
  let : DecidableEq (Option ℕ) := inferInstance
  have h : Primrec (fun p : ℕ × ℕ => encodeIfBounded p.2 == some p.1) := by
    refine ((@Primrec.beq (Option ℕ) _ this).comp
      (primrec_encodeIfBounded.comp Primrec.snd) (Primrec.option_some.comp Primrec.fst)).of_eq fun p => ?_
    rw [Bool.eq_iff_iff]
    simp [beq_iff_eq]
  exact h.to₂

lemma primrec_traceMem :
    Primrec (fun p : (List ((List ℕ × List ℕ) × ℕ) × List ℕ) × ℕ =>
      listContains (p.1.1.map Prod.fst) (p.1.2, [p.2])) := by
  have hmap : Primrec fun tr : List ((List ℕ × List ℕ) × ℕ) => tr.map Prod.fst :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  exact primrec_listContains (hmap.comp (Primrec.fst.comp Primrec.fst))
    ((Primrec.snd.comp Primrec.fst).pair (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

lemma primrec_checkWitnessStatic (b : Bool) : Primrec₂ (checkWitnessStatic b) := by
  have hφ : Primrec fun p : ℕ × ℕ => p.2.unpair.1 :=
    primrec_unpair_fst.comp Primrec.snd
  have hΓc : Primrec fun p : ℕ × ℕ => decode (α := List ℕ) p.2.unpair.2.unpair.1 :=
    Primrec.decode.comp (primrec_unpair_fst.comp (primrec_unpair_snd.comp Primrec.snd))
  have htrc : Primrec fun p : ℕ × ℕ => decode (α := List ((List ℕ × List ℕ) × ℕ)) p.2.unpair.2.unpair.2 :=
    Primrec.decode.comp (primrec_unpair_snd.comp (primrec_unpair_snd.comp Primrec.snd))
  have htarg : Primrec fun p : ℕ × ℕ => if b then p.2.unpair.1 else mkImpCode p.2.unpair.1 mkBotCode := by
    cases b
    · simpa using primrec_mkImpCode.comp hφ (Primrec.const mkBotCode)
    · simpa using hφ
  have hinner : Primrec₂ (fun (q : (ℕ × ℕ) × List ℕ) (tr : List ((List ℕ × List ℕ) × ℕ)) =>
      (encodeIfBounded q.1.2.unpair.1 == some q.1.1) &&
      validTrace tr &&
      listContains (tr.map Prod.fst) (q.2, [if b then q.1.2.unpair.1 else mkImpCode q.1.2.unpair.1 mkBotCode])) := by
    have hq1 : Primrec fun x : ((ℕ × ℕ) × List ℕ) × List ((List ℕ × List ℕ) × ℕ) => x.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hΓ : Primrec fun x : ((ℕ × ℕ) × List ℕ) × List ((List ℕ × List ℕ) × ℕ) => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    have htr : Primrec fun x : ((ℕ × ℕ) × List ℕ) × List ((List ℕ × List ℕ) × ℕ) => x.2 :=
      Primrec.snd
    have h1 := primrec_encEq.comp (Primrec.fst.comp hq1) (hφ.comp hq1)
    have h2 := primrec_validTrace.comp htr
    have h3 := primrec_traceMem.comp ((htr.pair hΓ).pair (htarg.comp hq1))
    exact (primrec_bool_and.comp (primrec_bool_and.comp h1 h2) h3).to₂
  have hmid := (Primrec.option_casesOn (htrc.comp Primrec.fst) (Primrec.const false) hinner).to₂
  have hout := Primrec.option_casesOn hΓc (Primrec.const false) hmid
  refine hout.to₂.of_eq fun n m => ?_
  unfold checkWitnessStatic
  dsimp only
  cases decode (α := List ℕ) m.unpair.2.unpair.1 <;>
    cases decode (α := List ((List ℕ × List ℕ) × ℕ)) m.unpair.2.unpair.2 <;> rfl

lemma computable_checkWitnessOracle {f : ℕ → Bool} (hf : Computable f) :
    Computable (checkWitnessOracle f) := by
  have hax : Computable fun c : ℕ =>
      match encodeIfBounded c with
      | none => false
      | some code => f code := by
    have h1 := Computable.option_casesOn (primrec_encodeIfBounded.to_comp)
      (Computable.const false) (hf.comp Computable.snd).to₂
    refine h1.of_eq fun c => ?_
    cases encodeIfBounded c <;> rfl
  have hall : Computable fun l : List ℕ =>
      l.all (fun c => match encodeIfBounded c with | none => false | some code => f code) :=
    computable_list_all_nat hax
  have hdec : Computable fun m : ℕ => decode (α := List ℕ) m.unpair.2.unpair.1 :=
    (Primrec.decode.comp (primrec_unpair_fst.comp (primrec_unpair_snd.comp Primrec.id))).to_comp
  have hcomp := Computable.option_casesOn hdec (Computable.const false) (hall.comp Computable.snd).to₂
  refine hcomp.of_eq fun m => ?_
  unfold checkWitnessOracle
  cases decode (α := List ℕ) m.unpair.2.unpair.1 <;> rfl

lemma computable_checkWitness {f : ℕ → Bool} (hf : Computable f) (b : Bool) :
    Computable₂ (checkWitness f b) :=
  (primrec_bool_and.to_comp.comp
    (primrec_checkWitnessStatic b).to_comp
    ((computable_checkWitnessOracle hf).comp Computable.snd)).to₂

lemma exists_checkWitness_iff {T : L.Theory} {f : ℕ → Bool}
    (hfT : ∀ φ : L.Sentence, f (encode φ) = true ↔ φ ∈ T) (b : Bool) (n : ℕ) :
    (∃ m : ℕ, checkWitness f b n m = true) ↔
      ∃ φ : L.Sentence, encode φ = n ∧ T ⊨ᵇ (if b then φ else φ.not) := by
  constructor
  · rintro ⟨m, hm⟩
    unfold checkWitness checkWitnessStatic checkWitnessOracle at hm
    simp only [Bool.and_eq_true] at hm
    rcases hm with ⟨hstat, hor⟩
    cases hΓd : decode (α := List ℕ) m.unpair.2.unpair.1 with
    | none => rw [hΓd] at hor; simp at hor
    | some Γc =>
      cases htrd : decode (α := List ((List ℕ × List ℕ) × ℕ)) m.unpair.2.unpair.2 with
      | none => rw [hΓd, htrd] at hstat; simp at hstat
      | some tr =>
        rw [hΓd, htrd] at hstat
        rw [hΓd] at hor
        simp only [Bool.and_eq_true, beq_iff_eq, listContains_iff] at hstat
        obtain ⟨⟨hφenc, htr⟩, hmem⟩ := hstat
        set φc := m.unpair.1
        obtain ⟨φo, hφc_eq, hφbd, hφcode⟩ := (encodeIfBounded_eq_some_iff φc n).mp hφenc
        let φ : L.Sentence := toBF φo hφbd
        have hφeq : encode φ = n := (toSent_encode_eq φo hφbd).trans hφcode
        have hΓex : ∃ Γ : List L.Sentence, (∀ ψ ∈ Γ, ψ ∈ T) ∧ Γ.map (fun ψ => encF (fromBF ψ)) = Γc := by
          clear hΓd htrd hmem htr hφenc hφc_eq hφcode hφbd φo φ hφeq φc
          induction Γc with
          | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
          | cons c rest ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hor
            obtain ⟨Γ', hΓ'T, hΓ'eq⟩ := ih hor.2
            cases he : encodeIfBounded c with
            | none => simp [he] at hor
            | some code =>
              simp only [he] at hor
              obtain ⟨ψo, rfl, hψbd, hψcode⟩ := (encodeIfBounded_eq_some_iff c code).mp he
              let ψ : L.Sentence := toBF ψo hψbd
              have hψT : ψ ∈ T := by
                rw [← hfT ψ, toSent_encode_eq ψo hψbd, hψcode]
                exact hor.1
              refine ⟨ψ :: Γ', fun χ hχ => ?_, ?_⟩
              · rcases List.mem_cons.mp hχ with rfl | hχ'
                · exact hψT
                · exact hΓ'T χ hχ'
              · simp [ψ, fromBF_toBF, hΓ'eq]
        obtain ⟨Γ, hΓT, rfl⟩ := hΓex
        refine ⟨φ, hφeq, ?_⟩
        rw [models_iff_exists_seqProv]
        refine ⟨Γ, hΓT, ?_⟩
        have htarget :
            (if b then φc else mkImpCode φc mkBotCode) =
              encF (fromBF (if b then φ else φ.not)) := by
          rw [← hφc_eq]
          cases b
          · simp [φ, Formula.not, BoundedFormula.not, fromBF, fromBF_toBF, mkImpCode, mkBotCode, encF]
          · simp [φ, fromBF_toBF]
        rw [htarget] at hmem
        exact validTrace_sound htr _ hmem (Γ.map fromBF) [fromBF (if b then φ else φ.not)]
          (by simp [List.map_map])
  · rintro ⟨φ, rfl, hmod⟩
    rw [models_iff_exists_seqProv] at hmod
    obtain ⟨Γ, hΓT, hprov⟩ := hmod
    obtain ⟨tr, htr, hmem⟩ := seqProv_to_trace hprov
    let m : ℕ := Nat.pair (encF (fromBF φ)) (Nat.pair (encode ((Γ.map fromBF).map encF)) (encode tr))
    refine ⟨m, ?_⟩
    unfold checkWitness checkWitnessStatic checkWitnessOracle
    simp only [m, Nat.unpair_pair, encodek, Bool.and_eq_true, beq_iff_eq, listContains_iff]
    refine ⟨⟨⟨?_, htr⟩, ?_⟩, ?_⟩
    · rw [encodeIfBounded_encF (fromBF φ) (fromBF_isBounded φ), ← sentence_encode_eq φ]
    · have htarget :
          (if b then encF (fromBF φ) else mkImpCode (encF (fromBF φ)) mkBotCode) =
            encF (fromBF (if b then φ else φ.not)) := by
        cases b
        · simp [Formula.not, BoundedFormula.not, fromBF, mkImpCode, mkBotCode, encF]
        · rfl
      rw [htarget]
      simpa using hmem
    · rw [List.all_eq_true]
      intro c hc
      obtain ⟨ψo, hψo, rfl⟩ := List.mem_map.mp hc
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hψo
      rw [encodeIfBounded_encF (fromBF ψ) (fromBF_isBounded ψ), ← sentence_encode_eq ψ]
      exact (hfT ψ).mpr (hΓT ψ hψ)

end OMA.TarskiH3

open FirstOrder OMA.TarskiH3 in
theorem OMA.solutionSearch :
    OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1.H3 := by
  intro T hT b
  obtain ⟨f, hf, hfT⟩ := hT
  have hcheck : Computable₂ (checkWitness f b) := computable_checkWitness hf b
  have hrfind : Partrec (fun n : ℕ => Nat.rfind (fun m => Part.some (checkWitness f b n m))) :=
    Partrec.rfind hcheck.partrec
  refine hrfind.dom_re.of_eq fun n => ?_
  rw [Nat.rfind_dom (p := (fun m => Part.some (checkWitness f b n m) : ℕ →. Bool))]
  simp only [Part.some_dom, Part.mem_some_iff]
  refine (Iff.intro ?_ ?_).trans (exists_checkWitness_iff hfT b n)
  · rintro ⟨m, hm, -⟩; exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, hm.symm, fun _ => trivial⟩
end
