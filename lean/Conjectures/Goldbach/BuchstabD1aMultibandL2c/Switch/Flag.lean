import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Board
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Tally
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Start

section
/- SPDX-License-Identifier: Apache-2.0
The cone over an opposite face already covers the cones over its
subfaces. In the frequent one-face case a single bitset equality suffices.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones

variable {P : Board} {n I c : ℕ} {A : Finset ℕ} {x : Fin n → ℝ}

def Board.pick (P : Board) (I c r : ℕ) : Bool :=
  decide (r < P.m) && !((P.inc r).testBit c) && decide ((I &&& P.inc r) ≠ 0)

def Board.allCovered (P : Board) (I c : ℕ) (js : List ℕ) : Bool :=
  (List.range P.m).all fun r =>
    (P.inc r).testBit c || decide ((I &&& P.inc r) = 0) ||
      js.any fun s => decide (((I &&& P.inc r) &&& P.inc s) = (I &&& P.inc r))

def Board.fast (P : Board) (I c : ℕ) : List ℕ → Bool
  | [r] => decide (((I &&& P.inc r) ||| 2^c) = I)
  | _ => false

def Board.choice (P : Board) (I c : ℕ) (js : List ℕ) : Bool :=
  I.testBit c && decide (js ≠ []) && js.all (P.pick I c) &&
    (P.fast I c js || P.allCovered I c js)

variable {js : List ℕ}

theorem Board.chosen (h : P.choice I c js = true) :
    I.testBit c = true ∧ js ≠ [] ∧
      ∀ r ∈ js, r ∈ P.ids ∧ (P.inc r).testBit c ≠ true ∧ (I &&& P.inc r) ≠ 0 := by
  simp only [choice,pick,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at h
  exact ⟨h.1.1.1,h.1.1.2,fun r hr =>
    ⟨mem_range.mpr (h.1.2 r hr).1.1,by rw [(h.1.2 r hr).1.2];decide,(h.1.2 r hr).2⟩⟩

theorem Board.dominant (h : P.choice I c js = true) {r : ℕ} (hr : r ∈ P.ids)
    (hc : (P.inc r).testBit c ≠ true) (hne : (I &&& P.inc r) ≠ 0) :
    ∃ s ∈ js, ∀ i, (I &&& P.inc r).testBit i = true → (P.inc s).testBit i = true := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with hh|hh
  · cases js with
    | nil => simp [fast] at hh
    | cons s t =>
      cases t with
      | cons => simp [fast] at hh
      | nil =>
        simp only [fast,decide_eq_true_eq] at hh
        refine ⟨s,by simp,fun i hi => ?_⟩
        rw [Nat.testBit_and,Bool.and_eq_true] at hi
        have he := hi.1
        rw [← hh,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at he
        rcases he with he|he
        · rw [Nat.testBit_and,Bool.and_eq_true] at he
          exact he.2
        · subst i
          exact False.elim (hc hi.2)
  · simp only [allCovered,List.all_eq_true,List.mem_range,Bool.or_eq_true,List.any_eq_true,
      decide_eq_true_eq] at hh
    rcases hh r (mem_range.mp hr) with (h'|h')|⟨s,hs,he⟩
    · exact False.elim (hc h')
    · exact False.elim (hne h')
    exact ⟨s,hs,fun i hi => sub_bits he hi⟩

theorem bit_nonzero {a : ℕ} (h : a ≠ 0) : ∃ i, a.testBit i = true := by
  by_contra! h'
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simpa using h' i

theorem zero_not_bit {a i : ℕ} (h : a.testBit i = true) : a ≠ 0 := by
  intro he
  simp [he] at h

theorem Board.Valid.face_of_index (h : P.Valid n) (hA : A ⊆ P.ids)
    (hI : P.Support A I) (hc : I.testBit c = true) :
    Face P.ids A P.val (P.vertex n c) := by
  obtain ⟨hi,hc⟩ := (hI c).mp hc
  refine ⟨?_,fun r hr => (h.hit c hi r (hA hr)).mp (hc r hr)⟩
  intro r hr
  by_cases hm : (P.inc r).testBit c = true
  · exact ((h.hit c hi r hr).mp hm).ge
  exact (h.above hi hr hm).le

theorem Board.Valid.singleton (h : P.Valid n) (hA : A ⊆ P.ids) (hI : P.Support A I)
    (hc : I = 2^c) (hx : Face P.ids A P.val x) : x = P.vertex n c := by
  have he (i : ℕ) : I.testBit i = true ↔ i = c := by
    rw [hc,Nat.testBit_two_pow,decide_eq_true_eq]
    exact eq_comm
  have hc' := (he c).mpr rfl
  by_contra hne
  obtain ⟨r,hr,hpos,z,hz,_⟩ := Board.exit h.bounded hx (h.face_of_index hA hI hc').2 hne
  obtain ⟨i,hi⟩ := (hI.ins r).some h.located (insert_subset hr hA) hz
  rw [Nat.testBit_and,Bool.and_eq_true,he] at hi
  obtain ⟨rfl,hi⟩ := hi
  exact hpos.ne' ((h.hit _ ((hI _).mp hc').1 r hr).mp hi)

theorem Board.Valid.exit_to (h : P.Valid n) (hA : A ⊆ P.ids) (hI : P.Support A I)
    (hc : P.choice I c js = true) (hx : Face P.ids A P.val x) :
    ∃ s ∈ js, ∃ z, Face P.ids (insert s A) P.val z ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = blend (P.vertex n c) z t := by
  obtain ⟨hidx,hne,hrem⟩ := Board.chosen hc
  by_cases he : x = P.vertex n c
  · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil js hne
    obtain ⟨i,hi⟩ := bit_nonzero (hrem s hs).2.2
    refine ⟨s,hs,_,h.face_of_index (insert_subset (hrem s hs).1 hA) (hI.ins s) hi,
      0,le_rfl,zero_le_one,?_⟩
    funext j
    simp [he,blend]
  obtain ⟨r,hr,hpos,z,hz,t,ht,ht',he'⟩ :=
    Board.exit h.bounded hx (h.face_of_index hA hI hidx).2 he
  have hnot : (P.inc r).testBit c ≠ true :=
    fun hm => hpos.ne' ((h.hit c ((hI c).mp hidx).1 r hr).mp hm)
  obtain ⟨i,hi⟩ := (hI.ins r).some h.located (insert_subset hr hA) hz
  obtain ⟨s,hs,hsub⟩ := Board.dominant hc hr hnot (zero_not_bit hi)
  have he : P.val s z = 0 := Board.zero_of_all h.located h.hit h.bounded
    (insert_subset hr hA) hz (hrem s hs).1
    (fun j hj h' => hsub _ ((hI.ins r j).mpr ⟨hj,h'⟩))
  exact ⟨s,hs,z,⟨hz.1,fun j hj => (mem_insert.mp hj).elim
    (fun he' => he' ▸ he) (fun hh => hz.2 j (mem_insert_of_mem hh))⟩,t,ht,ht',he'⟩

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
An oriented simplex is specified by its vertex indices and the intervening
opposite facets. The executable computation visits vertices in this order,
accumulating the volume numerator and the two fee numerators.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones

structure Trail (k : ℕ) where
  v : Fin (k+1) → ℕ
  a : Fin k → ℕ

namespace Trail
variable {n k c r I : ℕ} {P : Board}

def only (c : ℕ) : Trail 0 := ⟨fun _ => c,Fin.elim0⟩

def add (c r : ℕ) (t : Trail k) : Trail (k+1) :=
  ⟨Fin.cons c t.v,Fin.cons r t.a⟩

structure Correct (P : Board) (I : ℕ) (t : Trail k) : Prop where
  member : ∀ j, I.testBit (t.v j) = true
  facet : ∀ i, t.a i ∈ P.ids
  apex : ∀ i, (P.inc (t.a i)).testBit (t.v i.castSucc) ≠ true
  later : ∀ i j, i.castSucc < j → (P.inc (t.a i)).testBit (t.v j) = true

theorem correct_only (P : Board) (hc : I = 2^c) : Correct P I (only c) := by
  refine ⟨?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  intro j
  rw [hc,Nat.testBit_two_pow,decide_eq_true_eq]
  rfl

theorem Correct.add {t : Trail k} (h : Correct P (I &&& P.inc r) t)
    (hc : I.testBit c = true) (hr : r ∈ P.ids) (hpos : (P.inc r).testBit c ≠ true) :
    Correct P I (Trail.add c r t) := by
  have hv (j : Fin (k+1)) :
      I.testBit (t.v j) = true ∧ (P.inc r).testBit (t.v j) = true := by
    rw [← Bool.and_eq_true,← Nat.testBit_and]
    exact h.member j
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact hc
    | succ j => simpa only [Trail.add,Fin.cons_succ] using (hv j).1
  · intro i
    cases i using Fin.cases with
    | zero => exact hr
    | succ i => simpa only [Trail.add,Fin.cons_succ] using h.facet i
  · intro i
    cases i using Fin.cases with
    | zero => exact hpos
    | succ i => exact h.apex i
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hij)
      | succ j => exact (hv j).2
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hij)
      | succ j => exact h.later i j (Fin.succ_lt_succ_iff.mp hij)

def coords (P : Board) (n : ℕ) (t : Trail k) : Fin (k+1) → Fin n → ℝ :=
  fun j => P.vertex n (t.v j)

def height (P : Board) (n c r : ℕ) : ℕ := slack n (P.p c) (P.row r)

def weight (P : Board) (n : ℕ) (t : Trail k) : ℕ :=
  ∏ i : Fin k, height P n (t.v i.castSucc) (t.a i)

def roundDet (P : Board) (n z c : ℕ) : ℕ :=
  (z * denom n (P.p c) + P.index c - 1) / P.index c

def charge (P : Board) (n : ℕ) (s : Tally) (z : ℕ) (t : Trail k) : ℕ :=
  (s.consume n (fun j => P.p (t.v j)) (fun j => P.root (t.v j))).charge n
    (roundDet P n (z * weight P n t) (t.v (Fin.last k)))

theorem charge_only (P : Board) (n c : ℕ) (s : Tally) (z : ℕ) :
    charge P n s z (only c) =
      (s.push n (P.p c) (P.root c)).charge n (roundDet P n z c) := by
  rw [charge,Tally.consume_step,Tally.consume_zero]
  simp [weight,only]

theorem charge_add (P : Board) (n c r : ℕ) (s : Tally) (z : ℕ) (t : Trail k) :
    charge P n s z (add c r t) =
      charge P n (s.push n (P.p c) (P.root c)) (z * height P n c r) t := by
  have he : weight P n (add c r t) = height P n c r * weight P n t := by
    rw [weight,Fin.prod_univ_succ]
    rfl
  rw [charge,Tally.consume_step,he,← mul_assoc,charge]
  rfl

def piece (P : Board) (t : Trail n) : Piece n :=
  ⟨fun j => P.p (t.v j),fun j => P.root (t.v j),
    roundDet P n (weight P n t) (t.v (Fin.last n))⟩

theorem roundDet_bound (P : Board) (n z c : ℕ) (hp : 0 < P.index c) :
    z * denom n (P.p c) ≤ roundDet P n z c * P.index c := by
  let a := z * denom n (P.p c) + P.index c - 1
  have he := Nat.mod_add_div a (P.index c)
  have hl := Nat.mod_lt a hp
  rw [Nat.mul_comm (P.index c)] at he
  change z * denom n (P.p c) ≤ a / P.index c * P.index c
  omega

theorem valid_piece {t : Trail n} (h : P.Valid n)
    (hc : Correct P (2^P.v-1) t) : (piece P t).Valid := by
  have hm (j : Fin (n+1)) : t.v j < P.v :=
    ((P.support_all _).mp (hc.member j)).1
  refine ⟨fun j => h.point _ (hm j),fun j => h.data _ (hm j),?_⟩
  have he (i : Fin n) : (P.inc (t.a i)).testBit (t.v (Fin.last n)) = true :=
    hc.later i _ (Fin.castSucc_lt_last i)
  refine flag_bound (a:=fun i => P.row (t.a i)) (L:=P.index (t.v (Fin.last n)))
    (fun i => h.row _ (hc.facet i)) (fun j => h.point _ (hm j))
    (fun i => h.above (hm _) (hc.facet i) (hc.apex i)) ?_
    (h.index_bound (hm _) t.a hc.facet he) (h.pos (hm _))
    (roundDet_bound _ _ _ _ (h.pos (hm _)))
  exact fun i j hij => (h.hit _ (hm j) _ (hc.facet i)).mp (hc.later i j hij)

theorem cost_piece {t : Trail n} (h : (piece P t).Valid) :
    (piece P t).cost = charge P n Tally.start 1 t := by
  rw [charge,one_mul]
  exact (Tally.consume_charge _ (piece P t).det _ _ h.1 h.2.1).symm

end Trail
end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
An indexed program records a cone decomposition. Its nodes may be shared.
Every descent decreases dimension, even for an arbitrary input program.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones

structure Program where
  widths : ℕ
  nodes : ℕ
  arcs : ℕ

def Program.top (p : Program) := p.widths >>> 24

def chunk (k i x : ℕ) := (x >>> (k*i)) % (2^k)

def Program.node (p : Program) (i : ℕ) : ℕ × List (ℕ × ℕ) :=
  let a := chunk 6 0 p.widths
  let b := chunk 6 1 p.widths
  let c := chunk 6 2 p.widths
  let d := chunk 6 3 p.widths
  let v := chunk (a+b+c) i p.nodes
  let first := v >>> (a+b)
  let size := (v >>> a) % (2^b)
  (v % (2^a), (List.range size).map fun j =>
    let e := chunk (b+d) (first+j) p.arcs
    (e % (2^b), e >>> b))

def collect {α : Type} (f : α → Option ℕ) : List α → Option ℕ
  | [] => some 0
  | e::es => match f e with
    | none => none
    | some m => (collect f es).map (m + ·)

theorem collect_sound {α β γ : Type} {f : α → Option ℕ} {es : List α} {w : ℕ}
    {Q : β → Prop} {g : β → ℕ} {U : α → γ → Prop} {H : β → γ → Prop}
    (h : collect f es = some w)
    (he : ∀ e ∈ es, ∀ b, f e = some b →
      ∃ L : List β, (∀ t ∈ L, Q t) ∧ (L.map g).sum ≤ b ∧
        ∀ x, U e x → ∃ t ∈ L, H t x) :
    ∃ L : List β, (∀ t ∈ L, Q t) ∧ (L.map g).sum ≤ w ∧
      ∀ e ∈ es, ∀ x, U e x → ∃ t ∈ L, H t x := by
  induction es generalizing w with
  | nil => exact ⟨[],by simp⟩
  | cons e es ih =>
    rw [collect] at h
    cases hf : f e with
    | none => simp [hf] at h
    | some b =>
      cases ht : collect f es with
      | none => simp [hf,ht] at h
      | some z =>
        simp only [hf,ht,Option.map_some,Option.some.injEq] at h
        obtain ⟨L,hL,hb,hl⟩ := he e (by simp) b hf
        obtain ⟨R,hR,hz,hr⟩ := ih ht (fun e' he' => he e' (List.mem_cons_of_mem _ he'))
        refine ⟨L++R,fun t h' => (List.mem_append.mp h').elim (hL t) (hR t),?_,?_⟩
        · rw [List.map_append,List.sum_append,← h]
          exact Nat.add_le_add hb hz
        intro e' he' x hx
        rcases List.mem_cons.mp he' with h'|h'
        · subst e'
          obtain ⟨t,ht,hh⟩ := hl x hx
          exact ⟨t,List.mem_append.mpr (.inl ht),hh⟩
        obtain ⟨t,ht,hh⟩ := hr e' h' x hx
        exact ⟨t,List.mem_append.mpr (.inr ht),hh⟩

def execute (P : Board) (p : Program) (n : ℕ) :
    ℕ → ℕ → ℕ → Tally → ℕ → Option ℕ
  | 0,I,_,s,z =>
    let c := I.log2
    if I = 2^c then
      some ((s.push n (P.p c) (P.root c)).charge n (Trail.roundDet P n z c))
    else none
  | k+1,I,j,s,z =>
    let h := p.node j
    let c := h.1
    if P.choice I c (h.2.map Prod.fst) then
      let a := s.push n (P.p c) (P.root c)
      collect (fun e => execute P p n k (I &&& P.inc e.1) e.2 a
        (z * Trail.height P n c e.1)) h.2
    else none

variable {n k I j z w : ℕ} {P : Board} {p : Program} {s : Tally} {A : Finset ℕ}

def InChild (P : Board) (A : Finset ℕ) (n c : ℕ) (e : ℕ × ℕ)
    (x : Fin n → ℝ) : Prop :=
  ∃ y, Face P.ids (insert e.1 A) P.val y ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = blend (P.vertex n c) y t

theorem execute_sound (hP : P.Valid n) (hA : A ⊆ P.ids) (hI : P.Support A I)
    (h : execute P p n k I j s z = some w) :
    ∃ L : List (Trail k), (∀ t ∈ L, Trail.Correct P I t) ∧
      (L.map (Trail.charge P n s z)).sum ≤ w ∧
      ∀ x : Fin n → ℝ, Face P.ids A P.val x → ∃ t ∈ L, Hull (Trail.coords P n t) x := by
  induction k generalizing A I j s z w with
  | zero =>
    let c := I.log2
    simp only [execute] at h
    split at h
    · rename_i he
      refine ⟨[Trail.only c],?_,?_,?_⟩
      · intro t ht
        rw [List.mem_singleton.mp ht]
        exact Trail.correct_only P he
      · simp only [List.map_singleton,List.sum_singleton,Trail.charge_only]
        exact (Option.some.inj h).le
      · intro x hx
        refine ⟨_,List.mem_singleton_self _,?_⟩
        rw [hP.singleton hA hI he hx]
        have hf : Trail.coords P n (Trail.only c) =
            Fin.cons (P.vertex n c) (fun _ : Fin 0 => P.vertex n c) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
        rw [hf]
        exact head_mem _
    · contradiction
  | succ k ih =>
    let c := (p.node j).1
    let es := (p.node j).2
    let a := s.push n (P.p c) (P.root c)
    let f := fun e : ℕ × ℕ => execute P p n k (I &&& P.inc e.1) e.2 a
      (z * Trail.height P n c e.1)
    have hh : P.choice I c (es.map Prod.fst) = true ∧ collect f es = some w := by
      simp only [execute] at h
      split at h
      · exact ⟨by assumption,h⟩
      contradiction
    obtain ⟨hidx,_,hrem⟩ := Board.chosen hh.1
    have child (e : ℕ × ℕ) (he : e ∈ es) (b : ℕ) (hb : f e = some b) :
        ∃ L : List (Trail (k+1)), (∀ t ∈ L, Trail.Correct P I t) ∧
          (L.map (Trail.charge P n s z)).sum ≤ b ∧
          ∀ x, InChild P A n c e x → ∃ t ∈ L, Hull (Trail.coords P n t) x := by
      obtain ⟨hr,hpos,_⟩ := hrem _ (List.mem_map_of_mem (f:=Prod.fst) he)
      obtain ⟨L,hL,hb',hl⟩ := ih (insert_subset hr hA) (hI.ins e.1) hb
      refine ⟨L.map (Trail.add c e.1),?_,?_,?_⟩
      · intro t ht
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        exact (hL u hu).add hidx hr hpos
      · rw [List.map_map]
        simpa only [Function.comp_def,Trail.charge_add] using hb'
      · rintro x ⟨y,hy,t,ht,ht',rfl⟩
        obtain ⟨u,hu,hu'⟩ := hl y hy
        refine ⟨_,List.mem_map_of_mem (f:=Trail.add c e.1) hu,?_⟩
        have hv : Trail.coords P n (Trail.add c e.1 u) =
            Fin.cons (P.vertex n c) (Trail.coords P n u) := by
          funext i
          cases i using Fin.cases <;> rfl
        rw [hv]
        exact Hull.cone hu' ht ht'
    obtain ⟨L,hL,hb,hl⟩ := collect_sound hh.2 child
    refine ⟨L,hL,hb,fun x hx => ?_⟩
    obtain ⟨r,hr,hx'⟩ := hP.exit_to hA hI hh.1 hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact hl e he x hx'

def amount (P : Board) (p : Program) (n : ℕ) :=
  execute P p n n (2^P.v-1) p.top Tally.start 1

theorem amount_sound (hP : P.Valid n) (h : amount P p n = some w) :
    ∃ L : List (Piece n), (∀ t ∈ L, t.Valid) ∧ (L.map Piece.cost).sum ≤ w ∧
      ∀ x : Fin n → ℝ, (∀ i ∈ P.ids, 0 ≤ P.val i x) →
        ∃ t ∈ L, Hull (fun i => point n (t.ps i)) x := by
  obtain ⟨L,hL,hb,hl⟩ := execute_sound hP (empty_subset _) P.support_all h
  have hv (t) (ht : t ∈ L) := Trail.valid_piece hP (hL t ht)
  refine ⟨L.map (Trail.piece P),?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hv u hu
  · have he : L.map (Piece.cost ∘ Trail.piece P) =
        L.map (Trail.charge P n Tally.start 1) :=
      List.map_congr_left fun t ht => Trail.cost_piece (hv t ht)
    rwa [List.map_map,he]
  · intro x hx
    obtain ⟨u,hu,hm⟩ := hl x ⟨hx,by simp⟩
    exact ⟨_,List.mem_map_of_mem (f:=Trail.piece P) hu,hm⟩

end EXBrick.SW613.Cones
end
end
