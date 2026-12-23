import Conjectures.TriangleLogSaving.Jr15.Base

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (mask mark fits)

def world : ℕ := 2^2958 - 1

lemma world_ok {z : ℕ} (hz : z ∈ D) : world.testBit z = true := by
  have := mem_range.mp hz
  unfold world
  rw [Nat.testBit_two_pow_sub_one]
  simp [this]

def cut (a b : ℕ) : ℕ :=
  bif Nat.beq (a &&& b) 0 then a ||| b else
  bif Nat.beq (a &&& b) a then a ||| (world ^^^ b) else world

lemma cut_ok {z i j : ℕ} (hz : z ∈ D) (h : fits z (R i) (R j)) :
    (cut (rb i) (rb j)).testBit z = true := by
  have hw := world_ok hz
  unfold cut
  cases h1 : Nat.beq (rb i &&& rb j) 0
  · cases h2 : Nat.beq (rb i &&& rb j) (rb i)
    · exact hw
    · have he := Nat.eq_of_beq_eq_true h2
      have hs : R i ⊆ R j := by
        intro x hx
        have hx' : (rb i &&& rb j).testBit x = true := by rw [he,bit i]; exact hx
        rw [Nat.testBit_and,Bool.and_eq_true,bit i,bit j] at hx'
        exact hx'.2
      change (rb i ||| (world ^^^ rb j)).testBit z = true
      rcases h.2 hs with h'|h'
      · have hf := Bool.eq_false_iff.mpr (mt (bit j z).mp h')
        simp [Nat.testBit_or,Nat.testBit_xor,hw,hf]
      · simp [Nat.testBit_or,(bit i z).mpr h']
  · have he := Nat.eq_of_beq_eq_true h1
    have hd : Disjoint (R i) (R j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and,Bool.and_eq_true,bit i,bit j]; exact ⟨hx,hy⟩
      simp [he] at e
    change (rb i ||| rb j).testBit z = true
    rw [Nat.testBit_or,Bool.or_eq_true,bit i,bit j]
    exact mem_union.mp (h.1 hd)

def meet (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => world
  | i :: V => f i &&& meet f V

lemma meet_ok {z : ℕ} (hz : z ∈ D) {f : ℕ → ℕ} : ∀ {V : List ℕ},
    (∀ i ∈ V, (f i).testBit z = true) → (meet f V).testBit z = true
  | [], _ => world_ok hz
  | i :: V, h => by
    rw [meet,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h _ List.mem_cons_self,meet_ok hz fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

def box (V : List ℕ) : ℕ := meet (fun i => meet (fun j => cut (rb i) (rb j)) V) V

def witnessPair (V : List ℕ) : Bool :=
  V.any fun i => Nat.ble 5 i && V.any fun j => Nat.ble 5 j && Nat.beq (rb i &&& rb j) 0

def acceptPair (x y : ℕ) (V : List ℕ) : Bool :=
  witnessPair V && Nat.beq (box V) (2^x ||| 2^y)

/- The rows through `x` and not through `y`. -/
def apart (x y : ℕ) : List ℕ := (cols x).filter fun i => !(rb i).testBit y

def pairSide (t : ℕ) (b : Bool) (i : ℕ) : Bool := (Nat.blt (i*t % 509) 255) == b

/- `k` rows from each side, all in the same half of the splitting `t`. -/
def pairPick (t k : ℕ) (b : Bool) (A B : List ℕ) : List ℕ :=
  (A.filter (pairSide t b)).take k ++ (B.filter (pairSide t b)).take k

def verifyPair (h x y : ℕ) : Bool :=
  match h with
  | 0 => (2962 :: (apart x y ++ apart y x)).all fun e =>
      acceptPair x y ((apart x y ++ apart y x).filter fun i => !Nat.beq i e)
  | h+1 =>
    let t := (h+1) % 128 + 1
    let k := (h+1) / 128 + 2
    acceptPair x y (pairPick t k true (apart x y) (apart y x)) &&
      acceptPair x y (pairPick t k false (apart x y) (apart y x))

def Single (x y e i : ℕ) := i ∈ I ∧ i ≠ e ∧ (R i ∩ {x,y}).card = 1

lemma pairApart_ok {x y i : ℕ} (hx : x ∈ D) (h : i ∈ apart x y) :
    i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
  obtain ⟨hc,hn⟩ := List.mem_filter.mp h
  obtain ⟨hi,hr⟩ := col_row hx (col_mem.mpr hc)
  have hy : y ∉ R i := by
    intro hy
    rw [← bit] at hy
    simp [hy] at hn
  refine ⟨hi,?_⟩
  have he : R i ∩ {x,y} = {x} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h1,rfl|rfl⟩
      · rfl
      · exact (hy h1).elim
    · rintro rfl
      exact ⟨hr,.inl rfl⟩
  rw [he,card_singleton]

lemma both_ok {x y i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (h : i ∈ apart x y ∨ i ∈ apart y x) :
    i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
  rcases h with h|h
  · exact pairApart_ok hx h
  · rw [pair_comm]
    exact pairApart_ok hy h

lemma pairPick_ok {t k : ℕ} {b : Bool} {A B : List ℕ} {i : ℕ} (h : i ∈ pairPick t k b A B) :
    (i ∈ A ∨ i ∈ B) ∧ pairSide t b i = true := by
  rcases List.mem_append.mp h with h|h
  · have h := List.mem_filter.mp (List.mem_of_mem_take h)
    exact ⟨.inl h.1,h.2⟩
  · have h := List.mem_filter.mp (List.mem_of_mem_take h)
    exact ⟨.inr h.1,h.2⟩

lemma choice_ok {h x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hv : verifyPair h x y = true) (e : ℕ) :
    ∃ V : List ℕ, acceptPair x y V = true ∧ ∀ i ∈ V, Single x y e i := by
  cases h with
  | zero =>
    let V := apart x y ++ apart y x
    let f := if e ∈ V then e else 2962
    have hf : f ∈ 2962 :: V := by by_cases he : e ∈ V <;> simp [f,he]
    refine ⟨_,List.all_eq_true.mp hv f hf,?_⟩
    intro i hi
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hi
    have hp := both_ok hx hy (List.mem_append.mp hm)
    refine ⟨hp.1,?_,hp.2⟩
    rintro rfl
    have hm' : i ∈ V := hm
    simp [f,hm'] at hn
  | succ h =>
    let t := (h+1) % 128 + 1
    let k := (h+1) / 128 + 2
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
    let b := !(Nat.blt (e*t % 509) 255)
    refine ⟨pairPick t k b (apart x y) (apart y x),?_,?_⟩
    · cases hb : b
      · exact h2
      · exact h1
    intro i hi
    obtain ⟨hm,hs⟩ := pairPick_ok hi
    have hp := both_ok hx hy hm
    refine ⟨hp.1,?_,hp.2⟩
    rintro rfl
    simp only [pairSide,b,beq_iff_eq] at hs
    cases hq : Nat.blt (i*t % 509) 255 <;> simp [hq] at hs

structure PairCert (x y e : ℕ) : Prop where
  localize : ∃ i, Single x y e i ∧ 5 ≤ i ∧
    ∃ j, Single x y e j ∧ 5 ≤ j ∧ Disjoint (R i) (R j)
  restrict : ∀ z ∈ D, (∀ i, Single x y e i → ∀ j, Single x y e j →
    fits z (R i) (R j)) → z ∈ ({x,y} : Finset ℕ)

lemma PairCert.symm {x y e : ℕ} (h : PairCert x y e) : PairCert y x e := by
  constructor
  · simpa only [Single,pair_comm (a:=x) (b:=y)] using h.localize
  · simpa only [Single,pair_comm (a:=x) (b:=y)] using h.restrict

lemma verify_cert {h x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hv : verifyPair h x y = true)
    (e : ℕ) : PairCert x y e := by
  obtain ⟨V,ha,hs⟩ := choice_ok hx hy hv e
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ha
  constructor
  · simp only [witnessPair,List.any_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ha
    obtain ⟨i,hi,hp,j,hj,hq,hh⟩ := ha
    refine ⟨i,hs i hi,hp,j,hs j hj,hq,disjoint_left.mpr ?_⟩
    intro z hz hw
    have he : (rb i &&& rb j).testBit z = true := by
      rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
      exact ⟨hz,hw⟩
    simp [hh] at he
  · intro z hz hf
    have ht : (box V).testBit z = true :=
      meet_ok hz fun i hi => meet_ok hz fun j hj =>
        cut_ok hz (hf i (hs i hi) j (hs j hj))
    rw [Nat.eq_of_beq_eq_true hb,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ht
    rw [mem_insert,mem_singleton]
    exact ht.imp Eq.symm Eq.symm

/- All pairs of points of a parent. The hints for the point `y` are the digits
of `h` to the base 256, the latest point before `y` first. -/
def pairScan (y : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: s, h => verifyPair (h % 256) x y && pairScan y s (h / 256)

def walk : List ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | s, y :: t, h :: H => pairScan y s h && walk (y :: s) t H

def pairRow (H : List ℕ) (p : ℕ) : Bool := walk [] (rows p) H

lemma pairScan_ok {y : ℕ} (hy : y ∈ D) : ∀ {s : List ℕ} {h : ℕ}, (∀ x ∈ s, x ∈ D) →
    pairScan y s h = true → ∀ x ∈ s, ∀ e, PairCert x y e
  | [], _, _, _ => by simp
  | a :: s, h, hs, hv => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact verify_cert (hs _ List.mem_cons_self) hy h1
    · exact pairScan_ok hy (fun z hz => hs z (List.mem_cons_of_mem _ hz)) h2 x hx

lemma walk_ok : ∀ {t s H : List ℕ}, (∀ x ∈ s, x ∈ D) → (∀ x ∈ t, x ∈ D) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ e, PairCert x y e) → walk s t H = true →
    ∀ x, (x ∈ s ∨ x ∈ t) → ∀ y, (y ∈ s ∨ y ∈ t) → x ≠ y → ∀ e, PairCert x y e
  | [], s, H, _, _, hp, _ => by simpa using hp
  | y :: t, s, [], _, _, _, hv => by simp [walk] at hv
  | y :: t, s, h :: H, hs, ht, hp, hv => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
    have hy := ht y List.mem_cons_self
    have hn := pairScan_ok hy hs h1
    have ih := walk_ok (t := t) (s := y :: s) (H := H)
      (by intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hy
          · exact hs x hx)
      (fun x hx => ht x (List.mem_cons_of_mem _ hx))
      (by intro a ha b hb hab
          rcases List.mem_cons.mp ha with ha'|ha'
          · rcases List.mem_cons.mp hb with hb'|hb'
            · exact (hab (ha'.trans hb'.symm)).elim
            · exact fun e => ha' ▸ (hn b hb' e).symm
          · rcases List.mem_cons.mp hb with hb'|hb'
            · exact fun e => hb' ▸ hn a ha' e
            · exact hp a ha' b hb' hab) h2
    intro a ha b hb
    apply ih a (by simpa [or_assoc,or_left_comm] using ha) b
      (by simpa [or_assoc,or_left_comm] using hb)

lemma pairRow_ok {H : List ℕ} {p : ℕ} (hp : p ∈ I) (hv : pairRow H p = true)
    {x y : ℕ} (hx : x ∈ R p) (hy : y ∈ R p) (hne : x ≠ y) (e : ℕ) : PairCert x y e :=
  walk_ok (s := []) (by simp) (fun z hz => row_subset hp (row_mem.mpr hz)) (by simp) hv
    x (.inr (row_mem.mp hx)) y (.inr (row_mem.mp hy)) hne e

end TLS09.J15
