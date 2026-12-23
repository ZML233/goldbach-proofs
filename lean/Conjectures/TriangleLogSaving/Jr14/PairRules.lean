import Conjectures.TriangleLogSaving.Jr14.Hints

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset
open Puncture (mask mark fits)

def world : ℕ := 2^1129 - 1

lemma world_ok {z : ℕ} (hz : z ∈ D) : world.testBit z = true := by
  have := mem_range.mp hz
  unfold world
  rw [Nat.testBit_two_pow_sub_one]
  simp [this]

def cut (a b : ℕ) :=
  if a &&& b = 0 then a ||| b else
  if a &&& b = a then a ||| (world ^^^ b) else world

lemma cut_ok {z i j : ℕ} (hz : z ∈ D)
    (h : fits z (R i) (R j)) :
    (cut (rb i) (rb j)).testBit z = true := by
  unfold cut
  have hw := world_ok hz
  split
  · next he =>
    have hd : Disjoint (R i) (R j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and,Bool.and_eq_true,bit i,bit j]; exact ⟨hx,hy⟩
      simp [he] at e
    rw [Nat.testBit_or,Bool.or_eq_true,bit i,bit j]
    exact mem_union.mp (h.1 hd)
  split
  · next he =>
    have hs : R i ⊆ R j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he,bit i]; exact hx
      rw [Nat.testBit_and,Bool.and_eq_true,bit i,bit j] at hx'
      exact hx'.2
    rcases h.2 hs with h'|h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit j z).mp h')
      simp [Nat.testBit_or,Nat.testBit_xor,hw,hf]
    · simp [Nat.testBit_or,(bit i z).mpr h']
  exact hw

def meet (V : List ℕ) (f : ℕ → ℕ) : ℕ :=
  V.foldr (fun i a => f i &&& a) world

lemma meet_ok {z : ℕ} (hz : z ∈ D) {V : List ℕ} {f : ℕ → ℕ}
    (h : ∀ i ∈ V, (f i).testBit z = true) : (meet V f).testBit z = true := by
  induction V with
  | nil => exact world_ok hz
  | cons i V ih =>
    change (f i &&& meet V f).testBit z = true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h _ (by simp),ih fun j hj => h j (by simp [hj])⟩

def box (V : List ℕ) :=
  meet V fun i => meet V fun j => cut (rb i) (rb j)

def partner (x y i : ℕ) := decide (i < 1133) && ((rb i &&& mask [x,y]) == 2^x)
def divideRows (t i : ℕ) := decide ((i*t) % 509 < 255)
def witnessPair (V : List ℕ) :=
  V.any fun i => decide (5 ≤ i) && V.any fun j => decide (5 ≤ j) && ((rb i &&& rb j) == 0)
def acceptPair (x y : ℕ) (V : List ℕ) := witnessPair V && (box V == mask [x,y])

def hint (p x y : ℕ) :=
  let i := (rows p).idxOf x
  let j := (rows p).idxOf y
  (hints p >>> (8*(j*(j-1)/2+i))) % 256

def pick (x y t : ℕ) (b : Bool) :=
  ((cols x).filter (fun i => partner x y i && (divideRows t i == b))).take 2
def chosen (x y t : ℕ) (b : Bool) := pick x y t b ++ pick y x t b

def fullSet (x y : ℕ) :=
  (cols x).filter (partner x y) ++ (cols y).filter (partner y x)

def verifyPair (p x y : ℕ) : Bool :=
  let t := hint p x y
  if t = 0 then
    let V := fullSet x y
    (1133 :: V).all fun e => acceptPair x y (V.filter (· != e))
  else acceptPair x y (chosen x y t true) && acceptPair x y (chosen x y t false)

def pairRow (p : ℕ) : Bool :=
  (rows p).all fun x => (rows p).all fun y => decide (y ≤ x) || verifyPair p x y

def Single (x y e i : ℕ) := i ∈ I ∧ i ≠ e ∧ (R i ∩ {x,y}).card = 1

lemma partner_ok {x y i : ℕ} (h : partner x y i = true) :
    i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
  simp only [partner,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have he : R i ∩ {x,y} = {x} := by
    ext z
    have h1 := congrArg (fun n : ℕ => n.testBit z = true) h.2
    simp only [Nat.testBit_and,Bool.and_eq_true,bit,mark,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at h1
    rw [eq_comm (a:=x) (b:=z)] at h1
    rw [mem_inter,mem_insert,mem_singleton,mem_singleton]
    exact Iff.of_eq h1
  exact ⟨mem_range.mpr h.1,by rw [he,card_singleton]⟩

lemma invert_partner {x y i : ℕ} (h : partner y x i = true) :
    i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
  rw [pair_comm]
  exact partner_ok h

lemma pick_ok {x y i t : ℕ} {b : Bool} (h : i ∈ pick x y t b) :
    partner x y i = true ∧ divideRows t i = b := by
  have hh : i ∈ (cols x).filter (fun k => partner x y k && (divideRows t k == b)) :=
    List.mem_of_mem_take h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hh).2
  exact ⟨ha,beq_iff_eq.mp hb⟩

lemma choice_ok {p x y : ℕ} (h : verifyPair p x y = true) (e : ℕ) :
    ∃ V : List ℕ, acceptPair x y V = true ∧ ∀ i ∈ V, Single x y e i := by
  dsimp only [verifyPair] at h
  split at h
  · let V := fullSet x y
    let f := if e ∈ V then e else 1133
    have hf : f ∈ 1133 :: V := by by_cases he : e ∈ V <;> simp [f,he]
    refine ⟨_,List.all_eq_true.mp h f hf,?_⟩
    intro i hi
    obtain ⟨hv,hn⟩ := List.mem_filter.mp hi
    have hne : i ≠ e := by
      intro he
      subst i
      have hv' : e ∈ V := hv
      simp [f,hv'] at hn
    have hp : i ∈ I ∧ (R i ∩ {x,y}).card = 1 := by
      rcases List.mem_append.mp hv with hl|hr
      · exact partner_ok (List.mem_filter.mp hl).2
      · exact invert_partner (List.mem_filter.mp hr).2
    exact ⟨hp.1,hne,hp.2⟩
  · let t := hint p x y
    let b := !(divideRows t e)
    refine ⟨chosen x y t b,?_,?_⟩
    · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      cases b
      · exact h2
      · exact h1
    intro i hi
    have hn (he : divideRows t i = b) : i ≠ e := by
      rintro rfl
      simp [b] at he
    rcases List.mem_append.mp hi with h'|h'
    · obtain ⟨h1,h2⟩ := pick_ok h'
      exact ⟨(partner_ok h1).1,hn h2,(partner_ok h1).2⟩
    · obtain ⟨h1,h2⟩ := pick_ok h'
      exact ⟨(invert_partner h1).1,hn h2,(invert_partner h1).2⟩

structure PairCert (x y e : ℕ) : Prop where
  localize : ∃ i, Single x y e i ∧ 5 ≤ i ∧
    ∃ j, Single x y e j ∧ 5 ≤ j ∧ Disjoint (R i) (R j)
  restrict : ∀ z ∈ D, (∀ i, Single x y e i → ∀ j, Single x y e j →
    fits z (R i) (R j)) → z ∈ ({x,y} : Finset ℕ)

lemma verify_cert {p x y : ℕ} (h : verifyPair p x y = true) (e : ℕ) : PairCert x y e := by
  obtain ⟨V,hv,hs⟩ := choice_ok h e
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hv
  constructor
  · simp only [witnessPair,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq] at ha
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
    rw [beq_iff_eq.mp hb,mark] at ht
    simpa using ht

end TLS14
