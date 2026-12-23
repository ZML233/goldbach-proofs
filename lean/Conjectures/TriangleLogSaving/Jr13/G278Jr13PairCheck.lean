import Conjectures.TriangleLogSaving.Jr13.G278Jr13Mask
import Conjectures.TriangleLogSaving.Jr13.G284Jr13Certificates

/- SPDX-License-Identifier: Apache-2.0
   The bit-mask reflection adapts JE09 PairRules, goldbach-proofs commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13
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
def witnessPair (V : List ℕ) :=
  V.any fun i => decide (5 ≤ i) && V.any fun j => decide (5 ≤ j) && ((rb i &&& rb j) == 0)
def acceptPair (x y : ℕ) (V : List ℕ) := witnessPair V && (box V == mask [x,y])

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

def fullSet (x y : ℕ) :=
  (cols x).filter (partner x y) ++ (cols y).filter (partner y x)

def verifyPair (x y : ℕ) : Bool :=
  let V := fullSet x y
  (1133 :: V).all fun e => acceptPair x y (V.filter (· != e))

lemma choice_ok {x y : ℕ} (h : verifyPair x y = true) (e : ℕ) :
    ∃ V, acceptPair x y V = true ∧ ∀ i ∈ V, Single x y e i := by
  let V := fullSet x y
  let f := if e ∈ V then e else 1133
  have hf : f ∈ 1133 :: V := by by_cases he : e ∈ V <;> simp [f,he]
  refine ⟨V.filter (· != f),List.all_eq_true.mp h f hf,?_⟩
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

lemma cert_of_choice {x y e : ℕ} {V : List ℕ} (hv : acceptPair x y V = true)
    (hs : ∀ i ∈ V, Single x y e i) : PairCert x y e := by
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

lemma verify_cert {x y : ℕ} (h : verifyPair x y = true) (e : ℕ) : PairCert x y e := by
  obtain ⟨_,hv,hs⟩ := choice_ok h e
  exact cert_of_choice hv hs

end JR13
