import Conjectures.TriangleLogSaving.Jr14.Base

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset
open Puncture (mask mark twice avoids twice_ok)

def Clash (S A : Finset ℕ) (e : ℕ) :=
  ∃ i ∈ priv, i ≠ e ∧ ∃ j ∈ priv, j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

def iso (a x i : ℕ) : Bool := decide (i < 1133 ∧ 5 ≤ i) && ((rb i &&& a) == 2^x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ priv ∧ R i ∩ A.toFinset = {x} := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hi : i ∈ priv := private_iff.mpr ⟨mem_range.mpr h.1.1,h.1.2⟩
  refine ⟨hi,?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and,Bool.and_eq_true,bit,mark,Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter,List.mem_toFinset,mem_singleton,eq_comm (a:=y)]
  exact Iff.of_eq hz

def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (cols x).filter (iso a x)

def conflicts (s : ℕ) (v : List ℕ) :=
  v.flatMap fun i => ((v.filter fun j => (rb i &&& rb j &&& s) == 0).map (fun j => (i,j)))

def test (s : ℕ) (A : List ℕ) :=
  A.length < 2 || twice (conflicts s (opts (mask A) A))

lemma test_ok {S A : List ℕ} (h : test (mask S) A = true) (hc : 1 < A.toFinset.card)
    (e : ℕ) : Clash S.toFinset A.toFinset e := by
  have hs : 2 ≤ A.length := lt_of_lt_of_le hc (List.toFinset_card_le A)
  simp only [test,show ¬ A.length < 2 from hs.not_gt,decide_false,Bool.false_or] at h
  obtain ⟨⟨i,j⟩,hp,hne⟩ := twice_ok h e
  simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,
    beq_iff_eq] at hp
  obtain ⟨a,ha,b,⟨hb,hd⟩,rfl,rfl⟩ := hp
  simp only [avoids,Bool.and_eq_true,bne_iff_ne] at hne
  have alone (k : ℕ) (hk : k ∈ opts (mask A) A) : k ∈ priv ∧ (R k ∩ A.toFinset).card = 1 := by
    obtain ⟨x,_,hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk',he⟩ := iso_ok (List.mem_filter.mp hh).2
    exact ⟨hk',by rw [he,card_singleton]⟩
  obtain ⟨hi,hi'⟩ := alone _ ha
  obtain ⟨hj,hj'⟩ := alone _ hb
  refine ⟨_,hi,hne.1,_,hj,hne.2,hi',hj',disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit,bit,mark]
    exact ⟨⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

def exposed (s x : ℕ) := (cols x).any (iso s x)

lemma expose {S : List ℕ} {x : ℕ} (h : exposed (mask S) x = true) :
    ∃ i ∈ priv, R i ∩ S.toFinset = {x} := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,iso_ok hi⟩

def screen (s : List ℕ) :=
  let b := s.dedup
  let p := exposed (mask s)
  let y := b.filter p
  let z := (s.filter fun x => !p x).dedup
  z.sublists.all fun t => t.isEmpty ||
    (List.range 2).all fun n =>
      (y.sublistsLen n).all fun u => test (mask s) (t ++ u)

lemma screen_ok {s : List ℕ} (h : screen s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ s.toFinset = {x} → i = e) : Clash s.toFinset A e := by
  let p := exposed (mask s)
  let y := s.dedup.filter p
  let z := (s.filter fun x => !p x).dedup
  let keep := fun x => decide (x ∈ A)
  let t := z.filter keep
  let u := y.filter keep
  have hu : ∀ x ∈ u, x ∈ A ∧ exposed (mask s) x = true := by
    simp [u,y,keep,p]
  have hle : u.toFinset.card ≤ 1 := by
    by_contra! hbig
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp hbig
    obtain ⟨ax,ex⟩ := hu x (List.mem_toFinset.mp hx)
    obtain ⟨ay,ey⟩ := hu y (List.mem_toFinset.mp hy)
    obtain ⟨i,hi,ui⟩ := expose ex
    obtain ⟨j,hj,uj⟩ := expose ey
    rw [light _ ax _ hi ui] at ui
    rw [light _ ay _ hj uj] at uj
    exact hxy (singleton_inj.mp (ui.symm.trans uj))
  have hn : u.Nodup := (List.nodup_dedup _).filter _ |>.filter _
  have len : u.length < 2 := by rw [← List.toFinset_card_of_nodup hn]; omega
  have ht : t ∈ z.sublists := List.mem_sublists.mpr List.filter_sublist
  have hy : u ∈ y.sublistsLen u.length := List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩
  have h0 := List.all_eq_true.mp h t ht
  have eq : (t++u).toFinset = A := by
    ext x
    have him : x ∈ A → x ∈ s := fun hx => List.mem_toFinset.mp (ha hx)
    simp only [List.mem_toFinset,List.mem_append,t,u,y,z,List.mem_filter,
      List.mem_dedup,keep, decide_eq_true_eq]
    cases p x <;> simp_all
  rw [← eq] at hc ⊢
  have he : t.isEmpty ≠ true := by
    intro h'
    have ht' := List.isEmpty_iff.mp h'
    rw [ht',List.nil_append] at hc
    omega
  have h1 := List.all_eq_true.mp ((Bool.or_eq_true_iff.mp h0).resolve_left he)
    u.length (List.mem_range.mpr len)
  exact test_ok (List.all_eq_true.mp h1 u hy) hc e

def safeRow (p : ℕ) : Bool :=
  (List.range 140).all fun q => decide (q < p) || screen (rows p ++ rows q)

def blank (p q t : ℕ) := (rb t &&& (rb p ||| rb q)) == 0
def gapList (p q : ℕ) := ((List.range 18).map (· + 5)).filter (blank p q)

def safeGap (p : ℕ) : Bool :=
  (List.range 140).all fun q =>
    (gapList p q).any fun a => (gapList p q).any fun b => a != b

end TLS14
