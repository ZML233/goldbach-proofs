import Conjectures.TriangleLogSaving.Jr11.Rows

/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.TriangleLogSaving.Je02.Screen, goldbach-proofs,
SHA256 966187ca2e57bf1d348b5647e466f917d30077b83138fb4506c313f6ef826e7a,
based in turn on Je01 by carl-joseph-lee. This version changes the
geometry, uses a variable number of children per parent, and adds
extra coordinate equations for nested pairs. All tables are new. -/

namespace JR11Frame
open Finset
open Puncture (I mask mark twice avoids twice_ok)

def Clash (S A : Finset ℕ) (e : ℕ) :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

def iso (a x i : ℕ) : Bool := decide (i < 175) && ((rb i &&& a) == 2^x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ R i ∩ A.toFinset = {x} := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi,?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and,Bool.and_eq_true,bit hi,mark,Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter,List.mem_toFinset,mem_singleton,eq_comm (a:=y)]
  exact Iff.of_eq hz

def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (cols x).filter (iso a x)

def conflicts (s : ℕ) (v : List ℕ) :=
  v.flatMap fun i => ((v.filter fun j => (rb i &&& rb j &&& s) == 0).map (fun j => (i,j)))

/- In a branch, keep is already part of the light support and more
contains the still undecided points. A pair that works on this whole
interval certifies every continuation at once. -/
def ready (s : ℕ) (more keep : List ℕ) : Bool :=
  twice (conflicts s (opts (mask (more ++ keep)) keep))

lemma ready_ok {S more keep : List ℕ} {A : Finset ℕ}
    (h : ready (mask S) more keep = true) (e : ℕ)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  unfold ready at h
  obtain ⟨⟨i,j⟩,hp,hne⟩ := twice_ok h e
  simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,
    beq_iff_eq] at hp
  obtain ⟨a,ha,b,⟨hb,hd⟩,rfl,rfl⟩ := hp
  simp only [avoids,Bool.and_eq_true,bne_iff_ne] at hne
  have alone (k : ℕ) (hk : k ∈ opts (mask (more ++ keep)) keep) :
      k ∈ I ∧ (R k ∩ A).card = 1 := by
    obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk',he⟩ := iso_ok (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : R k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]
        exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ R k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1,lo _ hx⟩)
    exact ⟨hk',by rw [eq,card_singleton]⟩
  obtain ⟨hi,hi'⟩ := alone _ ha
  obtain ⟨hj,hj'⟩ := alone _ hb
  refine ⟨_,hi,hne.1,_,hj,hne.2,hi',hj',disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit hi,bit hj,mark]
    exact ⟨⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

def exposed (s x : ℕ) := (cols x).any (iso s x)

lemma expose {S : List ℕ} {x : ℕ} (h : exposed (mask S) x = true) :
    ∃ i ∈ I, R i ∩ S.toFinset = {x} := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,iso_ok hi⟩


def prune (s : ℕ) : List ℕ → List ℕ → Bool
  | [], keep => keep.length < 2 || ready s [] keep
  | x :: xs, keep =>
    (decide (2 ≤ keep.length) && ready s (x :: xs) keep) ||
    (prune s xs keep && prune s xs (x :: keep))

lemma prune_ok {S : List ℕ} {A : Finset ℕ} (e : ℕ) (hc : 1 < A.card)
    (more keep : List ℕ) (h : prune (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    simp only [prune,hs,decide_false,Bool.false_or] at h
    exact ready_ok h e lo hi
  | cons x xs ih =>
    rw [prune,Bool.or_eq_true] at h
    rcases h with cert|branches
    · exact ready_ok (Bool.and_eq_true_iff.mp cert).2 e lo hi
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp branches
    by_cases hx : x ∈ A
    · refine ih (x :: keep) right ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact lo y hy
      · intro y hy
        have h' := hi y hy
        simp only [List.mem_cons] at h' ⊢
        tauto
    · refine ih keep left lo ?_
      intro y hy
      rcases hi y hy with h'|h'
      · rcases List.mem_cons.mp h' with rfl|h'
        · exact (hx hy).elim
        · exact .inl h'
      · exact .inr h'

-- An isolated difference on a light point can only be hidden by the
-- one erasure. A possible light support thus has at most one exposed
-- point. Enumerate subsets of the unexposed points with this one extra.
def screen (s : List ℕ) :=
  let b := s.dedup
  let p := exposed (mask s)
  let y := b.filter p
  let z := b.filter fun x => !p x
  (List.range 2).all fun n =>
    (y.sublistsLen n).all fun u => prune (mask s) z u

lemma screen_ok {s : List ℕ} (h : screen s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ s.toFinset = {x} → i = e) : Clash s.toFinset A e := by
  let p := exposed (mask s)
  let y := s.dedup.filter p
  let z := s.dedup.filter fun x => !p x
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
  have hy : u ∈ y.sublistsLen u.length := List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩
  have h1 := List.all_eq_true.mp h u.length (List.mem_range.mpr len)
  have h2 := List.all_eq_true.mp h1 u hy
  refine prune_ok e hc z u h2 (fun x hx => (hu x hx).1) ?_
  intro x hx
  have hx' := List.mem_toFinset.mp (ha hx)
  simp only [z,u,y,List.mem_filter,List.mem_dedup,keep,decide_eq_true_eq]
  cases p x <;> simp [hx,hx']

def board (p q : ℕ) := rows p ++ rows q

lemma board_eq {p q : ℕ} (hp : p < 28) (hq : q < 28) :
    (board p q).toFinset = R p ∪ R q := by
  have a : p ∈ I := mem_range.mpr (by omega)
  have b : q ∈ I := mem_range.mpr (by omega)
  rw [board,List.toFinset_append,tab a,tab b]

def safeRow (p : ℕ) :=
  (List.range 28).all fun q => decide (q < p) || screen (board p q)

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe0 : ∀ z : Fin 1, safeRow (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe1 : ∀ z : Fin 1, safeRow (1 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe2 : ∀ z : Fin 1, safeRow (2 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe3 : ∀ z : Fin 1, safeRow (3 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe4 : ∀ z : Fin 1, safeRow (4 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe5 : ∀ z : Fin 1, safeRow (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe6 : ∀ z : Fin 1, safeRow (6 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe7 : ∀ z : Fin 1, safeRow (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe8 : ∀ z : Fin 1, safeRow (8 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe9 : ∀ z : Fin 1, safeRow (9 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe10 : ∀ z : Fin 1, safeRow (10 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe11 : ∀ z : Fin 1, safeRow (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe12 : ∀ z : Fin 1, safeRow (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe13 : ∀ z : Fin 1, safeRow (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe14 : ∀ z : Fin 1, safeRow (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe15 : ∀ z : Fin 1, safeRow (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe16 : ∀ z : Fin 1, safeRow (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe17 : ∀ z : Fin 1, safeRow (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe18 : ∀ z : Fin 2, safeRow (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe19 : ∀ z : Fin 2, safeRow (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe20 : ∀ z : Fin 2, safeRow (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe21 : ∀ z : Fin 2, safeRow (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe22 : ∀ z : Fin 2, safeRow (26 + z.val) = true := by decide +kernel

lemma safe {i : ℕ} (hi : i < 28) : safeRow i = true := by
  by_cases h0 : i < 1
  · have h : safeRow (0 + (i - 0)) = true := safe0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 2
  · have h : safeRow (1 + (i - 1)) = true := safe1 ⟨i - 1, by omega⟩
    rwa [show 1 + (i - 1) = i by omega] at h
  by_cases h2 : i < 3
  · have h : safeRow (2 + (i - 2)) = true := safe2 ⟨i - 2, by omega⟩
    rwa [show 2 + (i - 2) = i by omega] at h
  by_cases h3 : i < 4
  · have h : safeRow (3 + (i - 3)) = true := safe3 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases h4 : i < 5
  · have h : safeRow (4 + (i - 4)) = true := safe4 ⟨i - 4, by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases h5 : i < 6
  · have h : safeRow (5 + (i - 5)) = true := safe5 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h6 : i < 7
  · have h : safeRow (6 + (i - 6)) = true := safe6 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h7 : i < 8
  · have h : safeRow (7 + (i - 7)) = true := safe7 ⟨i - 7, by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases h8 : i < 9
  · have h : safeRow (8 + (i - 8)) = true := safe8 ⟨i - 8, by omega⟩
    rwa [show 8 + (i - 8) = i by omega] at h
  by_cases h9 : i < 10
  · have h : safeRow (9 + (i - 9)) = true := safe9 ⟨i - 9, by omega⟩
    rwa [show 9 + (i - 9) = i by omega] at h
  by_cases h10 : i < 11
  · have h : safeRow (10 + (i - 10)) = true := safe10 ⟨i - 10, by omega⟩
    rwa [show 10 + (i - 10) = i by omega] at h
  by_cases h11 : i < 12
  · have h : safeRow (11 + (i - 11)) = true := safe11 ⟨i - 11, by omega⟩
    rwa [show 11 + (i - 11) = i by omega] at h
  by_cases h12 : i < 13
  · have h : safeRow (12 + (i - 12)) = true := safe12 ⟨i - 12, by omega⟩
    rwa [show 12 + (i - 12) = i by omega] at h
  by_cases h13 : i < 14
  · have h : safeRow (13 + (i - 13)) = true := safe13 ⟨i - 13, by omega⟩
    rwa [show 13 + (i - 13) = i by omega] at h
  by_cases h14 : i < 15
  · have h : safeRow (14 + (i - 14)) = true := safe14 ⟨i - 14, by omega⟩
    rwa [show 14 + (i - 14) = i by omega] at h
  by_cases h15 : i < 16
  · have h : safeRow (15 + (i - 15)) = true := safe15 ⟨i - 15, by omega⟩
    rwa [show 15 + (i - 15) = i by omega] at h
  by_cases h16 : i < 17
  · have h : safeRow (16 + (i - 16)) = true := safe16 ⟨i - 16, by omega⟩
    rwa [show 16 + (i - 16) = i by omega] at h
  by_cases h17 : i < 18
  · have h : safeRow (17 + (i - 17)) = true := safe17 ⟨i - 17, by omega⟩
    rwa [show 17 + (i - 17) = i by omega] at h
  by_cases h18 : i < 20
  · have h : safeRow (18 + (i - 18)) = true := safe18 ⟨i - 18, by omega⟩
    rwa [show 18 + (i - 18) = i by omega] at h
  by_cases h19 : i < 22
  · have h : safeRow (20 + (i - 20)) = true := safe19 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases h20 : i < 24
  · have h : safeRow (22 + (i - 22)) = true := safe20 ⟨i - 22, by omega⟩
    rwa [show 22 + (i - 22) = i by omega] at h
  by_cases h21 : i < 26
  · have h : safeRow (24 + (i - 24)) = true := safe21 ⟨i - 24, by omega⟩
    rwa [show 24 + (i - 24) = i by omega] at h
  have h : safeRow (26 + (i - 26)) = true := safe22 ⟨i - 26, by omega⟩
  rwa [show 26 + (i - 26) = i by omega] at h

lemma local_clash {p q : ℕ} (hp : p < 28) (hq : q < 28) (hpq : p ≤ q)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  have h0 := List.all_eq_true.mp (safe hp) q (List.mem_range.mpr hq)
  have h1 : screen (board p q) = true := by
    simpa only [show ¬ q < p from hpq.not_gt,decide_false,Bool.false_or] using h0
  rw [← board_eq hp hq] at ha light ⊢
  exact screen_ok h1 ha hc e light

lemma clash {p q : ℕ} (hp : p < 28) (hq : q < 28)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  rcases le_total p q with h|h
  · exact local_clash hp hq h ha hc e light
  rw [union_comm] at ha light ⊢
  exact local_clash hq hp h ha hc e light

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma vacancy : ∀ p q : Fin 28, ∃ a : Fin 175, rb a &&& (rb p ||| rb q) = 0 ∧
    ∃ b : Fin 175, a ≠ b ∧ rb b &&& (rb p ||| rb q) = 0 := by decide +kernel

lemma away {p q : ℕ} (hp : p < 28) (hq : q < 28) (e : ℕ) :
    ∃ i ∈ I, i ≠ e ∧ Disjoint (R i) (R p ∪ R q) := by
  obtain ⟨a,ha,b,ne,hb⟩ := vacancy ⟨p,hp⟩ ⟨q,hq⟩
  have finish (i : Fin 175) (h : rb i &&& (rb p ||| rb q) = 0) (he : i.val ≠ e) :
      ∃ i ∈ I, i ≠ e ∧ Disjoint (R i) (R p ∪ R q) := by
    refine ⟨i.val,mem_range.mpr (by omega),he,disjoint_left.mpr ?_⟩
    intro x hi hx
    have hm : (rb i &&& (rb p ||| rb q)).testBit x = true := by
      rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
        bit (i:=i.val) (mem_range.mpr (by omega)),bit (i:=p) (mem_range.mpr (by omega)),
        bit (i:=q) (mem_range.mpr (by omega))]
      exact ⟨hi,mem_union.mp hx⟩
    simp [h] at hm
  by_cases h : a.val = e
  · exact finish b hb (fun eq => ne (Fin.ext (h.trans eq.symm)))
  exact finish a ha h

end JR11Frame
