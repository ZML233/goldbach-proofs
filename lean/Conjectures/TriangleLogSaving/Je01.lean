import Mathlib
import Conjectures.TriangleLogSaving.Jx05

/- A cyclic design with five new triples of marked offsets and four deletions.
The rotation API and the idea of slicing into parents and children come
from Jx05. The dense case follows the three-packet strategy of J05.
Here the fixed-size rank check packs all erasures into integer lanes.
For sparse signals, localize to two parent rows and certify an obstruction
using disjoint singleton traces after omitting at most one heavy point. -/

namespace Puncture
open JX Finset

def pattern : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,0),(29,1),(34,2)}
  | 1 => {(29,1),(21,3),(2,4)}
  | 2 => {(34,2),(21,4),(12,3)}
  | 3 => {(0,4),(15,4),(2,3)}
  | _ => {(0,4),(8,3),(23,3)}

def hit (x i : ℕ) : Prop :=
  ∃ a ∈ pattern (x / 35), (a.1 + x % 35) % 35 = i % 35 ∧ (i / 35 = 0 ∨ a.2 = i / 35)

instance (x i : ℕ) : Decidable (hit x i) := by unfold hit; infer_instance

lemma rot_hit (u x i : ℕ) : hit (rot u x) (rot u i) ↔ hit x i := by
  unfold hit
  rw [show rot u x / 35 = x / 35 by unfold rot; omega]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  unfold rot
  omega

def I := range 175
def R (i : ℕ) := I.filter (fun x => hit x i)

lemma mem {x i : ℕ} : x ∈ R i ↔ x ∈ I ∧ hit x i := mem_filter

lemma par {x i : ℕ} (h : x ∈ R i) : x ∈ R (i % 35) := by
  obtain ⟨hx,a,ha,he,_⟩ := mem.mp h
  exact mem.mpr ⟨hx,a,ha,by rw [he,Nat.mod_mod],.inl (by omega)⟩

lemma rotR (u i : ℕ) : (R i).image (rot u) = R (rot u i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem.mpr ⟨mem_range.mpr (rot_lt (mem_range.mp (mem.mp hx).1) _),
      (rot_hit ..).mpr (mem.mp hx).2⟩
  · intro hz
    have h : z ∈ (range 175).image (rot u) := by rw [rot_range]; exact (mem.mp hz).1
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x,mem.mpr ⟨hx,(rot_hit ..).mp (mem.mp hz).2⟩,rfl⟩

def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| mask xs

lemma mark (v : List ℕ) (x : ℕ) : (mask v).testBit x = true ↔ x ∈ v := by
  induction v with
  | nil => simp [mask]
  | cons y v ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    tauto

def seedsOf : ℕ → List ℕ
  | 0 => [0,1,6,41,49,68,71,84,93,105,125,138,140,152,167]
  | 1 => [6,41]
  | 2 => [1,71]
  | 3 => [49,93,138,152,167]
  | _ => [68,84,105,125,140]

def rows (i : ℕ) : List ℕ := (seedsOf (i/35)).map (rot (i % 35))
def rb (i : ℕ) := mask (rows i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma initial : ∀ i : Fin 5, (seedsOf i).toFinset = R (35*i.val) := by decide +kernel

lemma tab {i : ℕ} (hi : i ∈ I) : (rows i).toFinset = R i := by
  replace hi := mem_range.mp hi
  have hl : (rows i).toFinset = (seedsOf (i/35)).toFinset.image (rot (i % 35)) := by
    ext x; simp [rows]
  have e : (seedsOf (i/35)).toFinset = R (35*(i/35)) := initial ⟨i/35,by omega⟩
  rw [hl,e,rotR]
  congr 1
  dsimp only [rot]
  omega

lemma bit {i : ℕ} (hi : i ∈ I) (x : ℕ) : (rb i).testBit x = true ↔ x ∈ R i := by
  rw [rb,mark,← tab hi,List.mem_toFinset]

def Clash (S A : Finset ℕ) (e : ℕ) :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

def cols (x : ℕ) := match x/35 with
  | 0 => [0,29,64,34,104].map (rot (x % 35))
  | 1 => [29,64,21,126,2,142].map (rot (x % 35))
  | 2 => [34,104,21,161,12,117].map (rot (x % 35))
  | 3 => [0,140,15,155,2,107].map (rot (x % 35))
  | _ => [0,140,8,113,23,128].map (rot (x % 35))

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

def avoids (e : ℕ) (z : ℕ × ℕ) : Bool := z.1 != e && z.2 != e

def twice : List (ℕ × ℕ) → Bool
  | [] => false
  | z :: zs => zs.any (avoids z.1) && zs.any (avoids z.2)

lemma twice_ok {ps : List (ℕ × ℕ)} (h : twice ps = true) (e : ℕ) :
    ∃ z ∈ ps, avoids e z = true := by
  rcases ps with _|⟨z,zs⟩
  · contradiction
  simp only [twice,Bool.and_eq_true,List.any_eq_true] at h
  by_cases ha : e = z.1
  · obtain ⟨u,hu,hw⟩ := h.1
    exact ⟨u,List.mem_cons_of_mem _ hu,ha.symm ▸ hw⟩
  by_cases hb : e = z.2
  · obtain ⟨u,hu,hw⟩ := h.2
    exact ⟨u,List.mem_cons_of_mem _ hu,hb.symm ▸ hw⟩
  exact ⟨z,by simp,by simp [avoids,Ne.symm ha,Ne.symm hb]⟩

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
  have alone (k : ℕ) (hk : k ∈ opts (mask A) A) : k ∈ I ∧ (R k ∩ A.toFinset).card = 1 := by
    obtain ⟨x,_,hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk',he⟩ := iso_ok (List.mem_filter.mp hh).2
    exact ⟨hk',by rw [he,card_singleton]⟩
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

-- An isolated difference on a light point can only be hidden by the
-- one erasure. A possible light support thus has at most one exposed
-- point. Enumerate subsets of the unexposed points with this one extra.
def screen (s : List ℕ) :=
  let b := s.dedup
  let p := exposed (mask s)
  let y := b.filter p
  let z := b.filter fun x => !p x
  z.sublists.all fun t =>
    (List.range 2).all fun n =>
      (y.sublistsLen n).all fun u => test (mask s) (t ++ u)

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
  have ht : t ∈ z.sublists := List.mem_sublists.mpr List.filter_sublist
  have hy : u ∈ y.sublistsLen u.length := List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩
  have h0 := List.all_eq_true.mp h t ht
  have h1 := List.all_eq_true.mp h0 u.length (List.mem_range.mpr len)
  have h2 := List.all_eq_true.mp h1 u hy
  have eq : (t++u).toFinset = A := by
    ext x
    have him : x ∈ A → x ∈ s := fun hx => List.mem_toFinset.mp (ha hx)
    simp only [List.mem_toFinset,List.mem_append,t,u,y,z,List.mem_filter,
      List.mem_dedup,keep, decide_eq_true_eq]
    cases p x <;> simp_all
  rw [← eq] at hc ⊢
  exact test_ok h2 hc e

def twoRows (q : ℕ) := rows 0 ++ rows q

lemma two_eq {q : ℕ} (h : q < 35) : (twoRows q).toFinset = R 0 ∪ R q := by
  rw [twoRows,List.toFinset_append,tab (by decide),tab (mem_range.mpr (by omega) : q ∈ I)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
lemma screen_all : ∀ q : Fin 18, screen (twoRows q.val) = true := by decide +kernel

lemma local_check {q : ℕ} (hq : q < 18) :
    screen (twoRows q) = true := screen_all ⟨q,hq⟩

lemma across {p q : ℕ} (hp : p < 35) (hq : q < 35) :
    ∃ u l : ℕ, l < 18 ∧ (R p ∪ R q).image (rot u) = (twoRows l).toFinset := by
  by_cases h : (q + (35-p)) % 35 < 18
  · refine ⟨35-p,_,h,?_⟩
    rw [image_union,rotR,rotR,two_eq (by omega)]
    have hi : rot (35-p) p = 0 := by unfold rot; omega
    have hj : rot (35-p) q = (q+(35-p)) % 35 := by unfold rot; omega
    rw [hi,hj]
  · have hh : (p+(35-q)) % 35 < 18 := by omega
    refine ⟨35-q,_,hh,?_⟩
    rw [image_union,rotR,rotR,two_eq (by omega)]
    have hi : rot (35-q) q = 0 := by unfold rot; omega
    have hj : rot (35-q) p = (p+(35-q)) % 35 := by unfold rot; omega
    rw [hi,hj,union_comm]

lemma clash {p q : ℕ} (hp : p < 35) (hq : q < 35) {A : Finset ℕ} (ha : A ⊆ R p ∪ R q)
    (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  obtain ⟨u,l,hl,hS⟩ := across hp hq
  have sur (i : ℕ) (hi : i ∈ I) : ∃ a ∈ I, rot u a = i :=
    mem_image.mp (by rw [I,rot_range]; exact hi : i ∈ I.image (rot u))
  have hr (a : ℕ) (v : Finset ℕ) :
      R (rot u a) ∩ v.image (rot u) = (R a ∩ v).image (rot u) := by
    rw [← rotR,Finset.image_inter _ _ (rot_inj u)]
  have h : Clash (twoRows l).toFinset (A.image (rot u)) (rot u e) := by
    apply screen_ok (local_check hl)
    · rw [← hS]
      exact image_subset_image ha
    · rwa [card_image_of_injective _ (rot_inj u)]
    · intro x hx i hi he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,rfl⟩ := sur i hi
      rw [← hS,hr,← image_singleton] at he
      exact congrArg _ (light y hy a ha (image_injective (rot_inj u) he))
  rw [← hS] at h
  obtain ⟨i,hi,ie,j,hj,je,ai,aj,dij⟩ := h
  obtain ⟨a,ha,rfl⟩ := sur i hi
  obtain ⟨b,hb,rfl⟩ := sur j hj
  rw [hr,card_image_of_injective _ (rot_inj u)] at ai aj
  rw [hr,hr] at dij
  exact ⟨a,ha,fun h => ie (congrArg _ h),b,hb,fun h => je (congrArg _ h),
    ai,aj,disjoint_left.mpr fun _ hx hy => disjoint_left.mp dij
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)⟩

def world : ℕ := 2^175 - 1

lemma world_ok {z : ℕ} (hz : z ∈ I) : world.testBit z = true := by
  have := mem_range.mp hz
  unfold world
  rw [Nat.testBit_two_pow_sub_one]
  simp [this]

def cut (a b : ℕ) :=
  if a &&& b = 0 then a ||| b else
  if a &&& b = a then a ||| (world ^^^ b) else world

def fits (z : ℕ) (A B : Finset ℕ) : Prop :=
  (Disjoint A B → z ∈ A ∪ B) ∧ (A ⊆ B → z ∉ B ∨ z ∈ A)

lemma cut_ok {z i j : ℕ} (hz : z ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    (h : fits z (R i) (R j)) :
    (cut (rb i) (rb j)).testBit z = true := by
  unfold cut
  have hw := world_ok hz
  split
  · next he =>
    have hd : Disjoint (R i) (R j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]; exact ⟨hx,hy⟩
      simp [he] at e
    rw [Nat.testBit_or,Bool.or_eq_true,bit hi,bit hj]
    exact mem_union.mp (h.1 hd)
  split
  · next he =>
    have hs : R i ⊆ R j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he,bit hi]; exact hx
      rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj] at hx'
      exact hx'.2
    rcases h.2 hs with h'|h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit hj z).mp h')
      simp [Nat.testBit_or,Nat.testBit_xor,hw,hf]
    · simp [Nat.testBit_or,(bit hi z).mpr h']
  exact hw

def meet (V : List ℕ) (f : ℕ → ℕ) : ℕ :=
  V.foldr (fun i a => f i &&& a) world

lemma meet_ok {z : ℕ} (hz : z ∈ I) {V : List ℕ} {f : ℕ → ℕ}
    (h : ∀ i ∈ V, (f i).testBit z = true) : (meet V f).testBit z = true := by
  induction V with
  | nil => exact world_ok hz
  | cons i V ih =>
    change (f i &&& meet V f).testBit z = true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h _ (by simp),ih fun j hj => h j (by simp [hj])⟩

def box (V : List ℕ) :=
  meet V fun i => meet V fun j => cut (rb i) (rb j)

-- With exactly two nonzero differences every surviving singleton cut
-- is balanced. Intersect the implied support restrictions on each pair
-- of such cuts and require that there is no third positive point.
def pairTest (x y : ℕ) : Bool :=
  let A := [x,y]
  let V := opts (mask A) A
  (175 :: V).all fun e => box (V.filter (· != e)) == mask A

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma p0 : ∀ y : Fin 175, y.val ≤ 0 ∨ pairTest 0 y = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma p1 : ∀ y : Fin 175, y.val ≤ 35 ∨ pairTest 35 y = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma p2 : ∀ y : Fin 175, y.val ≤ 70 ∨ pairTest 70 y = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma p3 : ∀ y : Fin 175, y.val ≤ 105 ∨ pairTest 105 y = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma p4 : ∀ y : Fin 175, y.val ≤ 140 ∨ pairTest 140 y = true := by decide +kernel

def Single (x y e i : ℕ) := i ∈ I ∧ i ≠ e ∧ (R i ∩ {x,y}).card = 1

lemma pair_ok {x y z e : ℕ} (hz : z ∈ I) (h : pairTest x y = true)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  let A := [x,y]
  let V := opts (mask A) A
  let e' := if e ∈ V then e else 175
  have he' : e' ∈ 175 :: V := by unfold e'; split <;> simp_all
  let U := V.filter (· != e')
  have eq : box U = mask A := beq_iff_eq.mp (List.all_eq_true.mp h e' he')
  have act (i : ℕ) (hi : i ∈ U) : Single x y e i := by
    obtain ⟨hv,hn⟩ := List.mem_filter.mp hi
    have hne : i ≠ e := by
      intro hi
      subst i
      simp [e',hv] at hn
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hv
    obtain ⟨hh,he⟩ := iso_ok (List.mem_filter.mp hu).2
    exact ⟨hh,hne,by simpa [A] using congrArg Finset.card he⟩
  have ht : (box U).testBit z = true :=
    meet_ok hz fun i hi => meet_ok hz fun j hj =>
      cut_ok hz (act i hi).1 (act j hj).1 (hf i (act i hi) j (act j hj))
  rw [eq,mark] at ht
  simpa [A] using ht

lemma pair_core {x y z e : ℕ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x ≠ y) (hle : x/35 ≤ y/35)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  let u := 35-x % 35
  have hrot {i : ℕ} (hi : i ∈ I) : rot u i < 175 := rot_lt (mem_range.mp hi) _
  have hne := (rot_inj u).ne hxy
  have ht : rot u x < rot u y := by unfold rot u at *; omega
  have test : pairTest (rot u x) (rot u y) = true := by
    have hl := hrot hx
    have hm : rot u x % 35 = 0 := by unfold rot u; omega
    have hp : rot u x = 0 ∨ rot u x = 35 ∨ rot u x = 70 ∨ rot u x = 105 ∨ rot u x = 140 := by omega
    let k : Fin 175 := ⟨_,hrot hy⟩
    rcases hp with eq|eq|eq|eq|eq <;> rw [eq] at ht ⊢
    · exact (p0 k).resolve_left ht.not_ge
    · exact (p1 k).resolve_left ht.not_ge
    · exact (p2 k).resolve_left ht.not_ge
    · exact (p3 k).resolve_left ht.not_ge
    · exact (p4 k).resolve_left ht.not_ge
  have lift (i : ℕ) (hi : Single (rot u x) (rot u y) (rot u e) i) :
      ∃ a, rot u a = i ∧ Single x y e a := by
    obtain ⟨hi,he,hc⟩ := hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (show i ∈ I.image (rot u) by rw [I,rot_range]; exact hi)
    have hset : ({x,y} : Finset ℕ).image (rot u) = {rot u x,rot u y} := by simp
    rw [← rotR, ← hset, ← image_inter _ _ (rot_inj u), card_image_of_injective _ (rot_inj u)] at hc
    exact ⟨a,rfl,ha,fun h => he (congrArg _ h),hc⟩
  have h' : rot u z ∈ ({rot u x,rot u y} : Finset ℕ) := by
    apply pair_ok (mem_range.mpr (hrot hz)) test (e:=rot u e)
    intro i hi j hj
    obtain ⟨a,rfl,ha⟩ := lift i hi
    obtain ⟨b,rfl,hb⟩ := lift j hj
    rw [← rotR,← rotR]
    have hf' := hf a ha b hb
    constructor
    · intro hd
      rw [← image_union]
      exact mem_image_of_mem _ (hf'.1 (disjoint_left.mpr fun t ht hs =>
        disjoint_left.mp hd (mem_image_of_mem _ ht) (mem_image_of_mem _ hs)))
    · intro hs
      have im (v : Finset ℕ) (t : ℕ) : rot u t ∈ v.image (rot u) ↔ t ∈ v := by
        simp [mem_image,(rot_inj u).eq_iff]
      have hs' : R a ⊆ R b := fun t ht =>
        (im _ _).mp (hs ((im _ _).mpr ht))
      simp only [im]
      exact hf'.2 hs'
  simpa only [mem_insert,mem_singleton,(rot_inj u).eq_iff] using h'

-- Dual certificates use rotation and the packed-table idea of Jx05.
-- These five columns were obtained by integer elimination for the new patterns.
def traceCol (x : ℕ) := I.filter (fun i => hit x i)
def points (x : ℕ) := (pattern (x/35)).biUnion fun a =>
  let j := (a.1+x % 35) % 35
  ({j,j+35*a.2} : Finset ℕ)

lemma point_eq (x : ℕ) : traceCol x = points x := by
  have lt (t : ℕ) (a : ℕ × ℕ) (ha : a ∈ pattern t) : a.2 < 5 := by
    unfold pattern at ha
    split at ha <;> simp at ha <;> rcases ha with rfl|rfl|rfl <;> decide
  ext i
  rw [traceCol,mem_filter,I,mem_range,points,mem_biUnion]
  simp only [hit,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hi,a,ha,hh⟩
    exact ⟨a,ha,by omega⟩
  · rintro ⟨a,ha,hh⟩
    have := lt _ _ ha
    exact ⟨by omega,a,ha,by omega⟩

lemma move_col (u x : ℕ) : (traceCol x).image (rot u) = traceCol (rot u x) := by
  ext i
  by_cases hi : i ∈ I
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp (show i ∈ I.image (rot u) by rw [I,rot_range];exact hi)
    simp [traceCol,ha,hi,(rot_inj u).eq_iff,rot_hit]
  · have hh : i ∉ (traceCol x).image (rot u) := by
      intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact hi (mem_range.mpr (rot_lt (mem_range.mp (mem_filter.mp hj).1) _))
    simp [hh,show i ∉ traceCol (rot u x) from fun h => hi (mem_filter.mp h).1]

def dataCol : ℕ → ℕ
  | 0 => 0x20000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200001d8000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000760000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200001d800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000075fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5fffffd7fffff5ffffe0
  | 1 => 0x200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000001ffffe3800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000007ffff8e00000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000001ffffe3800000200000080000020000008000001ffffe3800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000007ffff8e00000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000021
  | 2 => 0x200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000001ffffe3800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000007ffff8dffffe380000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000001ffffe3800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000007ffff8e00000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000004800001200000480000120000048000012000021
  | 3 => 0x20f03dc988f2360e80e85d15f0a8a33529ecd325d48c02883a689e0fc92979293dea0bc792c9951857ddc7ff137a6f57608c77c8dfadfc06cc3f2aef3cf157714ae80ca0eb42c3a5d8c9046a36a7980c7137cbcb89b2e5c38b2bac2474af86c87ae9ef7a6b6da136dffb7464dd86b97e36628f9bd3a7628d077a27997032169e238ee7acade671ad3620ee9e77a99ca8453496c99ebac8d9748601e0e23015793a6d9618b61475ee1da12723eaed07a201f3e9934e3c2e2cda07be5bddbf1d0156b0c564dd3747658585f5059b899e739a2e3b38193569b8f02a5b30ed191d8557f9534643cee18fc99060487184f261e630e764a8cb166782ffb796fb31eb7b60a1a72725c40c38021d09e076c98f4767637b1b188a7215eb19f4727ec52a9e90e8a00126a43ac0d39d41e009abe74e9008f6be02602344db3dfc68edd012078c5a6c89c71b61e567bcb3bda41b39681f33e2244638c5f75240e09e8589ccd17f65f74fc0fe7b6dfe865f9e682a56289d149629a57777b34c222659469c614e23322a896e475fade2a833e119a609ec9bf669a4b98f8a47a6ceefc38571cf12199949a7c26ef5e415336d6688ed85a9a7b6839dd5bfcb86699d9bb56096d6ed51dc46948412f3dbbf92562f7631a1dad59f9cb218957645848a2df57dc8784516211cdf84ce88b22985bb6930d46328ff4651a565a43356786c97dba309f8e094e52208a3768476d5b8d4647ce2f2126bff7e136be8142af760287e17240762d7c81c9fa9c93fac21a278dc8de54fa0246b49733225b9a0a4
  | _ => 0x1703216a114d2618b614b8b3681f5059b6476156788e3b6c99eb9d7b8767be5bde2679ce7f953467acadeb2365d212723e6fc7405a2e3b38f9bd399c6b4d8601e0ebb41e856b0c56064d5a9d8a34220ee9e88c055e01f3e99374dd1b8f02a77a2799dea67293a6d964d38f076585856cc3b45d15f0a5e4a4f8c77c8ed0b0e98b2bac13761aea28cd49ea0bc77eb7f01d8c90491d2be17e36629ecd3264b26546cc3f29a8da9e6c87aea0f03dc7523009857ddcbbcf3c580c7137bde9ae623c8d883a689ffc4de57714adf2f2e26da136e0e80e8783f24a6f5760a032839b2e5c37fedd1917f65f8a695ddfade2abbf0e16d85a9a7711a51d3f03f77b34c20cf84671cf121eda0e78412f3e7b6dfe8899651a609ec6665269d5bfcb8c5f752197e7969c614e6fd9a67c26ef619a676903827a82a56288cc8aa4b98f879054cdbb56098589cce274525896e47691e9b36d6688db5bb544f261e6869c9c88a72174e75078edd011a07ccf8c39d925c40c37ac67d2009abe81e316a224463a8cb166008742727ec51d3a4026c89c7243cee19e0bfede076c9aa7a438f6be026d8795a3f2641796fb323d1d9d8a00125808d137bcb3be0487187aded8237b1b1a90eb01b3dfc66906ce67e72c84ce88b1e1b25f47ce2f18b5f2097332258957648a616edba309f849affdc9fa9c6e6829161228b6930d463825397e136be4feb086efe495f57dc88ca3fd12208a3a050abda278dc62f7631e11458651a565da11db760287e37953e6876b5611cdf8690cd595b8d4685c901e0246b4
def coeff (j i : ℕ) : ℤ := ((dataCol j / 2^(26*i) % 67108864 : ℕ) : ℤ) - 33554432
def total (j : ℕ) : ℤ := if j < 3 then (if j = 0 then -18 else 24) else -13897114
def factor (j : ℕ) : ℤ := if j < 3 then 58 else 57573758
def adj (x i : ℕ) := coeff (x/35) (rot (35-x % 35) i)
def certCol (j x : ℕ) : Prop :=
  total j - 2 * (∑ i ∈ points x, coeff j i) = if x = 35*j then factor j else 0
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol;infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma sums : ∀ j : Fin 5, (∑ i ∈ I, coeff j i) = total j := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
lemma cols_ok : ∀ j : Fin 5, ∀ x : Fin 175, certCol j x := by decide +kernel


lemma column {j x : ℕ} (hj : j ∈ I) (hx : x ∈ I) :
    (∑ i ∈ I, adj j i) - 2*(∑ i ∈ traceCol x,adj j i) =
    if x = j then factor (j/35) else 0 := by
  let u := 35-j % 35
  have jj : j < 175 := mem_range.mp hj
  let b : Fin 5 := ⟨j/35,by omega⟩
  have h : (∑ i ∈ I, adj j i) = total (j/35) := by
    have eq := sum_image (s:=I) (f:=coeff (j/35)) (rot_inj u).injOn
    rw [I,rot_range] at eq
    exact eq.symm.trans (sums b)
  rw [h]
  have eq := sum_image (s:=traceCol x) (f:=coeff (j/35)) (rot_inj u).injOn
  rw [move_col,point_eq] at eq
  have h' : certCol (j/35) (rot u x) := cols_ok b ⟨_,rot_lt (mem_range.mp hx) _⟩
  have hu : rot u j = 35*(j/35) := by unfold u rot;omega
  simp only [certCol,← hu,(rot_inj u).eq_iff,eq] at h'
  exact h'

noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ I, w x) - 2 * ∑ x ∈ R i, w x

lemma invert (d : ℕ → ℝ) {j : ℕ} (hj : j ∈ I) :
    (∑ i ∈ I, (adj j i : ℝ) * score d i) = factor (j/35)*d j := by
  have he (i : ℕ) :
      (adj j i : ℝ) * score d i =
        ∑ x ∈ I, ((adj j i : ℝ) - 2 * if hit x i then (adj j i : ℝ) else 0) * d x := by
    rw [score,R,sum_filter]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  have hx (x) (h : x ∈ I) : (∑ i ∈ I, ((adj j i : ℝ) -
      2 * if hit x i then (adj j i : ℝ) else 0) * d x) =
      if j = x then (factor (j/35):ℝ)*d x else 0 := by
    have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2*(∑ i ∈ traceCol x,(adj j i : ℝ)) =
        if x = j then (factor (j/35):ℝ) else 0 := by exact_mod_cast column hj h
    rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
    unfold traceCol at hc
    simp only [hc,ite_mul,zero_mul,eq_comm (a:=x)]
  rw [sum_congr rfl hx,sum_ite_eq,ite_eq_left hj]


abbrev V := Fin 4 → ℤ
def hole (l : Fin 4) := [105,109,115,129].getD l.val 0
def vec (r : ℕ) (l : Fin 4) := adj (hole l) r

-- A base 2^128 digit for each possible erasure. Each of the four
-- integer sums is encoded once and shared across all triples.
def lanes (l : Fin 4) : ℤ :=
  (List.range 175).foldr (fun r t => vec r l + 2^128*t) 0
def steps : ℕ := (2^(128*175)-1)/(2^128-1)
def heads : ℕ := steps * 2^127
def bias : ℤ := ↑(heads + steps)
def pos (r : ℕ) := 128*r+127
def width (r : ℕ) : ℤ := 2^(128*r)
def high (r : ℕ) : ℤ := 2^(pos r)
def upper (r : ℕ) (l : Fin 4) : ℤ := (lanes l + high r)/(2*high r)
def tailD (r : ℕ) (l : Fin 4) : ℤ :=
  lanes l - 2*high r * upper r l - width r * vec r l

def digitOK (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 4, |tailD r l| * 2^90 ≤ width r
instance (r : ℕ) : Decidable (digitOK r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ r : Fin 175, digitOK r := by decide +kernel

def bil (a b : V) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3
def small (a : V) : Prop := ∀ i, |a i| ≤ 2^82
instance (a : V) : Decidable (small a) := by unfold small;infer_instance

def both (a : V) : ℕ :=
  (bias + 2*bil a lanes).toNat &&& (bias - 2*bil a lanes).toNat &&& heads
def signedOK (a : V) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a lanes ∧ 0 ≤ bias - 2*bil a lanes
instance (a : V) : Decidable (signedOK a) := by unfold signedOK;infer_instance


lemma upper_bit {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
    (he : t = y + 2*(2:ℤ)^p*h) (hl : 2^p ≤ y) (hu : y < 2*2^p) :
    t.toNat.testBit p = true := by
  have hmod : ((t.toNat % 2^(p+1) : ℕ) : ℤ) = y := by
    rw [Int.natCast_emod,Int.toNat_of_nonneg ht,Int.natCast_pow,show ((2:ℕ):ℤ)=2 by rfl,pow_succ',
      he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (le_trans (by positivity) hl) hu]
  have lo : 1*2^p ≤ t.toNat % 2^(p+1) := by
    rw [one_mul]
    exact_mod_cast hl.trans_eq hmod.symm
  have hi : t.toNat % 2^(p+1) < (1+1)*2^p := by
    rw [show 1+1=2 by rfl,← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hb := Nat.testBit_mod_two_pow t.toNat (p+1) p
  simpa [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt_le lo hi] using hb.symm

lemma high_eq (r : ℕ) : high r = 2^127*width r := by
  rw [high,pos,pow_add,mul_comm,width]

lemma no_carry {r : ℕ} (h : digitOK r) {a : V} (ha : small a) :
    |2*bil a (tailD r)| ≤ width r := by
  have he (i) : |a i * tailD r i| * 8 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD r i)]
  have hb (i) := abs_le.mp (show |a i*tailD r i| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<8)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,Int.emod_nonneg (width r) (by decide : (8:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]


-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both high bits are set.
-- Only this implication is required for a certificate of independence.
lemma zero_bit {r : ℕ} (hr : r ∈ I) {a : V} (ha : signedOK a)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨_,mem_range.mp hr⟩
  have eq : bil a lanes = bil a (tailD r) + 2*high r*bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2*high r*bil a (upper r) + width r*bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD r))
      (h:=bias/(2*high r)+2*bil a (upper r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD r))
      (h:=bias/(2*high r)-2*bil a (upper r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


-- Four-dimensional alternating form. The three groups of rows give
-- three vectors. Test their normal on every possible omitted row.
def minor (a b c : V) (i j k : Fin 4) : ℤ :=
  a i*(b j*c k - b k*c j) - a j*(b i*c k - b k*c i) + a k*(b i*c j - b j*c i)
def normal (a b c : V) : V :=
  ![minor a b c 1 2 3, -minor a b c 0 2 3, minor a b c 0 1 3, -minor a b c 0 1 2]
def bundle (i : ℕ) (u : Bool) : Finset ℕ := if u then {i,i % 35} else {i}
def bv (i : ℕ) (u : Bool) : V := if u then vec i + vec (i % 35) else vec i
def token (i : ℕ) (u : Bool) : ℕ := if u then 2^pos i ||| 2^pos (i % 35) else 2^pos i
def lineOK (a : V) (z : ℕ) := decide (signedOK a) && ((both a ||| z) == z)
def choices (i : ℕ) := if i < 35 then [false] else [false,true]
def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w)
def later (i j : ℕ) : Bool := decide (i % 35 < j % 35) && ((rb i &&& rb j) != 0)
def rootTest (i : ℕ) : Bool :=
  let a := (List.range 175).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck i j k

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block0 : ∀ z : Fin 3, rootTest (0+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block1 : ∀ z : Fin 4, rootTest (3+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block2 : ∀ z : Fin 6, rootTest (7+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block3 : ∀ z : Fin 22, rootTest (13+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block4 : ∀ z : Fin 70, rootTest (35+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block5 : ∀ z : Fin 6, rootTest (105+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block6 : ∀ z : Fin 9, rootTest (111+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block7 : ∀ z : Fin 20, rootTest (120+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block8 : ∀ z : Fin 6, rootTest (140+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block9 : ∀ z : Fin 9, rootTest (146+z.val) = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
lemma block10 : ∀ z : Fin 20, rootTest (155+z.val) = true := by decide +kernel

lemma pass {i : ℕ} (hi : i ∈ I) : rootTest i = true := by
  have : i < 175 := mem_range.mp hi
  by_cases lt0 : i < 3
  · have h : rootTest (0 + (i-0)) = true := block0 ⟨i-0,by omega⟩; rwa [show 0 + (i-0) = i by omega] at h
  by_cases lt1 : i < 7
  · have h : rootTest (3 + (i-3)) = true := block1 ⟨i-3,by omega⟩; rwa [show 3 + (i-3) = i by omega] at h
  by_cases lt2 : i < 13
  · have h : rootTest (7 + (i-7)) = true := block2 ⟨i-7,by omega⟩; rwa [show 7 + (i-7) = i by omega] at h
  by_cases lt3 : i < 35
  · have h : rootTest (13 + (i-13)) = true := block3 ⟨i-13,by omega⟩; rwa [show 13 + (i-13) = i by omega] at h
  by_cases lt4 : i < 105
  · have h : rootTest (35 + (i-35)) = true := block4 ⟨i-35,by omega⟩; rwa [show 35 + (i-35) = i by omega] at h
  by_cases lt5 : i < 111
  · have h : rootTest (105 + (i-105)) = true := block5 ⟨i-105,by omega⟩; rwa [show 105 + (i-105) = i by omega] at h
  by_cases lt6 : i < 120
  · have h : rootTest (111 + (i-111)) = true := block6 ⟨i-111,by omega⟩; rwa [show 111 + (i-111) = i by omega] at h
  by_cases lt7 : i < 140
  · have h : rootTest (120 + (i-120)) = true := block7 ⟨i-120,by omega⟩; rwa [show 120 + (i-120) = i by omega] at h
  by_cases lt8 : i < 146
  · have h : rootTest (140 + (i-140)) = true := block8 ⟨i-140,by omega⟩; rwa [show 140 + (i-140) = i by omega] at h
  by_cases lt9 : i < 155
  · have h : rootTest (146 + (i-146)) = true := block9 ⟨i-146,by omega⟩; rwa [show 146 + (i-146) = i by omega] at h
  have h : rootTest (155 + (i-155)) = true := block10 ⟨i-155,by omega⟩; rwa [show 155 + (i-155) = i by omega] at h

lemma token_ok {i r : ℕ} {u : Bool} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  cases u <;> simp only [token,bundle,Nat.testBit_two_pow,Nat.testBit_or,inj.eq_iff,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Bool.or_eq_true,mem_insert,mem_singleton] <;> omega

lemma later_ok {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hs : i % 35 < j % 35) (hm : ¬ Disjoint (R i) (R j)) : later i j = true := by
  obtain ⟨x,hi',hj'⟩ := not_disjoint_iff.mp hm
  have he : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hi',hj'⟩
  have hn : rb i &&& rb j ≠ 0 := by intro h; simp [h] at he
  simp [later,hs,hn]

lemma choice {i : ℕ} {u : Bool} (hu : u = true → 35 ≤ i) : u ∈ choices i := by
  unfold choices
  split <;> cases u <;> simp_all
  omega


def vol (a b c d : V) : ℤ := bil (normal a b c) d

lemma nonsing {i j k r : ℕ} {u v w : Bool} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i % 35 < j % 35) (jk : j % 35 < k % 35)
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : u = true → 35 ≤ i) (hv : v = true → 35 ≤ j) (hw : w = true → 35 ≤ k)
    (hr : r ∈ I) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    vol (bv i u) (bv j v) (bv k w) (vec r) ≠ 0 := by
  have p1 := later_ok hi hj ij p
  have p2 := later_ok hi hk (ij.trans jk) q
  have p3 := later_ok hj hk jk s
  have h : tcheck i j k = true := by
    have ha := pass hi
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (choice hu)) v
    (choice hv)) w (choice hw)
  simp only [lineOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro he
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,token_ok,true_or] at t
  exact ho (by simpa only [mem_union] using (Iff.of_eq t).mp trivial)

set_option maxHeartbeats 1200000 in
lemma cyclic (a b c d : V) : vol b c d a = -vol a b c d := by
  simp [vol,bil,normal,minor]
  ring

set_option maxHeartbeats 1500000 in
lemma nulls (a b c : V) : vol a b c a = 0 ∧ vol a b c b = 0 ∧ vol a b c c = 0 := by
  simp [vol,bil,normal,minor]
  exact ⟨by ring,by ring,by ring⟩


def equation (a b c d : V) (x y z t : ℝ) : Prop :=
  ∀ l, (a l : ℝ)*x + b l*y + c l*z + d l*t = 0

lemma last_zero {a b c d : V} {x y z t : ℝ} (h : vol a b c d ≠ 0)
    (he : equation a b c d x y z t) : t = 0 := by
  have ht : (vol a b c a : ℝ)*x + vol a b c b*y + vol a b c c*z + vol a b c d*t = 0 := by
    unfold vol bil
    push_cast
    linear_combination ((normal a b c 0:ℤ):ℝ)*he 0 + ((normal a b c 1:ℤ):ℝ)*he 1 +
      ((normal a b c 2:ℤ):ℝ)*he 2 + ((normal a b c 3:ℤ):ℝ)*he 3
  obtain ⟨p,q,s⟩ := nulls a b c
  rw [p,q,s] at ht
  simp only [Int.cast_zero,zero_mul,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast h)

lemma spin {a b c d : V} {x y z t : ℝ} (h : vol a b c d ≠ 0) (he : equation a b c d x y z t) :
    vol b c d a ≠ 0 ∧ equation b c d a y z t x := by
  refine ⟨by rwa [cyclic,neg_ne_zero],fun l => ?_⟩
  linarith only [he l]

lemma independent {a b c d : V} {x y z t : ℝ} (h : vol a b c d ≠ 0)
    (he : equation a b c d x y z t) : x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  obtain ⟨h1,e1⟩ := spin h he
  obtain ⟨h2,e2⟩ := spin h1 e1
  obtain ⟨h3,e3⟩ := spin h2 e2
  exact ⟨last_zero h1 e1,last_zero h2 e2,last_zero h3 e3,last_zero h he⟩


-- The three parent indices of a point have consecutive residues mod 7.
-- The disjoint translate by three (as in Jx05) bounds clique size.
def label (i : ℕ) := i % 35
def parents (x : ℕ) := (points x).image label
def touch (i j : ℕ) := ¬ Disjoint (R i) (R j)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
lemma three_labels : ∀ x : Fin 175, (parents x).card = 3 := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
lemma seven : ∀ a b : Fin 35, rb a &&& rb b ≠ 0 →
    (a.val % 7 = b.val % 7 → a = b) ∧ (a.val+3) % 7 ≠ b.val % 7 := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
lemma brothers : ∀ a : Fin 35, ∀ b c : Fin 4,
    rb (a.val+35*(b.val+1)) &&& rb (a.val+35*(c.val+1)) ≠ 0 → b = c := by decide +kernel

lemma touched {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j) :
    rb i &&& rb j ≠ 0 := by
  intro e
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have ht : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hx,hy⟩
  simp [e] at ht

lemma sibling {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j)
    (hs : label i = label j) (bi : 35 ≤ i) (bj : 35 ≤ j) : i = j := by
  have ii : i < 175 := mem_range.mp hi
  have jj : j < 175 := mem_range.mp hj
  unfold label at hs
  have hh := brothers ⟨i % 35,by omega⟩ ⟨i/35-1,by omega⟩ ⟨j/35-1,by omega⟩
  dsimp only at hh
  rw [show i % 35+35*(i/35-1+1)=i by omega,show i % 35+35*(j/35-1+1)=j by omega] at hh
  have := congrArg Fin.val (hh (touched hi hj h))
  simp only at this
  omega

lemma parent_in (i : ℕ) : label i ∈ I := mem_range.mpr (by unfold label;omega)

lemma meeting {i j : ℕ} (h : touch i j) :
    (label i % 7 = label j % 7 → label i = label j) ∧ (label i+3) % 7 ≠ label j % 7 := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have h' := touched (parent_in i) (parent_in j) (not_disjoint_iff.mpr ⟨x,par hx,par hy⟩)
  obtain ⟨hh,hk⟩ := seven ⟨label i,Nat.mod_lt i (by decide)⟩ ⟨label j,Nat.mod_lt j (by decide)⟩ h'
  exact ⟨fun e => congrArg Fin.val (hh e),hk⟩


structure Family (A : Finset ℕ) : Prop where
  rows : A ⊆ I
  hits : ∀ i ∈ A, ∀ j ∈ A, touch i j
  sep : Set.InjOn label (A : Set ℕ)

lemma Family.bound {A : Finset ℕ} (h : Family A) : A.card ≤ 3 := by
  let f := fun i => label i % 7
  let g := fun i => (label i+3) % 7
  have hf : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj e
    exact h.sep hi hj ((meeting (h.hits i hi j hj)).1 e)
  have hg : Set.InjOn g (A : Set ℕ) := by
    intro i hi j hj e
    apply hf hi hj
    unfold f
    unfold g at e
    omega
  have hd : Disjoint (A.image f) (A.image g) := by
    apply disjoint_left.mpr
    intro z hz hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,he⟩ := mem_image.mp hx
    exact (meeting (h.hits j hj i hi)).2 he
  have sub : A.image f ∪ A.image g ⊆ range 7 := by
    apply union_subset
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn hf,card_image_of_injOn hg,card_range] at hh
  omega

lemma Family.point {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ x ∈ I, ∀ i ∈ A, x ∈ R i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z|o|t
  · rw [card_eq_zero.mp z]
    exact ⟨0,by decide,by simp⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x,(mem.mp hx).1,by simpa [hi]⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp t
  obtain ⟨x,hi,hj⟩ := not_disjoint_iff.mp (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x,(mem.mp hi).1,by simp [he,hi,hj]⟩

lemma Family.extend {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ j ∉ A, Family (insert j A) := by
  obtain ⟨x,hx,ha⟩ := h.point hc
  have bad : ¬ parents x ⊆ A.image label := by
    intro hs
    have e : (parents x).card = 3 := three_labels ⟨_,mem_range.mp hx⟩
    exact (not_le.mpr hc) (e ▸ (card_le_card hs).trans card_image_le)
  obtain ⟨j,hj,hout⟩ := not_subset.mp bad
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  rw [← point_eq,traceCol] at hr
  have hm : x ∈ R (label r) := par (mem.mpr ⟨hx,(mem_filter.mp hr).2⟩)
  have he : label (label r) = label r := Nat.mod_mod ..
  have hh (i : ℕ) (hi : i ∈ insert (label r) A) : x ∈ R i := by
    rcases mem_insert.mp hi with rfl|h
    · exact hm
    · exact ha i h
  have hn (i) (hi : i ∈ A) (eq : label i = label r) : False :=
    hout (mem_image.mpr ⟨i,hi,eq⟩)
  refine ⟨label r,fun h => hn _ h he,insert_subset (parent_in r) h.rows,
    fun i hi j hj => not_disjoint_iff.mpr ⟨x,hh _ hi,hh _ hj⟩,?_⟩
  intro i hi j hj heq
  rcases mem_insert.mp hi with rfl|ha <;> rcases mem_insert.mp hj with rfl|hb
  · rfl
  · exact (hn _ hb (heq.symm.trans he)).elim
  · exact (hn _ ha (heq.trans he)).elim
  · exact h.sep ha hb heq

lemma Family.fill {A : Finset ℕ} (h : Family A) :
    ∃ W, A ⊆ W ∧ Family W ∧ W.card = 3 := by
  generalize he : 3-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases h.bound.eq_or_lt with hh|hh
    · exact ⟨A,Subset.rfl,h,hh⟩
    obtain ⟨j,hj,hf⟩ := h.extend hh
    obtain ⟨W,ha,hw,h3⟩ := ih (3-(insert j A).card)
      (by rw [card_insert_of_notMem hj];omega) hf rfl
    exact ⟨W,(subset_insert ..).trans ha,hw,h3⟩


lemma Family.triangle {W : Finset ℕ} (h : Family W) (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, label i < label j ∧ label j < label k ∧ W = {i,j,k} := by
  let B := W.image label
  have hb : B.card = 3 := (card_image_of_injOn h.sep).trans hc
  let f := B.orderEmbOfFin hb
  obtain ⟨i,hi,ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k,hk,ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : label i < label j := by rw [ei,ej];exact f.strictMono (by decide)
  have jk : label j < label k := by rw [ej,ek];exact f.strictMono (by decide)
  refine ⟨i,hi,j,hj,k,hk,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,hi,hj,hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc,(card_eq_three.mpr ⟨i,j,k,h1,h2,h3,rfl⟩)]

def reps (A : Finset ℕ) := A.filter fun i =>
  35 ≤ i ∨ ¬ ∃ j ∈ A, 35 ≤ j ∧ label j = label i

lemma rep_fam {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) :
    Family (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub,fun i hi j hj => pairs i (h hi) j (h hj),?_⟩
  intro i hi j hj eq
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  by_cases li : 35 ≤ i
  · exact sibling (sub ai) (sub aj) (pairs i ai j aj) eq li
      (bj.resolve_right fun hn => hn ⟨i,ai,li,eq⟩)
  by_cases lj : 35 ≤ j
  · exact (bi.resolve_left li ⟨j,aj,lj,eq.symm⟩).elim
  unfold label at eq
  omega

def paired (A : Finset ℕ) (i : ℕ) := decide (i ∈ A ∧ 35 ≤ i ∧ label i ∈ A)

lemma cover {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  by_cases h : r ∈ reps A
  · exact ⟨r,h,by unfold bundle;split <;> simp⟩
  have bad : ¬ (35 ≤ r ∨ ¬ ∃ j ∈ A, 35 ≤ j ∧ label j = label r) :=
    fun e => h (mem_filter.mpr ⟨hr,e⟩)
  push Not at bad
  obtain ⟨lt,j,hj,lj,eq⟩ := bad
  rw [show label r = r by exact Nat.mod_eq_of_lt lt] at eq
  have hp : paired A j = true := decide_eq_true ⟨hj,lj,eq.symm ▸ hr⟩
  exact ⟨j,mem_filter.mpr ⟨hj,.inl lj⟩,by simp [bundle,hp,← eq,label]⟩


noncomputable section
open scoped Classical
def live (m : ℕ → ℝ) := I.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) := I.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) := 2 * ∑ x ∈ B, m x = ∑ x ∈ I, m x
def active (e : ℕ) (d : ℕ → ℝ) := (I.erase e).filter fun i => score d i ≠ 0

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ I, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ active e d, Half m (R i)

lemma inside (i) : R i ⊆ I := filter_subset _ _
lemma act_in (e d) : active e d ⊆ I := (filter_subset ..).trans (erase_subset ..)
lemma pos_in (m) : live m ⊆ I := filter_subset _ _
lemma supp_in (d) : diff d ⊆ I := filter_subset _ _

variable {e : ℕ} {m d : ℕ → ℝ}

lemma vanish (h : Scene e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ I)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz,out⟩))

lemma full (h : Scene e m d) {A B : Finset ℕ} (ha : A ⊆ I) (hb : B ⊆ I)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith

lemma bind (h : Scene e m d) {i j : ℕ}
    (hi : Half m (R i)) (hj : Half m (R j)) {x} (hx : x ∈ live m) :
    fits x (R i) (R j) := by
  refine ⟨fun hd => full h (inside i) (inside j) hi hj hd hx,?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (inside j) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

lemma tied (h : Scene e m d) {i : ℕ} (hi : Half m (R i)) (hp : Half m (R (label i))) :
    score d (label i) = score d i := by
  have sub : R i ⊆ R (label i) := fun _ hx => par hx
  have eq : (∑ x ∈ R i,d x) = ∑ x ∈ R (label i),d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨inside _ hx,hh⟩)
    exact hn (((bind h hi hp hl).2 sub).resolve_left (not_not.mpr hx))
  rw [score,score,eq]
end


lemma bsize (i u) : (bundle i u).card ≤ 2 := by
  cases u
  · simp [bundle]
  · exact (card_insert_le ..).trans (by simp)

lemma bsub {i} (hi : i ∈ I) (u) : bundle i u ⊆ I := by
  cases u <;> simp [bundle,insert_subset_iff,hi,show i % 35 ∈ I from parent_in i]

lemma bgroup {i u r} (hr : r ∈ bundle i u) : label r = label i := by
  unfold bundle at hr
  split at hr
  · rcases mem_insert.mp hr with rfl|h
    · rfl
    · rw [mem_singleton.mp h];exact Nat.mod_mod ..
  · rw [mem_singleton.mp hr]

lemma bdisj {i j} (h : label i < label j) (u v) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h.ne ((bgroup ha).symm.trans (bgroup hb))

lemma bweight {i u} (hu : u = true → 35 ≤ i) (l) :
    ∑ r ∈ bundle i u, (vec r l : ℝ) = (bv i u l : ℝ) := by
  cases u
  · simp [bundle,bv]
  · have := hu rfl
    have ne : i ≠ i % 35 := by omega
    simp [bundle,bv,ne]

noncomputable section
variable {d m : ℕ → ℝ} {e : ℕ}

lemma bconst (h : Scene e m d) {i r} (hr : r ∈ bundle i (paired (active e d) i)) :
    score d r = score d i := by
  unfold bundle at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    exact tied h (h.bal i hi) (h.bal _ hl)
  · rw [mem_singleton.mp hr]

lemma bsum (h : Scene e m d) (i l) :
    ∑ r ∈ bundle i (paired (active e d) i), ((vec r l : ℝ)*score d r) =
    (bv i (paired (active e d) i) l : ℝ)*score d i := by
  rw [← bweight (fun hp => (of_decide_eq_true hp).2.1),sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma outside {U : Finset ℕ} (hU : U.card ≤ 6) (he : e ∈ I) :
    ∃ r ∈ I, r ∉ U ∧ ∀ j ∈ I, j ∉ U → j ≠ r → j ≠ e := by
  by_cases h : e ∈ U
  · have hs : ¬ I ⊆ U := by intro he;have := card_le_card he;rw [I,card_range] at this;omega
    obtain ⟨r,hr,hn⟩ := not_subset.mp hs
    exact ⟨r,hr,hn,fun _ _ hj _ he => hj (he.symm ▸ h)⟩
  exact ⟨e,he,h,fun _ _ _ hn => hn⟩

lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ I, d x = 0 := by
  intro x hx
  have eq := invert d hx
  rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero])] at eq
  have hn : (factor (x/35) : ℝ) ≠ 0 := by unfold factor;split <;> norm_num
  exact (mul_eq_zero.mp eq.symm).resolve_left hn

end


noncomputable section
-- Choose one child per active parent. Equal readings on a nested pair
-- can be grouped, following the packet strategy of J05.Recovery.
lemma recover_clique {e : ℕ} {d m : ℕ → ℝ} (he : e ∈ I) (h : Scene e m d)
    (hd : ∀ l, d (hole l) = 0)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) :
    ∀ x ∈ I, d x = 0 := by
  obtain ⟨W,hW,fam,h3⟩ := (rep_fam (act_in e d) pairs).fill
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := fam.triangle h3
  let b := paired (active e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z
  have sub : U ⊆ I := union_subset (union_subset (bsub (fam.rows hi) _) (bsub (fam.rows hj) _))
    (bsub (fam.rows hk) _)
  have cov : active e d ⊆ U := by
    intro r hr
    obtain ⟨v,hv,ha⟩ := cover hr
    have hv' := hW hv
    rw [eq] at hv'
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ ha)
    · exact mem_union_left _ (mem_union_right _ ha)
    · exact mem_union_right _ ha
  have size : U.card ≤ 6 := by
    exact (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (bsize ..) (bsize ..))) (bsize ..))
  obtain ⟨r,hr,out,only⟩ := outside size he
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hne : a ≠ r) : score d a = 0 :=
    by_contra fun hz => hu (cov (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hu hne,ha⟩,hz⟩))
  have hb (t) (ht : b t = true) : 35 ≤ t := (of_decide_eq_true ht).2.1
  have rk := nonsing (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk) (hb i) (hb j) (hb k) hr out
  have zero : equation (bv i (b i)) (bv j (b j)) (bv k (b k)) (vec r)
      (score d i) (score d j) (score d k) (score d r) := by
    intro l
    have hl : hole l ∈ I := (by decide +kernel : ∀ z : Fin 4, hole z ∈ I) l
    have ht : ∑ a ∈ insert r U, (vec a l : ℝ)*score d a = 0 := by
      rw [sum_subset (insert_subset hr sub) (by
        intro a ha hn
        rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e => hn (mem_insert.mpr (.inl e))),
          mul_zero])]
      unfold vec
      rw [invert d hl,hd,mul_zero]
    have xy : Disjoint X Y := bdisj ij _ _
    have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr
      ⟨bdisj (ij.trans jk) _ _,bdisj jk _ _⟩
    rw [sum_insert out,sum_union yz,sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bsum h,bsum h,bsum h] at ht
    rw [add_comm]
    exact ht
  obtain ⟨a1,a2,a3,a4⟩ := independent rk zero
  apply from_zero
  intro a ha
  by_cases hq : a ∈ U
  · rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hf|hf
      · exact (bconst h hf).trans a1
      · exact (bconst h hf).trans a2
    · exact (bconst h hu).trans a3
  rcases eq_or_ne a r with rfl|ne
  · exact a4
  exact off a ha hq ne

end


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma vacancy : ∀ q : Fin 18, ∃ a b : Fin 5, a ≠ b ∧
    Disjoint (rows (36+a.val)).toFinset (twoRows q).toFinset ∧
    Disjoint (rows (36+b.val)).toFinset (twoRows q).toFinset := by decide +kernel

lemma away {p q : ℕ} (hp : p < 35) (hq : q < 35) (e : ℕ) :
    ∃ r ∈ I, r ≠ e ∧ Disjoint (R r) (R p ∪ R q) := by
  obtain ⟨u,l,hl,hS⟩ := across hp hq
  obtain ⟨a,b,hn,ha,hb⟩ := vacancy ⟨l,hl⟩
  have lift (z : Fin 5) (hz : Disjoint (rows (36+z.val)).toFinset (twoRows l).toFinset)
      (he : 36+z.val ≠ rot u e) :
      ∃ r ∈ I, r ≠ e ∧ Disjoint (R r) (R p ∪ R q) := by
    have hv : 36+z.val ∈ I := mem_range.mpr (by omega)
    obtain ⟨r,hr,eq⟩ := mem_image.mp (show 36+z.val ∈ I.image (rot u) by
      rw [I,rot_range]; exact hv)
    rw [tab hv,← eq,← rotR,← hS] at hz
    refine ⟨r,hr,fun h => he (eq.symm.trans (congrArg _ h)),disjoint_left.mpr ?_⟩
    exact fun x hx hy => disjoint_left.mp hz (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  by_cases h : 36+a.val = rot u e
  · exact lift b hb (by omega)
  exact lift a ha h

noncomputable section
variable {e p q : ℕ} {m d : ℕ → ℝ}

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ I, m x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size;omega)
  exact sum_pos' (s:=I) (f:=m) h.nn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene e m d) (hp : p < 35) (hq : q < 35)
    (hs : live m ⊆ R p ∪ R q) : (∑ x ∈ I, d x) = 0 := by
  obtain ⟨r,hr,hne,hd⟩ := away hp hq e
  have dz : ∑ x ∈ R r,d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside r hx,hn⟩)))
  have mz : ∑ x ∈ R r,m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside r hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside r hx,hn⟩))
  by_contra hn
  have hh := h.bal r (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hr⟩,by simpa [score,dz] using hn⟩)
  rw [Half,mz,mul_zero] at hh
  exact (mass_pos h).ne hh

end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ I) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx,hc (mem_filter.mpr ⟨hb hx,hn⟩)⟩)

lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ I) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx];simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d),hx,sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene e m d) (hz : (∑ x ∈ I,d x) = 0) {i} (hi : i ∈ I)
    (hne : i ≠ e) (hc : (R i ∩ diff d).card = 1) : Half m (R i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,?_⟩
  have hn := one_nonzero (inside i) hc
  simp [score,hz,hn]

lemma pair_bad (h : Scene e m d) (hz : (∑ x ∈ I,d x) = 0)
    {x y : ℕ} (hxy : diff d = {x,y}) (ne : x ≠ y) (lt : x/35 ≤ y/35) : False := by
  have hsub : live m ⊆ diff d := by
    have hx : x ∈ I := supp_in d (by simp [hxy])
    have hy : y ∈ I := supp_in d (by simp [hxy])
    intro z hpos
    rw [hxy]
    apply pair_core (e:=e) hx hy (pos_in m hpos) ne lt
    have one (i) (hi : Single x y e i) : Half m (R i) :=
      iso_bal h hz hi.1 hi.2.1 (by rw [hxy];exact hi.2.2)
    exact fun i hi j hj => bind h (one i hi) (one j hj) hpos
  have le := h.size.trans (card_le_card hsub)
  rw [hxy,card_pair ne] at le
  omega

lemma many (h : Scene e m d) (hz : (∑ x ∈ I,d x) = 0) (ex : (diff d).Nonempty) :
    3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : I ⊆ I)
      (by rw [inter_eq_right.mpr (supp_in d),one]) hz
  by_contra lt
  obtain ⟨x,y,hn,hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  rcases le_total (x/35) (y/35) with hle|hle
  · exact pair_bad h hz hxy hn hle
  · rw [pair_comm] at hxy
    exact pair_bad h hz hxy (Ne.symm hn) hle

end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

def light (m d : ℕ → ℝ) := (diff d).filter fun x => ¬ Half m {x}

lemma bright_unique (h : Scene e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ I := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ I := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene e m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx,e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy,e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene e m d) (hz : (∑ x ∈ I,d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (he : R i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  have hr : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ B by rw [he];simp)).1
  have hh : R i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr,hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh,card_singleton])
  have hsum : ∑ y ∈ R i ∩ B,m y = ∑ y ∈ R i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside i hy,hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum,he] at bal
  exact hl bal

lemma no_bright (h : Scene e m d) (hz : (∑ x ∈ I,d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (hne : i ≠ e) (one : (R i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ R i) : False := by
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hd,fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq,one])
  have sub := full h (inside i) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ R i := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr|hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega
end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

lemma restrict_bal (h : Scene e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : Half m (R i)) : Half m (R i ∩ B) := by
  have eq : ∑ y ∈ R i ∩ B,m y = ∑ y ∈ R i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside i hy,hpos⟩)⟩)
  rw [Half,eq];exact hi

-- Two disjoint half-mass rows exhaust the positive support. Within
-- their parent union a vacant cut forces the total difference to vanish.
-- The light-support obstruction then leaves only the two-point case.
lemma recover_bucket (h : Scene e m d) (hp : p < 35) (hq : q < 35)
    (hs : live m ⊆ R p ∪ R q) : ∀ x ∈ I,d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hp hq hs
  have hc := many h hz ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i,hi,ie,j,hj,je,oi,oj,ds⟩ :=
    clash (A:=light m d) hp hq ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy,fun u => ?_⟩
    by_cases iy : y ∈ R i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy,sub hy⟩) (mem_inter.mpr ⟨jy,sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside i)) (inter_subset_left.trans (inside j))
    (restrict_bal h hs (iso_bal h hz hi ie oi)) (restrict_bal h hs (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro z hz
    rcases mem_union.mp (hh (h.incl hz)) with hi|hj
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi).1,hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj).1,hz⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

lemma recover (he : e ∈ I) (h : Scene e m d) (hd : ∀ l, d (hole l) = 0) :
    ∀ x ∈ I,d x = 0 := by
  by_cases hs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j
  · exact recover_clique he h hd hs
  push Not at hs
  obtain ⟨i,hi,j,hj,hno⟩ := hs
  have sub := full h (inside i) (inside j) (h.bal i hi) (h.bal j hj) (not_not.mp hno)
  exact recover_bucket h (Nat.mod_lt i (by decide : 0 < 35)) (Nat.mod_lt j (by decide : 0 < 35))
    (sub.trans (union_subset_union (fun _ hx => par hx) (fun _ hx => par hx)))
end


def removed : Finset ℕ := {105,109,115,129}
def keep := I \ removed
def swapOut : ℕ ≃ ℕ :=
  (Equiv.swap 105 171).trans ((Equiv.swap 109 172).trans
    ((Equiv.swap 115 173).trans (Equiv.swap 129 174)))
def codeRow (i : ℕ) := (R i ∩ keep).image swapOut
def tagRow (i : ℕ) := mask ((rows i).filter fun z => decide (z ∉ removed))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
lemma tags : (I.image tagRow).card = I.card := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
lemma exchange : keep.image swapOut = range 171 := by decide +kernel

lemma omitted : ∀ l, hole l ∉ keep := by decide +kernel
lemma rem_in : keep ⊆ I := sdiff_subset
lemma enc {x : ℕ} (hx : x ∈ keep) : swapOut x ∈ range 171 := by
  rw [← exchange]; exact mem_image_of_mem _ hx

lemma tag_mem {i x : ℕ} (hi : i ∈ I) :
    (tagRow i).testBit x = true ↔ x ∈ R i ∩ keep := by
  have ht : x ∈ rows i ↔ x ∈ R i := by rw [← tab hi,List.mem_toFinset]
  rw [tagRow,mark,List.mem_filter,ht,decide_eq_true_eq,mem_inter,keep,mem_sdiff]
  exact ⟨fun h => ⟨h.1,inside i h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

lemma distinct : Set.InjOn codeRow (I : Set ℕ) := by
  intro i hi j hj he
  have ht : R i ∩ keep = R j ∩ keep := image_injective swapOut.injective he
  apply injOn_of_card_image_eq tags hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [tag_mem hi,tag_mem hj,ht]

lemma codeRow_mem (i) : codeRow i ∈ (range 171).powerset := by
  rw [mem_powerset,← exchange]
  exact image_subset_image inter_subset_right


noncomputable section
def pull (w : ℕ → ℝ) (x : ℕ) := if x ∈ keep then w (swapOut x) else 0

lemma pull_nn {w : ℕ → ℝ} (hw : ∀ x ∈ range 171, 0 ≤ w x) (x) : 0 ≤ pull w x := by
  unfold pull
  split
  · next hx => exact hw _ (enc hx)
  · exact le_rfl

lemma pull_card (w : ℕ → ℝ) :
    ((range 171).filter (fun x => 0 < w x)).card ≤ (live (pull w)).card := by
  rw [← exchange,filter_image,card_image_of_injective _ swapOut.injective]
  apply card_le_card
  intro x hx
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨rem_in hx,by simpa [pull,hx]⟩

lemma pull_score (w : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ range 171, if x ∈ codeRow i then -w x else w x) = score (pull w) i := by
  have e (x : ℕ) : (if x ∈ codeRow i then -w x else w x) =
      w x - 2*(if x ∈ codeRow i then w x else 0) := by split <;> ring
  simp_rw [e]
  have hs := mem_powerset.mp (codeRow_mem i)
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr hs,← exchange,
    codeRow,sum_image swapOut.injective.injOn,sum_image swapOut.injective.injOn]
  unfold score pull
  rw [sum_ite_mem,sum_ite_mem,inter_eq_right.mpr rem_in]

lemma make_scene {w v : ℕ → ℝ} {e}
    (hw : ∀ x ∈ I, 0 ≤ w x) (hv : ∀ x ∈ I, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2) :
    Scene e (w+v) (w-v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a|a <;> linarith [hw x hx,hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ne)
    simp only [score,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at eq hn ⊢
    rcases eq with eq|eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]
end

end Puncture

open Puncture Finset in
theorem Conjectures.TriangleLogSaving.Je01 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
  robust D H) := by
  classical
  intro good sq robust D
  refine ⟨I.image codeRow,image_subset_iff.mpr (fun i _ => codeRow_mem i),?_,?_⟩
  · rw [card_image_of_injOn distinct,I,card_range]
  intro E hE w v hw hv hs a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have eq (i) (hi : i ∈ I) (hne : i ≠ e) : score (pull w) i ^ 2 = score (pull v) i ^ 2 := by
    rw [← pull_score,← pull_score]
    exact hs _ (mem_erase.mpr ⟨fun h => hne (distinct hi he h),mem_image_of_mem _ hi⟩)
  have hm := make_scene (fun x _ => pull_nn hw.1 x) (fun x _ => pull_nn hv.1 x)
    (hw.2.trans (pull_card w)) eq
  have hd (l) : (pull w - pull v) (hole l) = 0 := by simp [pull,omitted l]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (show a ∈ keep.image swapOut by rw [exchange];exact ha)
  have hz := recover he hm hd x (rem_in hx)
  simpa [pull,hx,sub_eq_zero] using hz
