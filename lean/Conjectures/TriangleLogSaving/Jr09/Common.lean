import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified community proofs
   Conjectures.TriangleLogSaving.Jr06 (the C28 recovery argument) and
   Conjectures.TriangleLogSaving.Je01 (the integer and support lemmas).
   This construction uses 27 parents. It indexes both frames in the
   same order, with just one incidence removed in the second frame.
   The tables, inverse data, null vectors and pair hints are for Jr09. -/

namespace JR9
namespace Puncture
open Finset

def I := range 175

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

abbrev V := Fin 4 → ℤ

def steps : ℕ := (2^(128*175)-1)/(2^128-1)
def heads : ℕ := steps * 2^127
def bias : ℤ := ↑(heads + steps)
def pos (r : ℕ) := 128*r+127
def width (r : ℕ) : ℤ := 2^(128*r)
def high (r : ℕ) : ℤ := 2^(pos r)

def bil (a b : V) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3
def small (a : V) : Prop := ∀ i, |a i| ≤ 2^82
instance (a : V) : Decidable (small a) := by unfold small;infer_instance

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

def minor (a b c : V) (i j k : Fin 4) : ℤ :=
  a i*(b j*c k - b k*c j) - a j*(b i*c k - b k*c i) + a k*(b i*c j - b j*c i)
def normal (a b c : V) : V :=
  ![minor a b c 1 2 3, -minor a b c 0 2 3, minor a b c 0 1 3, -minor a b c 0 1 2]

def vol (a b c d : V) : ℤ := bil (normal a b c) d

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

end Puncture
end JR9

namespace Replacement
open Finset
open scoped Classical
noncomputable section
def good (D : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def sq (D U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

def robust (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i

variable {D S A B : Finset ℕ} {H J : Finset (Finset ℕ)}

def separates (D : Finset ℕ) (J : Finset (Finset ℕ)) (B : Finset ℕ) :=
  ∀ E ∈ J, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ J.erase E, sq D U w = sq D U v) →
    (∃ i ∈ D, w i ≠ v i) → sq D B w ≠ sq D B v

theorem replace_iff (hr : robust D H) (ha : A ∈ H) (hn : B ∉ H.erase A) :
    robust D (insert B (H.erase A)) ↔ separates D (H.erase A) B := by
  constructor
  · intro h E he w v hw hv ht hx hb
    obtain ⟨i, hi, ne⟩ := hx
    apply ne
    apply h E (mem_insert_of_mem he) w v hw hv _ i hi
    intro U hu
    obtain ⟨n, hU⟩ := mem_erase.mp hu
    rcases mem_insert.mp hU with rfl|hU
    · exact hb
    · exact ht U (mem_erase.mpr ⟨n,hU⟩)
  · intro h E he w v hw hv ht i hi
    rcases mem_insert.mp he with rfl|he
    · apply hr A ha w v hw hv _ i hi
      exact fun U hU => ht _ (mem_erase.mpr ⟨fun eq => hn (eq ▸ hU),mem_insert_of_mem hU⟩)
    · by_contra ne
      apply h E he w v hw hv _ ⟨i,hi,ne⟩
      · exact ht B (mem_erase.mpr ⟨fun e => hn (e.symm ▸ he),mem_insert_self ..⟩)
      · exact fun U hU => ht U (mem_erase.mpr
          ⟨(mem_erase.mp hU).1,mem_insert_of_mem (mem_erase.mp hU).2⟩)

def ok (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  H ⊆ D.powerset ∧ H.card = 175 ∧ robust D H
def odds (S : Finset ℕ) (H : Finset (Finset ℕ)) :=
  H.filter fun U => Odd (U ∩ S).card

theorem neighboring (hok : ok D H) (he : odds S H = ∅)
    (ha : A ∈ H) (hb : B ⊆ D) (ho : Odd (B ∩ S).card)
    (hs : separates D (H.erase A) B) :
    let K := insert B (H.erase A)
    ok D K ∧ (H ∩ K).card = 174 ∧ (odds S K).card = 1 := by
  have hn : B ∉ H := fun h => by
    have h' : B ∈ odds S H := mem_filter.mpr ⟨h,ho⟩
    rw [he] at h'
    exact notMem_empty B h'
  have hn' : B ∉ H.erase A := fun h => hn (mem_of_mem_erase h)
  have heq : H ∩ insert B (H.erase A) = H.erase A := by
    ext U
    simp only [mem_inter,mem_insert,mem_erase]
    grind
  have odd : odds S (insert B (H.erase A)) = {B} := by
    ext U
    simp only [odds,mem_filter,mem_insert,mem_singleton,mem_erase]
    constructor
    · rintro ⟨e|h,hu⟩
      · exact e
      have h' : U ∈ odds S H := mem_filter.mpr ⟨h.2,hu⟩
      rw [he] at h'
      exact (notMem_empty U h').elim
    · rintro rfl
      exact ⟨Or.inl rfl,ho⟩
  dsimp only
  refine ⟨⟨insert_subset (mem_powerset.mpr hb) ((erase_subset ..).trans hok.1),
    ?_,(replace_iff hok.2.2 ha hn').mpr hs⟩,?_,?_⟩
  · rw [card_insert_of_notMem hn', card_erase_of_mem ha, hok.2.1]
  · rw [heq,card_erase_of_mem ha,hok.2.1]
  · rw [odd,card_singleton]
end
end Replacement

 
namespace Replacement
open Finset
open scoped Classical

/-- The search can be made over a single even family, an outgoing row,
and a new odd row. Only erasures in their shared part need to be tested. -/
theorem criterion (D S : Finset ℕ) :
    (∃ H K, ok D H ∧ ok D K ∧ (H ∩ K).card = 174 ∧
      (odds S H).card = 0 ∧ (odds S K).card = 1) ↔
    (∃ H, ok D H ∧ odds S H = ∅ ∧
      ∃ A ∈ H, ∃ B ⊆ D, Odd (B ∩ S).card ∧ separates D (H.erase A) B) := by
  constructor
  · rintro ⟨H,K,hH,hK,inter,h0,h1⟩
    have a : (H \ K).card = 1 := by rw [card_sdiff, hH.2.1, inter_comm, inter]
    have b : (K \ H).card = 1 := by rw [card_sdiff, hK.2.1, inter]
    obtain ⟨A,ha⟩ := card_eq_one.mp a
    obtain ⟨B,hb⟩ := card_eq_one.mp b
    have ma := mem_sdiff.mp (show A ∈ H \ K by rw [ha]; simp)
    have mb := mem_sdiff.mp (show B ∈ K \ H by rw [hb]; simp)
    have h0' := card_eq_zero.mp h0
    have odd : Odd (B ∩ S).card := by
      obtain ⟨X,hX⟩ := card_pos.mp (show 0 < (odds S K).card by omega)
      obtain ⟨m,o⟩ := mem_filter.mp hX
      have n : X ∉ H := fun e => by
        have h : X ∈ odds S H := mem_filter.mpr ⟨e,o⟩
        rw [h0'] at h
        exact notMem_empty _ h
      have eq := mem_sdiff.mpr ⟨m,n⟩
      rw [hb,mem_singleton] at eq
      exact eq ▸ o
    refine ⟨H,hH,h0',A,ma.1,B,mem_powerset.mp (hK.1 mb.1),odd,?_⟩
    have eq : insert B (H.erase A) = K := by
      ext X
      rw [mem_insert,mem_erase]
      constructor
      · rintro (rfl|⟨ne,h⟩)
        · exact mb.1
        by_contra n
        have t := mem_sdiff.mpr ⟨h,n⟩
        rw [ha,mem_singleton] at t
        exact ne t
      · intro m
        by_cases hx : X ∈ H
        · exact Or.inr ⟨fun g => ma.2 (g ▸ m),hx⟩
        have t := mem_sdiff.mpr ⟨m,hx⟩
        rw [hb,mem_singleton] at t
        exact Or.inl t
    apply (replace_iff hH.2.2 ma.1 (B := B) (fun t => mb.2 (mem_of_mem_erase t))).mp
    rw [eq]
    exact hK.2.2
  · rintro ⟨H,hH,h0,A,ha,B,hb,ho,sep⟩
    obtain ⟨hk,inter,h1⟩ := neighboring hH h0 ha hb ho sep
    exact ⟨H,insert B (H.erase A),hH,hk,inter,card_eq_zero.mpr h0,h1⟩

end Replacement
