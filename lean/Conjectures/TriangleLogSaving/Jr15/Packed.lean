import Conjectures.TriangleLogSaving.Jr15.Lanes
import Conjectures.TriangleLogSaving.Jr15.Ratio

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (V)

structure RowFacts (r : ℕ) : Prop where
  head : heads.testBit (loc r) = true
  biasField : field bias r = T - F
  biasLow : low bias r * 2 < slotAt r
  lane : ∀ j < 4, field (lane j) r = mult * rc r j ∧ low (lane j) r * 8 * qNat < slotAt r ∧
    (co r j + offp j) % qNat = rc r j
  upE : upN r = up r
  parE : paN r = par r
  last : 3 ≤ r → r ≠ 4 → rc r 3 ≠ 0

lemma laneRule_spec {r j : ℕ} (h : laneRule r j = true) :
    field (lane j) r = mult * rc r j ∧ low (lane j) r * 8 * qNat < slotAt r ∧
      (co r j + offp j) % qNat = rc r j := by
  simp only [laneRule,Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1,Nat.blt_eq.mp h.1.2,Nat.eq_of_beq_eq_true h.2⟩

lemma row_facts {r : ℕ} (hr : r < 2962) : RowFacts r := by
  have h := row_ok hr
  rw [rowRule] at h
  obtain ⟨h,h10⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h9⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h8⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨h1,Nat.eq_of_beq_eq_true h2,Nat.blt_eq.mp h3,?_,Nat.eq_of_beq_eq_true h8,
    Nat.eq_of_beq_eq_true h9,?_⟩
  · intro j hj
    match j, hj with
    | 0, _ => exact laneRule_spec h4
    | 1, _ => exact laneRule_spec h5
    | 2, _ => exact laneRule_spec h6
    | 3, _ => exact laneRule_spec h7
  · intro h3' h4' h0
    rw [h0] at h10
    rcases Bool.or_eq_true_iff.mp h10 with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · have := Nat.ble_eq.mp h
        omega
      · exact h4' (Nat.eq_of_beq_eq_true h)
    · exact absurd h (by decide)

lemma rc_lt {r j : ℕ} (hr : r < 2962) (hj : j < 4) : rc r j < qNat := by
  rw [← ((row_facts hr).lane j hj).2.2]
  exact Nat.mod_lt _ (by decide)

lemma offp_add (j : ℕ) : offp j + potOff j = qNat * (potOff j / qNat + 1) :=
  Nat.sub_add_cancel (Nat.lt_mul_div_succ (potOff j) (by decide : 0 < qNat)).le

lemma rc_cast {r : ℕ} (hr : r < 2962) (j : Fin 4) :
    (rc r j.val : ZMod qNat) = (vec r j : ℤ) := by
  rw [← ((row_facts hr).lane j.val j.isLt).2.2,ZMod.natCast_mod]
  have h := congrArg (fun n : ℕ => (n : ZMod qNat)) (offp_add j.val)
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul] at h
  simp only [vec,Nat.cast_add,Int.cast_sub,Int.cast_natCast]
  linear_combination h

lemma atom_word {w d r : ℕ} (h : field w r = d) :
    ∃ u, w = slotAt r * T * (2*u) + slotAt r * d + low w r := by
  rw [field,Nat.shiftRight_eq_div_pow] at h
  change w / slotAt r % (2^136) = d at h
  refine ⟨2^36 * (w / slotAt r / 2^136),?_⟩
  have he := Nat.div_add_mod (w / slotAt r) (2^136)
  rw [h] at he
  calc
    w = slotAt r * (w / slotAt r) + w % slotAt r := (Nat.div_add_mod ..).symm
    _ = slotAt r * (2^136 * (w / slotAt r / 2^136) + d) + low w r := by rw [he,low]
    _ = _ := by unfold T; ring

lemma read_head {r u l n : ℕ} (h : n = slotAt r * T * u + l) (hl : l < slotAt r * T) :
    n.testBit (loc r) = decide (u % 2 = 1) := by
  have hp : 0 < slotAt r * T := by unfold slotAt T; positivity
  rw [Nat.testBit_eq_decide_div_mod_eq,loc,pow_add]
  change decide (n / (slotAt r * T) % 2 = 1) = _
  rw [h,Nat.mul_add_div hp,Nat.div_eq_of_lt hl,Nat.add_zero]

lemma head_bound {r e l : ℕ} (he : e < T) (hl : l < slotAt r) :
    slotAt r * e + l < slotAt r * T := by
  calc
    _ < slotAt r * e + slotAt r := Nat.add_lt_add_left hl _
    _ = slotAt r * (e+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

/- A word whose slot r holds mult * c above a small remainder. -/
def Good (z c r : ℕ) : Prop :=
  ∃ u l, l * 2 < slotAt r ∧ z = slotAt r * T * (2*u) + slotAt r * (mult * c) + l

def test (z s : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.lor (Nat.xor z (Nat.add z bias)) s) heads) heads

lemma good_blend {p q s t r : ℕ} (hr : r < 2962)
    (hp : p < qNat) (hq : q < qNat) (hs : s < qNat) (ht : t < qNat) :
    Good (p*lane0 + q*lane1 + s*lane2 + t*lane3)
      (p*rc r 0 + q*rc r 1 + s*rc r 2 + t*rc r 3) r := by
  have h0 := (row_facts hr).lane 0 (by decide)
  have h1 := (row_facts hr).lane 1 (by decide)
  have h2 := (row_facts hr).lane 2 (by decide)
  have h3 := (row_facts hr).lane 3 (by decide)
  change field lane0 r = _ ∧ low lane0 r * 8 * qNat < _ ∧ _ at h0
  change field lane1 r = _ ∧ low lane1 r * 8 * qNat < _ ∧ _ at h1
  change field lane2 r = _ ∧ low lane2 r * 8 * qNat < _ ∧ _ at h2
  change field lane3 r = _ ∧ low lane3 r * 8 * qNat < _ ∧ _ at h3
  obtain ⟨a',ha⟩ := atom_word h0.1
  obtain ⟨b',hb⟩ := atom_word h1.1
  obtain ⟨c',hc⟩ := atom_word h2.1
  obtain ⟨d',hd⟩ := atom_word h3.1
  refine ⟨p*a'+q*b'+s*c'+t*d',p*low lane0 r+q*low lane1 r+s*low lane2 r+t*low lane3 r,?_,?_⟩
  · have hl {v g : ℕ} (hv : low v r * 8 * qNat < slotAt r) (hg : g < qNat) :
        g * low v r * 8 < slotAt r := by
      calc
        _ = low v r * 8 * g := by ring
        _ ≤ low v r * 8 * qNat := Nat.mul_le_mul_left _ hg.le
        _ < _ := hv
    have := hl h0.2.1 hp
    have := hl h1.2.1 hq
    have := hl h2.2.1 hs
    have := hl h3.2.1 ht
    omega
  · generalize low lane0 r = l0 at *
    generalize low lane1 r = l1 at *
    generalize low lane2 r = l2 at *
    generalize low lane3 r = l3 at *
    rw [ha,hb,hc,hd]
    ring

lemma good_dark {z c r : ℕ} (hr : r < 2962) (h : Good z c r) (hd : qNat ∣ c)
    (hc : c ≤ 4 * (qNat * qNat)) : (z ^^^ (z + bias)).testBit (loc r) = false := by
  obtain ⟨u,l,hl,hw⟩ := h
  obtain ⟨k,rfl⟩ := hd
  have hp := row_facts hr
  obtain ⟨b,hb⟩ := atom_word hp.biasField
  have hh := hp.biasLow
  have hft : F ≤ T := by decide
  have he : (mult*qNat-T)*k < F := by
    have h1 : (mult*qNat-T)*k ≤ qNat*k := Nat.mul_le_mul_right _ (by decide)
    exact h1.trans_lt (hc.trans_lt (by decide))
  have hk : mult * (qNat * k) = T * k + (mult*qNat-T)*k := by
    rw [← mul_assoc,← add_mul,Nat.add_sub_of_le (by decide : T ≤ mult * qNat)]
  generalize (mult*qNat-T)*k = e at he hk
  rw [hk] at hw
  generalize low bias r = m at hb hh
  generalize bias = v at hb ⊢
  have first : z.testBit (loc r) = decide ((2*u+k) % 2 = 1) := by
    apply read_head _ (head_bound (r := r) (l := l) (he.trans_le hft) (by omega))
    rw [hw]
    ring
  have nextBit : (z + v).testBit (loc r) = decide ((2*u+k+2*b) % 2 = 1) := by
    apply read_head _ (head_bound (r := r) (e := e+(T-F)) (l := l+m)
      (by omega) (by omega))
    rw [hw,hb]
    ring
  have hm : (2*u+k+2*b) % 2 = (2*u+k) % 2 := by omega
  rw [Nat.testBit_xor,first,nextBit,hm]
  simp

lemma good_test {z s c r : ℕ} (hr : r < 2962) (h : test z s = true) (hg : Good z c r)
    (hd : qNat ∣ c) (hc : c ≤ 4 * (qNat * qNat)) : s.testBit (loc r) = true := by
  have h' : ((z ^^^ (z + bias)) ||| s) &&& heads = heads := Nat.eq_of_beq_eq_true h
  have ht : (((z ^^^ (z + bias)) ||| s) &&& heads).testBit (loc r) = true := by
    rw [h']
    exact (row_facts hr).head
  rw [Nat.testBit_and,Nat.testBit_or,good_dark hr hg hd hc] at ht
  simpa using (Bool.and_eq_true_iff.mp ht).1

end TLS09.J15
