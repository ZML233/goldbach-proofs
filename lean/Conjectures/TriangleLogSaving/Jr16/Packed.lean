import Conjectures.TriangleLogSaving.Jr16.Lanes

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

/- A word whose slot r holds mult * c above a small remainder. -/
def Good (z c r : ℕ) : Prop :=
  ∃ u l, l * 2 < place r ∧ z = place r * T * (2*u) + place r * (mult * c) + l

def test (z s : ℕ) : Bool := Nat.beq (((z ^^^ (z + bias)) ||| s) &&& heads) heads

lemma good_blend {w x y z a b c d p q s t r : ℕ}
    (h0 : laneAt w a r) (h1 : laneAt x b r) (h2 : laneAt y c r) (h3 : laneAt z d r)
    (hp : p < qNat) (hq : q < qNat) (hs : s < qNat) (ht : t < qNat) :
    Good (p*w + q*x + s*y + t*z) (p*a + q*b + s*c + t*d) r := by
  obtain ⟨a',ha⟩ := atom_word h0.1
  obtain ⟨b',hb⟩ := atom_word h1.1
  obtain ⟨c',hc⟩ := atom_word h2.1
  obtain ⟨d',hd⟩ := atom_word h3.1
  refine ⟨p*a'+q*b'+s*c'+t*d',p*low w r+q*low x r+s*low y r+t*low z r,?_,?_⟩
  · have hl {v e g : ℕ} (hv : laneAt v e r) (hg : g < qNat) : g * low v r * 8 < place r := by
      calc
        _ = low v r * 8 * g := by ring
        _ ≤ low v r * 8 * qNat := Nat.mul_le_mul_left _ hg.le
        _ < _ := hv.2
    have := hl h0 hp
    have := hl h1 hq
    have := hl h2 hs
    have := hl h3 ht
    omega
  · conv_lhs => rw [ha,hb,hc,hd]
    ring

lemma good_dark {z c r : ℕ} (hr : r < 1131) (h : Good z c r) (hd : qNat ∣ c)
    (hc : c ≤ 4 * (qNat * qNat)) : (z ^^^ (z + bias)).testBit (loc r) = false := by
  obtain ⟨u,l,hl,hw⟩ := h
  obtain ⟨k,rfl⟩ := hd
  have hp := packed_ok hr
  obtain ⟨b,hb⟩ := atom_word hp.2.1
  have hh := hp.2.2.1
  have hft : F ≤ T := by decide
  have he : (mult*qNat-T)*k < F := by
    have h1 : (mult*qNat-T)*k ≤ qNat*k := Nat.mul_le_mul_right _ (by decide)
    exact h1.trans_lt (hc.trans_lt (by decide))
  have hk : mult * (qNat * k) = T * k + (mult*qNat-T)*k := by
    rw [← mul_assoc,← add_mul,Nat.add_sub_of_le (by decide : T ≤ mult * qNat)]
  generalize (mult*qNat-T)*k = e at he hk
  rw [hk] at hw
  have first : z.testBit (loc r) = decide ((2*u+k) % 2 = 1) := by
    apply read_head _ (head_bound (r := r) (l := l) (he.trans_le hft) (by omega))
    rw [hw]
    ring
  have nextBit : (z + bias).testBit (loc r) = decide ((2*u+k+2*b) % 2 = 1) := by
    apply read_head _ (head_bound (r := r) (e := e+(T-F)) (l := l+low bias r)
      (by omega) (by omega))
    rw [hw]
    conv_lhs => rhs; rw [hb]
    ring
  have hm : (2*u+k+2*b) % 2 = (2*u+k) % 2 := by omega
  rw [Nat.testBit_xor,first,nextBit,hm]
  simp

lemma good_test {z s c r : ℕ} (hr : r < 1131) (h : test z s = true) (hg : Good z c r)
    (hd : qNat ∣ c) (hc : c ≤ 4 * (qNat * qNat)) : s.testBit (loc r) = true := by
  have ht : (((z ^^^ (z + bias)) ||| s) &&& heads).testBit (loc r) = true := by
    rw [Nat.eq_of_beq_eq_true h]
    exact (packed_ok hr).1
  rw [Nat.testBit_and,Nat.testBit_or,good_dark hr hg hd hc] at ht
  simpa using (Bool.and_eq_true_iff.mp ht).1

end TLS09.J16
