import Conjectures.TriangleLogSaving.Jr14.Lanes

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset
open Puncture (V bil)

/- Multiply each coordinate by a common approximate reciprocal. Adding
the bias toggles a designated bit only on nonmultiples of the modulus. -/
def blend (v : V) (f : Fin 4 → ℕ) :=
  part (v 0) * f 0 + part (v 1) * f 1 + part (v 2) * f 2 + part (v 3) * f 3

def bright (v : V) :=
  let z := blend v words
  z ^^^ (z + bias)

def fitsWord (v : V) (z : ℕ) : Bool :=
  ((bright v ||| z) &&& heads) == heads

lemma part_lt (z : ℤ) : part z < qNat := by
  have h := Int.emod_lt_of_pos z (by decide : 0 < modulus)
  change z % modulus < (qNat : ℤ) at h
  have : 0 < qNat := by decide
  unfold part
  omega

lemma part_cast (z : ℤ) : (part z : ZMod qNat) = (z : ZMod qNat) := by
  rw [← Int.cast_natCast,part,Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by decide : modulus ≠ 0))]
  exact ZMod.intCast_mod z qNat

lemma blend_dvd (v w : V) (h : modulus ∣ bil v w) :
    qNat ∣ blend v (fun j => part (w j)) := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h' : (bil v w : ZMod qNat) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  simpa only [blend,bil,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,part_cast] using h'

lemma atom_word {w d r : ℕ} (h : encoded w d r) :
    ∃ u, w = place r * T * (2*u) + place r * d + low w r := by
  rw [encoded,Nat.shiftRight_eq_div_pow] at h
  change w / place r % (2^128) = d at h
  refine ⟨2^41 * (w / place r / 2^128),?_⟩
  have he := Nat.div_add_mod (w / place r) (2^128)
  rw [h] at he
  have hs : low w r = w % place r := Nat.and_two_pow_sub_one_eq_mod w (128*r)
  calc
    w = place r * (w / place r) + w % place r := (Nat.div_add_mod ..).symm
    _ = place r * (2^128 * (w / place r / 2^128) + d) + low w r := by rw [he,hs]
    _ = _ := by unfold T; ring

lemma blend_word {r : ℕ} (hr : laneRule r) (v : V) :
    ∃ u l, l * 2 < place r ∧
      blend v words = place r * T * (2*u) +
        place r * (mult * blend v (fun j => part (vec r j))) + l := by
  let f := fun j => low (words j) r
  obtain ⟨a,ha⟩ := atom_word (hr.2.2.2 0).1
  obtain ⟨b,hb⟩ := atom_word (hr.2.2.2 1).1
  obtain ⟨c,hc⟩ := atom_word (hr.2.2.2 2).1
  obtain ⟨d,hd⟩ := atom_word (hr.2.2.2 3).1
  refine ⟨blend v ![a,b,c,d],blend v f,?_,?_⟩
  · have hl (j : Fin 4) : part (v j) * f j * 8 < place r := by
      calc
        _ = f j * 8 * part (v j) := by ring
        _ ≤ f j * 8 * qNat := Nat.mul_le_mul_left _ (part_lt _).le
        _ < _ := (hr.2.2.2 j).2
    have := hl 0
    have h1 := hl 1
    have h2 := hl 2
    have h3 := hl 3
    unfold blend
    omega
  · unfold blend f
    conv_lhs => rw [ha,hb,hc,hd]
    simp
    ring

lemma product_word {r : ℕ} (v : V) (h : modulus ∣ bil v (vec r)) :
    ∃ k e, mult * blend v (fun j => part (vec r j)) = T * k + e ∧ e < F := by
  let d := blend v (fun j => part (vec r j))
  have hlt (j : Fin 4) : part (v j) * part (vec r j) ≤ qNat * qNat :=
    Nat.mul_le_mul (part_lt _).le (part_lt _).le
  have hd : d ≤ 4 * (qNat * qNat) := by
    have := hlt 0
    have h1 := hlt 1
    have h2 := hlt 2
    have h3 := hlt 3
    simp only [d,blend]
    omega
  obtain ⟨k,hk⟩ := blend_dvd _ _ h
  change d = _ at hk
  refine ⟨k,(mult*qNat-T)*k,?_,?_⟩
  · change mult * d = _
    rw [hk,← mul_assoc,← add_mul,Nat.add_sub_of_le (by decide : T ≤ mult * qNat)]
  · rw [hk] at hd
    have he : (mult*qNat-T)*k ≤ qNat*k :=
      Nat.mul_le_mul_right _ (by decide)
    exact he.trans_lt (hd.trans_lt (by decide))

lemma read_head {r u l n : ℕ} (h : n = place r * T * u + l) (hl : l < place r * T) :
    n.testBit (loc r) = decide (u % 2 = 1) := by
  have hp : 0 < place r * T := by unfold place T; positivity
  rw [Nat.testBit_eq_decide_div_mod_eq,loc,pow_add]
  change decide (n / (place r * T) % 2 = 1) = _
  rw [h,Nat.mul_add_div hp,Nat.div_eq_of_lt hl,Nat.add_zero]

lemma head_bound {r e l : ℕ} (he : e < T) (hl : l < place r) :
    place r * e + l < place r * T := by
  calc
    _ < place r * e + place r := Nat.add_lt_add_left hl _
    _ = place r * (e+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

lemma zero_head {r : ℕ} (hr : laneRule r) (v : V) (h : modulus ∣ bil v (vec r)) :
    (bright v).testBit (loc r) = false := by
  obtain ⟨u,l,hl,hw⟩ := blend_word hr v
  obtain ⟨k,e,hk,he⟩ := product_word v h
  obtain ⟨b,hb⟩ := atom_word hr.2.1
  have hh := hr.2.2.1
  have hft : F ≤ T := by decide
  rw [hk] at hw
  have first : (blend v words).testBit (loc r) = decide ((2*u+k) % 2 = 1) := by
    apply read_head _ (head_bound (r := r) (l := l) (he.trans_le hft) (by omega))
    rw [hw]
    ring
  have nextBit : (blend v words + bias).testBit (loc r) =
      decide ((2*u+k+2*b) % 2 = 1) := by
    apply read_head _ (head_bound (r := r) (e := e+(T-F)) (l := l+low bias r)
      (by omega) (by omega))
    rw [hw]
    conv_lhs => rhs; rw [hb]
    ring
  have hm : (2*u+k+2*b) % 2 = (2*u+k) % 2 := by omega
  unfold bright
  rw [Nat.testBit_xor,first,nextBit,hm]
  simp

lemma cert_word {v : V} {r z : ℕ} (hr : r ∈ I) (h : fitsWord v z = true)
    (hz : z.testBit (loc r) ≠ true) : ¬ modulus ∣ bil v (vec r) := by
  intro hd
  have ha := packed_ok (mem_range.mp hr)
  have ht : ((bright v ||| z) &&& heads).testBit (loc r) = true := by
    rw [beq_iff_eq.mp h]
    exact ha.1
  rw [Nat.testBit_and,Nat.testBit_or,zero_head ha v hd] at ht
  exact hz (by simpa using (Bool.and_eq_true_iff.mp ht).1)

end TLS14
