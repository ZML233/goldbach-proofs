import Conjectures.TriangleLogSaving.Je09.FourSpace
import Conjectures.TriangleLogSaving.Jr15.Triangles
import Conjectures.TriangleLogSaving.Jr15.Potential

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (V bil normal nulls)

open Filter

noncomputable def tailValue (b c : ℚ) (M : ℕ) : ℝ := (b : ℝ) + c * rate ^ M

lemma scaled_volume (a b c d : V) (x y : ℝ) :
    volR (shift a x) (shift b x) (shift c x) (shift d y) =
      (X (normal a b c) d : ℝ)*x + Y (normal a b c) d * y := by
  rw [expand3]
  rfl

def Clear (a b c d : V) (i j : ℕ) : Prop :=
  let n := normal a b c
  X n d ≠ 0 ∧ (j < i → Y n d ≠ 0) ∧
    ((X n d : ℝ) * rate ^ i + Y n d * rate ^ j ≠ 0)

set_option maxHeartbeats 3000000 in
lemma eventually_unique (a b c d g : V) (p q r u : ℤ) (v w : ℚ) (c0 : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ i j : ℕ, i ≤ M → j ≤ M → Clear a b c d i j →
      ∀ x y z t s : ℝ,
      system4 (shift a (rate ^ i)) (shift b (rate ^ i)) (shift c (rate ^ i))
          (shift d (rate ^ j)) (shift g (tailValue v w M)) x y z t s →
      (p : ℝ)*x + q*y + r*z + u*t = (283*(M : ℝ) + c0)*s →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  obtain ⟨L,P,N,hN⟩ := adjust_coeff a b c d g p q r u
  let A := X (normal a b c) d
  let B := Y (normal a b c) d
  filter_upwards [growthQ (283*A) (283*B) (c0*A-L) (c0*B-P)
    (-N*v) (-N*w)] with M hk
  intro i j hi hj h x y z t s hE hP
  obtain ⟨hA,hB,hn⟩ := h
  change (A : ℝ) * rate ^ i + B * rate ^ j ≠ 0 at hn
  apply unique5 hE hP
  · rw [scaled_volume]
    exact hn
  · rw [scaled_volume,hN]
    intro he
    apply hk i j hi hj (mul_ne_zero (by decide) hA) (fun h => mul_ne_zero (by decide) (hB h))
    · push_cast
      rw [mul_assoc,mul_assoc (283 : ℝ) (B : ℝ),← mul_add]
      exact mul_ne_zero (by norm_num) hn
    · push_cast
      unfold tailValue at he
      unfold A B
      linear_combination he

lemma nonzero_of_no_div {x : ℤ} (h : ¬ modulus ∣ x) : x ≠ 0 :=
  fun he => h (he.symm ▸ dvd_zero _)

lemma clear_regular {x y : ℤ} {i j : ℕ} (hx : ¬ modulus ∣ x)
    (hy : j < i → ¬ modulus ∣ y) (hz : j = i → ¬ modulus ∣ x + y) :
    (x : ℝ)*rate^i + y*rate^j ≠ 0 := by
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact lead_mod lt hx
  · rw [← add_mul,← Int.cast_add]
    exact mul_ne_zero (by exact_mod_cast nonzero_of_no_div (hz rfl)) (pow_ne_zero _ rate_ne)
  · rw [add_comm]
    exact lead_mod lt (hy lt)

/- Bridge: a row of the triangle and the fourth row agree in the first three
coordinates, and the last coordinate of the triangle row is `rate` times the
last coordinate of the fourth row. -/
lemma clear_bridge {n e f : V} {i j : ℕ} (h : bil n f = 0)
    (low : ∀ l : Fin 4, l ≠ 3 → f l = e l) (top : (f 3 : ℝ) = e 3 * rate)
    (hy : Y n e ≠ 0) (hij : j ≠ i+1) :
    X n e ≠ 0 ∧ (X n e : ℝ) * rate ^ i + Y n e * rate ^ j ≠ 0 := by
  have he : (X n e : ℝ) + Y n e * rate = 0 := by
    have h' : (n 0 * f 0 + n 1 * f 1 + n 2 * f 2 + n 3 * f 3 : ℤ) = 0 := h
    rw [low 0 (by decide),low 1 (by decide),low 2 (by decide)] at h'
    have h'' : ((n 0 * e 0 + n 1 * e 1 + n 2 * e 2 : ℤ) : ℝ) + (n 3 : ℝ) * (f 3 : ℝ) = 0 := by
      exact_mod_cast h'
    rw [top] at h''
    simp only [X,Y]
    push_cast at h'' ⊢
    linear_combination h''
  have hy' : (Y n e : ℝ) ≠ 0 := by exact_mod_cast hy
  refine ⟨fun hx => ?_,fun hn => ?_⟩
  · rw [hx,Int.cast_zero,zero_add] at he
    exact mul_ne_zero hy' rate_ne he
  · apply hij
    apply rate_inj
    apply mul_left_cancel₀ hy'
    dsimp only
    rw [pow_succ]
    linear_combination hn - rate ^ i * he

/- The excused parent has exactly the potential of the segment that excuses it. -/
def excSum (a : ℕ) : Bool :=
  Nat.beq (exN a) 0 || (Nat.blt (exN a) 288 && Nat.ble 287 (upN a) && (List.range 4).all fun j =>
    Nat.beq (co a j + co (upN a) j + co (paN a) j) (co (exN a - 1) j + 2 * potOff j))

set_option maxRecDepth 16384 in
lemma excSum_ok0 : upto excSum 1500 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma excSum_ok1 : upto excSum 1462 1500 = true := by decide +kernel

lemma excused_facts {a e : ℕ} (ha : a ∈ I) (h : exN a = e + 1) :
    e < 287 ∧ 287 ≤ up a ∧ vec a + vec (up a) + vec (par a) = vec e := by
  have ha := I_lt ha
  have hc : excSum a = true := by
    by_cases h1 : a < 1500
    · exact upto_spec excSum_ok0 a (by omega) (by omega)
    · exact upto_spec excSum_ok1 a (by omega) (by omega)
  rw [excSum,h,(row_facts ha).upE,(row_facts ha).parE] at hc
  rcases Bool.or_eq_true_iff.mp hc with hc|hc
  · exact absurd (Nat.eq_of_beq_eq_true hc) (Nat.succ_ne_zero e)
  obtain ⟨hc,h3⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨by have := Nat.blt_eq.mp h1; omega,Nat.ble_eq.mp h2,?_⟩
  funext j
  have hj : co a j.val + co (up a) j.val + co (par a) j.val = co e j.val + 2 * potOff j.val :=
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp h3 j.val (List.mem_range.mpr j.isLt))
  have hz : (co a j.val : ℤ) + co (up a) j.val + co (par a) j.val = co e j.val + 2 * potOff j.val := by
    exact_mod_cast hj
  simp only [Pi.add_apply,vec]
  linear_combination hz

lemma bridge_vec {a k : ℕ} (ha : a ∈ I) (h : Bridge a k) : bv a k = vec 4 := by
  rcases h with ⟨rfl,rfl⟩|⟨hk,he⟩
  · rfl
  · match k, hk with
    | k+2, _ => exact (excused_facts ha he).2.2

/- The certificate gives a nonzero volume for every fourth row that is neither
in one of the three segments nor excused by one of them. -/
lemma clear_cert {a b c e i j u v w : ℕ} (ht : tcheck a b c = true)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hu : u ≤ dep a) (hv : v ≤ dep b) (hw : w ≤ dep c)
    (he : e ∈ I) (h4 : e ≠ 4) (hg : e < 3 → j = i)
    (h0 : j = i → ¬ On a u e ∧ ¬ On b v e ∧ ¬ On c w e)
    (h1 : e = 3 → j = i+1 → ¬ Bridge a u ∧ ¬ Bridge b v ∧ ¬ Bridge c w) :
    Clear (bv a u) (bv b v) (bv c w) (vec e) i j := by
  obtain ⟨hx,hy,hz⟩ := residues ht ha hb hc hu hv hw he h4
  set n := normal (bv a u) (bv b v) (bv c w) with hn
  have hy' (h : j < i) := hy (by by_contra! h'; exact h.ne (hg h'))
  by_cases hex : e = 3 → ¬ Bridge a u ∧ ¬ Bridge b v ∧ ¬ Bridge c w
  · have hh := hx (fun h => h0 (hg h)) hex
    exact ⟨nonzero_of_no_div hh,fun h => nonzero_of_no_div (hy' h),
      clear_regular hh hy' (fun h => hz (h0 h).1 (h0 h).2.1 (h0 h).2.2)⟩
  push Not at hex
  obtain ⟨rfl,hbr⟩ := hex
  have heq : bil n (vec 4) = 0 := by
    obtain ⟨hA,hB,hC⟩ := nulls (bv a u) (bv b v) (bv c w)
    by_cases e1 : Bridge a u
    · rw [← bridge_vec ha e1]; exact hA
    by_cases e2 : Bridge b v
    · rw [← bridge_vec hb e2]; exact hB
    rw [← bridge_vec hc (hbr e1 e2)]; exact hC
  have hY := nonzero_of_no_div (hy le_rfl)
  obtain ⟨p,q⟩ := clear_bridge (i := i) (j := j) heq (fun l hl => ends.1 l hl) join_value hY
    (fun eq => by
      obtain ⟨x,y,z⟩ := h1 rfl eq
      exact z (hbr x y))
  exact ⟨p,fun _ => hY,q⟩

end TLS09.J15
