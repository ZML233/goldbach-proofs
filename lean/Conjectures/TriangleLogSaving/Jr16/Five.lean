import Conjectures.TriangleLogSaving.Jr16.Vocab
import Conjectures.TriangleLogSaving.Jr16.RationalGrowth

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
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

/- The scales are `rate ^ (block / 2)`, so the exponents are bounded by
`M = K / 2`, and the count coefficient `136 K - 2` equals `272 M + c0`. -/
set_option maxHeartbeats 3000000 in
lemma eventually_unique (a b c d g : V) (p q r u : ℤ) (v w : ℚ) (c0 : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ i j : ℕ, i ≤ M → j ≤ M → Clear a b c d i j →
      ∀ x y z t s : ℝ,
      system4 (shift a (rate ^ i)) (shift b (rate ^ i)) (shift c (rate ^ i))
          (shift d (rate ^ j)) (shift g (tailValue v w M)) x y z t s →
      (p : ℝ)*x + q*y + r*z + u*t = (272*(M : ℝ) + c0)*s →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  obtain ⟨L,P,N,hN⟩ := adjust_coeff a b c d g p q r u
  let A := X (normal a b c) d
  let B := Y (normal a b c) d
  filter_upwards [growthQ (272*A) (272*B) (c0*A-L) (c0*B-P)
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
      rw [mul_assoc,mul_assoc (272 : ℝ) (B : ℝ),← mul_add]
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

end TLS09.J16
