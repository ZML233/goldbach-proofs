import Conjectures.TriangleLogSaving.Jr14.FourSpace
import Conjectures.TriangleLogSaving.Jr14.RationalGrowth
import Conjectures.TriangleLogSaving.Jr14.Triangles

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset
open Puncture (V bil normal nulls)

open Filter

noncomputable def tailValue (b c : ℚ) (K : ℕ) : ℝ := (b : ℝ) + c * rate ^ K

lemma scaled_volume (a b c d : V) (x y : ℝ) :
    volR (shift a x) (shift b x) (shift c x) (shift d y) =
      (X (normal a b c) d : ℝ)*x + Y (normal a b c) d * y := by
  rw [first_xy,last_xy,expand3]
  rfl

def Clear (a b c d : V) (i j : ℕ) : Prop :=
  let n := normal a b c
  X n d ≠ 0 ∧ (j < i → Y n d ≠ 0) ∧
    ((X n d : ℝ) * rate ^ i + Y n d * rate ^ j ≠ 0)

set_option maxHeartbeats 3000000 in
lemma eventually_unique (a b c d g : V) (p q r u : ℤ) (v w : ℚ) :
    ∀ᶠ K : ℕ in atTop, ∀ i j : ℕ, i ≤ K → j ≤ K → Clear a b c d i j →
      ∀ x y z t s : ℝ,
      system4 (shift a (rate ^ i)) (shift b (rate ^ i)) (shift c (rate ^ i))
          (shift d (rate ^ j)) (shift g (tailValue v w K)) x y z t s →
      (p : ℝ)*x + q*y + r*z + u*t = (136*(K : ℝ)-2)*s →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  obtain ⟨L,M,N,hN⟩ := adjust_coeff a b c d g p q r u
  let A := X (normal a b c) d
  let B := Y (normal a b c) d
  filter_upwards [growthQ (136*A) (136*B) (-2*A-L) (-2*B-M)
    (-N*v) (-N*w)] with K hk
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
      rw [mul_assoc,mul_assoc (136 : ℝ) (B : ℝ),← mul_add]
      exact mul_ne_zero (by norm_num) hn
    · push_cast
      unfold tailValue at he
      unfold A B
      linear_combination he

lemma nonzero_of_no_div {x : ℤ} (h : ¬ modulus ∣ x) : x ≠ 0 :=
  fun he => h (he.symm ▸ dvd_zero _)

lemma at_bridge (n : V) (h : bil n (vec 4) = 0) :
    (X n (vec 3) : ℝ) + Y n (vec 3) * rate = 0 := by
  rw [← add_xy,first_xy,last_xy] at h
  rw [first_xy,last_xy]
  have hh : (↑(n 0 * vec 4 0 + n 1 * vec 4 1 + n 2 * vec 4 2 : ℤ) : ℝ) +
      (↑(n 3 * vec 4 3 : ℤ) : ℝ) = 0 := by exact_mod_cast h
  rw [ends.1 0 (by decide),ends.1 1 (by decide),ends.1 2 (by decide),
    Int.cast_mul (n 3),join_value,← mul_assoc,← Int.cast_mul] at hh
  exact hh

lemma clear_bridge {n : V} {i j : ℕ} (h : bil n (vec 4) = 0)
    (hy : Y n (vec 3) ≠ 0) (hij : j ≠ i+1) :
    X n (vec 3) ≠ 0 ∧ (X n (vec 3) : ℝ) * rate ^ i + Y n (vec 3) * rate ^ j ≠ 0 := by
  have he := at_bridge n h
  have hy' : (Y n (vec 3) : ℝ) ≠ 0 := by exact_mod_cast hy
  refine ⟨fun hx => ?_,fun hn => ?_⟩
  · rw [hx,Int.cast_zero,zero_add] at he
    exact mul_ne_zero hy' rate_ne he
  · apply hij
    apply rate_inj
    apply mul_left_cancel₀ hy'
    dsimp only
    rw [pow_succ]
    linear_combination hn - rate ^ i * he

lemma clear_regular {x y : ℤ} {i j : ℕ} (hx : ¬ modulus ∣ x)
    (hy : j < i → ¬ modulus ∣ y) (hz : j = i → ¬ modulus ∣ x + y) :
    (x : ℝ)*rate^i + y*rate^j ≠ 0 := by
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact lead_mod lt hx
  · rw [← add_mul,← Int.cast_add]
    exact mul_ne_zero (by exact_mod_cast nonzero_of_no_div (hz rfl)) (pow_ne_zero _ rate_ne)
  · rw [add_comm]
    exact lead_mod lt (hy lt)

lemma single_bridge {r : ℕ} {u : Bool} (h : u = true → 140 ≤ r) (he : 4 = r) :
    bv r u = vec 4 := by
  subst r
  have hn : u ≠ true := fun hu => by have := h hu; omega
  simp [bv,hn]

lemma clear_cert {a b c e i j : ℕ} {u v w : Bool}
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c)
    (ha : tcheck a b c = true) (he : e ∈ I) (ho : e ≠ 4)
    (hg : e < 3 → j = i)
    (h0 : j = i → Avoid a b c e)
    (h1 : e = 3 → j = i+1 → Avoid a b c 4) :
    Clear (bv a u) (bv b v) (bv c w) (vec e) i j := by
  let n := normal (bv a u) (bv b v) (bv c w)
  obtain ⟨hx,hy,hz⟩ := residues (checked_words ha hu hv hw) he ho
  have hy' (h : j < i) := hy (by by_contra! h'; exact h.ne (hg h'))
  refine ⟨?_,fun h => nonzero_of_no_div (hy' h),?_⟩
  all_goals
    by_cases hex : e = 3 → Avoid a b c 4
    · have hh := hx (fun h => h0 (hg h)) hex
      first
      | exact nonzero_of_no_div hh
      | exact clear_regular hh hy' (fun h => hz (h0 h))
    push Not at hex
    obtain ⟨rfl,hn⟩ := hex
    have heq : bil n (vec 4) = 0 := by
      obtain ⟨hA,hB,hC⟩ := nulls (bv a u) (bv b v) (bv c w)
      by_cases ea : 4 = a
      · rw [← single_bridge hu ea]; exact hA
      by_cases eb : 4 = b
      · rw [← single_bridge hv eb]; exact hB
      have ec : 4 = c := by by_contra h; exact hn ⟨ea,eb,h⟩
      rw [← single_bridge hw ec]; exact hC
    have hsep := clear_bridge (i := i) (j := j) heq (nonzero_of_no_div (hy le_rfl))
      (fun eq => hn (h1 rfl eq))
    first | exact hsep.1 | exact hsep.2

end TLS14
