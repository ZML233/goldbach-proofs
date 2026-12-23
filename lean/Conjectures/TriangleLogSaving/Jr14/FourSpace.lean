import Conjectures.TriangleLogSaving.Je01

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset
open Puncture (V normal minor)

abbrev RV := Fin 4 → ℝ

noncomputable def co (a b c : RV) (i j k : Fin 4) : ℝ :=
  a i*(b j*c k - b k*c j) - a j*(b i*c k - b k*c i) + a k*(b i*c j - b j*c i)

noncomputable def volR (a b c d : RV) : ℝ :=
  co a b c 1 2 3 * d 0 - co a b c 0 2 3 * d 1 +
  co a b c 0 1 3 * d 2 - co a b c 0 1 2 * d 3

set_option maxHeartbeats 2000000 in
lemma turn (a b c d : RV) : volR b c d a = -volR a b c d := by
  unfold volR co
  ring

set_option maxHeartbeats 2400000 in
lemma zeroes (a b c : RV) :
    volR a b c a = 0 ∧ volR a b c b = 0 ∧ volR a b c c = 0 := by
  unfold volR co
  exact ⟨by ring,by ring,by ring⟩

def system4 (a b c d g : RV) (x y z t s : ℝ) : Prop :=
  ∀ l, a l*x + b l*y + c l*z + d l*t = g l*s

lemma cycle {a b c d g : RV} {x y z t s : ℝ} (h : system4 a b c d g x y z t s) :
    system4 b c d a g y z t x s := by
  intro l
  linear_combination h l

lemma eliminate {a b c d g : RV} {x y z t s : ℝ} (h : system4 a b c d g x y z t s) :
    volR a b c d * t = volR a b c g * s := by
  have eq : volR a b c a * x + volR a b c b * y + volR a b c c * z +
      volR a b c d * t = volR a b c g * s := by
    unfold volR
    linear_combination co a b c 1 2 3 * h 0 - co a b c 0 2 3 * h 1 +
      co a b c 0 1 3 * h 2 - co a b c 0 1 2 * h 3
  obtain ⟨hu,hv,hw⟩ := zeroes a b c
  simpa only [hu,hv,hw,zero_mul,zero_add] using eq

noncomputable def adjust (a b c d g : RV) (p q r u : ℤ) : ℝ :=
  -(p : ℝ) * volR b c d g + q * volR c d a g - r * volR d a b g + u * volR a b c g

set_option maxHeartbeats 1800000 in
lemma unique5 {a b c d g : RV} {x y z t s m : ℝ} {p q r u : ℤ}
    (h : system4 a b c d g x y z t s)
    (hp : (p : ℝ)*x + q*y + r*z + u*t = m*s)
    (h4 : volR a b c d ≠ 0)
    (h5 : m * volR a b c d - adjust a b c d g p q r u ≠ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  have h1 := eliminate (cycle h)
  have h2 := eliminate (cycle (cycle h))
  have h3 := eliminate (cycle (cycle (cycle h)))
  have h4' := eliminate h
  rw [turn a b c d] at h1
  rw [turn b c d a,turn a b c d,neg_neg] at h2
  rw [turn c d a b,turn b c d a,turn a b c d,neg_neg] at h3
  have hz : (m * volR a b c d - adjust a b c d g p q r u) * s = 0 := by
    unfold adjust
    linear_combination -volR a b c d * hp - (p : ℝ) * h1 + (q : ℝ) * h2 -
      (r : ℝ) * h3 + (u : ℝ) * h4'
  have hs := (mul_eq_zero.mp hz).resolve_left h5
  rw [hs,mul_zero,neg_mul,neg_eq_zero] at h1 h3
  rw [hs,mul_zero] at h2 h4'
  exact ⟨(mul_eq_zero.mp h1).resolve_left h4,(mul_eq_zero.mp h2).resolve_left h4,
    (mul_eq_zero.mp h3).resolve_left h4,(mul_eq_zero.mp h4').resolve_left h4⟩

noncomputable def shift (a : V) (x : ℝ) : RV :=
  fun l => if l = 3 then a 3 * x else a l

def endTerm (a b c d : V) := normal a b c 3 * d 3

set_option maxHeartbeats 3000000 in
lemma expand4 (a b c d : V) (x y z w : ℝ) :
    volR (shift a x) (shift b y) (shift c z) (shift d w) =
      -(endTerm b c d a : ℝ) * x + endTerm c d a b * y -
      endTerm d a b c * z + endTerm a b c d * w := by
  simp [volR,co,shift,endTerm,normal,minor]
  ring

set_option maxHeartbeats 3000000 in
lemma expand3 (a b c d : V) (x y : ℝ) :
    volR (shift a x) (shift b x) (shift c x) (shift d y) =
      ((normal a b c 0*d 0+normal a b c 1*d 1+normal a b c 2*d 2 : ℤ) : ℝ) * x +
      (endTerm a b c d : ℝ) * y := by
  simp [volR,co,shift,endTerm,normal,minor]
  ring

set_option maxHeartbeats 4000000 in
lemma adjust_coeff (a b c d g : V) (p q r u : ℤ) :
    ∃ L M N : ℤ, ∀ x y z : ℝ,
      adjust (shift a x) (shift b x) (shift c x) (shift d y) (shift g z) p q r u =
        L * x + M * y + N * z := by
  let L := -p * (-endTerm c d g b + endTerm d g b c) +
    q * (-endTerm d a g c - endTerm g c d a) -
    r * (endTerm b g d a - endTerm g d a b) +
    u * (-endTerm b c g a + endTerm c g a b - endTerm g a b c)
  let M := p * endTerm g b c d + q * endTerm a g c d + r * endTerm a b g d
  let N := -p * endTerm b c d g + q * endTerm c d a g -
    r * endTerm d a b g + u * endTerm a b c g
  refine ⟨L,M,N,?_⟩
  intro x y z
  simp only [adjust,expand4,L,M,N]
  push_cast
  ring

end TLS14
