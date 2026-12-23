import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMOrbit

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane Matrix Modular
open scoped MatrixGroups Classical
noncomputable section
namespace CMJ

variable {d p : ℕ} {z w : ℍ} {a b c : ℤ} {s : Finset ℕ}

theorem Primitive.no_prime (h : Primitive a b c) (hp : p.Prime)
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : (p : ℤ) ∣ c) : False := by
  have cast {u : ℤ} (hu : (p : ℤ) ∣ u) : p ∣ u.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hu
  apply hp.not_dvd_one
  unfold Primitive at h
  rw [← h, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  exact ⟨⟨cast ha, cast hb⟩, cast hc⟩

theorem Primitive.swap (h : Primitive a b c) : Primitive c (-b) a := by
  simpa only [Primitive, Int.natAbs_neg, Nat.gcd_assoc, Nat.gcd_left_comm, Nat.gcd_comm] using h

theorem Primitive.local_choice (h : Primitive a b c) (h2 : (2 : ℤ) ∣ c → (2 : ℤ) ∣ a)
    (hp : p.Prime) : ∃ t : ℕ, ¬ (p : ℤ) ∣ a * (t : ℤ)^2 + b * t + c := by
  by_contra! bad
  have hc : (p : ℤ) ∣ c := by simpa using bad 0
  have hab : (p : ℤ) ∣ a + b := by simpa using dvd_sub (bad 1) hc
  suffices ha : (p : ℤ) ∣ a from
    h.no_prime hp ha (by simpa using dvd_sub hab ha) hc
  by_cases ep : p = 2
  · subst p
    exact_mod_cast h2 (by exact_mod_cast hc)
  have htwo : (p : ℤ) ∣ 2 * a := by
    have hr := dvd_sub (dvd_sub (bad 2) hc) (dvd_mul_of_dvd_right hab 2)
    norm_num at hr
    convert hr using 1
    ring
  rcases Int.Prime.dvd_mul hp htwo with he|ha
  · exact (ep ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using he))).elim
  · exact Int.natAbs_dvd_natAbs.mp (by simpa using ha)

theorem Primitive.avoid (h : Primitive a b c) (h2 : (2 : ℤ) ∣ c → (2 : ℤ) ∣ a)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ k : ℤ, ∀ p ∈ s, ¬(p : ℤ) ∣ a*k^2 + b*k + c := by
  choose! t ht using fun p hp => h.local_choice h2 (hs p hp)
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset t id s (fun p hp => (hs p hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)
  refine ⟨k, fun p hp hdiv => ht p hp ?_⟩
  have e : (k : ℤ) ≡ ↑(t p) [ZMOD ↑p] := Int.natCast_modEq_iff.mpr (hk p hp)
  exact ((((e.pow 2).mul_left a).add (e.mul_left b)).add_right c).dvd_iff.mp hdiv

theorem Form.avoid_aux (h : Form d z a b c) (prim : Primitive a b c)
    (h2 : (2 : ℤ) ∣ c → (2 : ℤ) ∣ a) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ (w : ℍ) (n : ℕ) (B C : ℤ), Form d w n B C ∧
      jInvariant z = jInvariant w ∧ ∀ p ∈ s, ¬p ∣ n := by
  obtain ⟨k,hk⟩ := prim.avoid h2 hs
  obtain ⟨u,hu,ej⟩ := h.shear k
  obtain ⟨v,hv,ej'⟩ := hu.swap
  let A := a*k^2 + b*k + c
  have ha : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hv.pos.le
  refine ⟨v,A.natAbs,-(b + 2*a*k),a,?_,ej.trans ej',fun p hp hdiv => hk p hp ?_⟩
  · rw [ha]
    exact hv
  · exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hdiv)

theorem Form.avoid (h : Form d z a b c) (prim : Primitive a b c)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ (w : ℍ) (n : ℕ) (B C : ℤ), Form d w n B C ∧
      jInvariant z = jInvariant w ∧ ∀ p ∈ s, ¬p ∣ n := by
  by_cases h2 : (2 : ℤ) ∣ c → (2 : ℤ) ∣ a
  · exact h.avoid_aux prim h2 hs
  obtain ⟨u,hu,hj⟩ := h.swap
  obtain ⟨w,n,B,C,hw,ej,avoid⟩ := hu.avoid_aux prim.swap (by tauto) hs
  exact ⟨w,n,B,C,hw,hj.trans ej,avoid⟩

theorem Form.bound (h : Form d z a b c) (ha : 1 < a)
    (ej : jInvariant z = jInvariant (principal d)) : (d : ℤ) ≤ 4*a := by
  obtain ⟨g,hg⟩ := jInvariant_eq_iff.mp ej
  let u := g.1 1 0
  let v := g.1 1 1
  let D := Complex.normSq ((u : ℂ)*z+v)
  have hd : D ≠ 0 := (Complex.normSq_pos.mpr
    (denom_ne_zero_of_det_pos (show 0 < g.1.det by simp) z)).ne'
  have he : (principal d).im = z.im / D := by
    rw [← hg, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  have unit : (a : ℝ)*D = 1 := by
    rw [principal_im h.dpos, ← h.im, eq_div_iff hd] at he
    apply mul_left_cancel₀ z.im_pos.ne'
    linear_combination he
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hD : D = ((u : ℝ)*z.re+v)^2 + ((u : ℝ)*z.im)^2 := by
    simp [D, Complex.normSq_apply, sq]
  have hu : u ≠ 0 := by
    intro hzero
    rw [hzero] at hD
    simp at hD
    have hv : v ≠ 0 := by intro e; simp [e] at hD; simp [hD] at unit
    have v1 : 1 ≤ v^2 := by rcases hv.lt_or_gt with hn|hn <;> nlinarith
    have h1 : 1 ≤ (v : ℝ)^2 := by exact_mod_cast v1
    rw [hD] at unit
    nlinarith
  have u1 : 1 ≤ u^2 := by rcases hu.lt_or_gt with hn|hn <;> nlinarith
  have h1 : 1 ≤ (u : ℝ)^2 := by exact_mod_cast u1
  have him : z.im ^ 2 ≤ D := by
    rw [hD,mul_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) h1).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hle : (d : ℝ) ≤ 4 * a := by
    rw [← Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity), ← h.im]
    calc _ ≤ (2 * (a : ℝ))^2 * D := by rw [mul_pow]; gcongr
         _ = 4 * a := by linear_combination 4 * (a : ℝ) * unit
  exact_mod_cast hle

end CMJ
