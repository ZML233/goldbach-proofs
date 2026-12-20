import Mathlib

namespace Odd57Excision

open Zsqrtd

lemma exclude {d l : ℤ} (hd : d < 0) (hl : 1 < l) (hld : l * l ≤ -d)
    (p a : Zsqrtd d) (hp : Prime p) (ha : a.im = 1)
    (ha2 : (l : Zsqrtd d) ∣ a * a) (h : (l : Zsqrtd d) ∣ p * p) : False := by
  have hpos : 0 < p.norm := lt_of_le_of_ne (Zsqrtd.norm_nonneg hd.le p)
    (Ne.symm (mt (norm_eq_zero_iff hd p).mp hp.ne_zero))
  have hpl : p ∣ (l : Zsqrtd d) := by
    obtain ⟨q,hq⟩ := h
    have hdiv : p ∣ (l : Zsqrtd d) * q := ⟨p,hq.symm⟩
    rcases hp.dvd_or_dvd hdiv with hlp | ⟨r,hr⟩
    · exact hlp
    rw [hr, mul_left_comm] at hq
    have he : p = (l : Zsqrtd d) * r := by
      have hz : p * (p - (l : Zsqrtd d) * r) = 0 := by rw [mul_sub, ← hq, sub_self]
      apply sub_eq_zero.mp
      apply (norm_eq_zero_iff hd _).mp
      have hzn := congrArg Zsqrtd.norm hz
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at hzn
      exact (mul_eq_zero.mp hzn).resolve_left hpos.ne'
    rcases hp.dvd_or_dvd (show p ∣ (l : Zsqrtd d) * r from ⟨1,by rw [← he,mul_one]⟩) with hlp | ⟨t,ht⟩
    · exact hlp
    have hen := congrArg Zsqrtd.norm he
    rw [ht, Zsqrtd.norm_mul, Zsqrtd.norm_intCast, Zsqrtd.norm_mul] at hen
    have hh : p.norm * (1 - l * l * t.norm) = 0 := by
      linear_combination hen
    have h1 := (mul_eq_zero.mp hh).resolve_left hpos.ne'
    have h2 := Zsqrtd.norm_nonneg hd.le t
    have h3 : 1 < l * l := by nlinarith
    rcases eq_or_lt_of_le h2 with h0|h0
    · rw [← h0, mul_zero] at h1
      omega
    · nlinarith
  have hpa : p ∣ a := (hp.dvd_or_dvd (hpl.trans ha2)).elim id id
  by_cases hi : p.im = 0
  · obtain ⟨t,ht⟩ := hpa
    rw [ht, im_mul, hi, zero_mul, add_zero] at ha
    apply hp.not_isUnit
    apply isUnit_iff_dvd_one.mpr
    refine ⟨⟨t.im,0⟩, ?_⟩
    apply Zsqrtd.ext
    · simpa [re_mul,hi] using ha.symm
    · simp [im_mul,hi]
  obtain ⟨t,ht⟩ := hpl
  have hn := congrArg Zsqrtd.norm ht
  rw [Zsqrtd.norm_intCast, Zsqrtd.norm_mul] at hn
  have hpn : l * l ≤ p.norm := by
    rw [Zsqrtd.norm_def]
    have hs : 1 ≤ p.im * p.im := by
      have hsq : 0 < p.im * p.im := mul_self_pos.mpr hi
      omega
    nlinarith [mul_le_mul_of_nonpos_left hs hd.le, sq_nonneg p.re]
  have htu : IsUnit t := by
    apply (norm_eq_one_iff' hd.le _).mp
    have htn := Zsqrtd.norm_nonneg hd.le t
    have hll : 0 < l * l := by positivity
    nlinarith
  have hla : (l : Zsqrtd d) ∣ a := by
    rw [ht,mul_comm,htu.mul_left_dvd]
    exact hpa
  have hi' := ((intCast_dvd l a).mp hla).2
  rw [ha] at hi'
  exact (not_le.mpr hl) (Int.le_of_dvd (by decide) hi')

end Odd57Excision


theorem Conjectures.Goldbach.AlgwCondorderOddConductorsFiveAndSevenExcision : (by
  classical
  exact
    (∀ p : Zsqrtd (-49), Prime p → Odd (p.re + p.im) ∧ ¬ (7 ∣ p.re)) ∧
    (∀ p : Zsqrtd (-75), Prime p → Odd (p.re + p.im) ∧ ¬ (5 ∣ p.re)) ∧
    (∀ p q : Zsqrtd (-75), Prime p → Prime q → Even ((p + q).re + (p + q).im))) := by
  have h49 : ∀ p : Zsqrtd (-49), Prime p → Odd (p.re + p.im) ∧ ¬ (7 ∣ p.re) := by
    intro p hp
    constructor
    · by_contra h
      rw [Int.odd_iff] at h
      have he : 2 ∣ p.re + p.im := by omega
      obtain ⟨k,hk⟩ := he
      apply Odd57Excision.exclude (l := 2) (by decide) (by decide) (by decide) p ⟨1,1⟩ hp rfl
      · rw [Zsqrtd.intCast_dvd]
        decide
      rw [Zsqrtd.intCast_dvd, Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor
      · refine ⟨k * (p.re - p.im) - 24 * p.im * p.im, ?_⟩
        linear_combination (p.re - p.im) * hk
      · exact ⟨p.re * p.im, by ring⟩
    · rintro ⟨k,hk⟩
      apply Odd57Excision.exclude (l := 7) (by decide) (by decide) (by decide) p ⟨0,1⟩ hp rfl
      · rw [Zsqrtd.intCast_dvd]
        decide
      rw [Zsqrtd.intCast_dvd, Zsqrtd.re_mul, Zsqrtd.im_mul, hk]
      exact ⟨⟨7*k*k-7*p.im*p.im, by ring⟩, ⟨2*k*p.im, by ring⟩⟩
  have h75 : ∀ p : Zsqrtd (-75), Prime p → Odd (p.re + p.im) ∧ ¬ (5 ∣ p.re) := by
    intro p hp
    constructor
    · by_contra h
      rw [Int.odd_iff] at h
      have he : 2 ∣ p.re + p.im := by omega
      obtain ⟨k,hk⟩ := he
      apply Odd57Excision.exclude (l := 2) (by decide) (by decide) (by decide) p ⟨1,1⟩ hp rfl
      · rw [Zsqrtd.intCast_dvd]
        decide
      rw [Zsqrtd.intCast_dvd, Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor
      · refine ⟨k * (p.re - p.im) - 37 * p.im * p.im, ?_⟩
        linear_combination (p.re - p.im) * hk
      · exact ⟨p.re * p.im, by ring⟩
    · rintro ⟨k,hk⟩
      apply Odd57Excision.exclude (l := 5) (by decide) (by decide) (by decide) p ⟨0,1⟩ hp rfl
      · rw [Zsqrtd.intCast_dvd]
        decide
      rw [Zsqrtd.intCast_dvd, Zsqrtd.re_mul, Zsqrtd.im_mul, hk]
      exact ⟨⟨5*k*k-15*p.im*p.im, by ring⟩, ⟨2*k*p.im, by ring⟩⟩
  refine ⟨h49,h75,?_⟩
  intro p q hp hq
  rw [Zsqrtd.re_add, Zsqrtd.im_add, Int.even_iff]
  have h1 := Int.odd_iff.mp (h75 p hp).1
  have h2 := Int.odd_iff.mp (h75 q hq).1
  omega
