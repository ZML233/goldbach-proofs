import Mathlib

theorem Conjectures.Goldbach.AlgwCondorderCompositeConductorSixDoubleExcision : (by
  classical
  exact
    (∀ p : Zsqrtd (-36), Prime p → Odd p.re ∧ ¬ (3 ∣ p.re)) ∧
    (∀ p q : Zsqrtd (-36), Prime p → Prime q → Even (p + q).re) ∧
    (∀ u : ℤ, Even u → ∃ a₁ a₂ : ℤ,
      Odd a₁ ∧ ¬ (3 ∣ a₁) ∧ Odd a₂ ∧ ¬ (3 ∣ a₂) ∧ a₁ + a₂ = u)) := by
  have cancel (p x y : Zsqrtd (-36)) (hp : Prime p) (h : p*x = p*y) : x = y := by
    have hz : p * (x-y) = 0 := by rw [mul_sub, h, sub_self]
    apply sub_eq_zero.mp
    apply (Zsqrtd.norm_eq_zero_iff (by decide : (-36 : ℤ) < 0) _).mp
    have ha := congrArg Zsqrtd.norm hz
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_left fun he =>
      hp.ne_zero ((Zsqrtd.norm_eq_zero_iff (by decide : (-36 : ℤ) < 0) _).mp he)
  have exclude (p : Zsqrtd (-36)) (hp : Prime p) (r : ℤ)
      (hbig : 1 < r) (hs : r*r ∣ (-36 : ℤ)) (hd : r ∣ p.re) : False := by
    let a : Zsqrtd (-36) := Zsqrtd.sqrtd
    have hr : r ∣ (-36 : ℤ) := dvd_trans (dvd_mul_right r r) hs
    have ha : ¬ (r : Zsqrtd (-36)) ∣ a := by
      rw [Zsqrtd.intCast_dvd]
      intro h
      have h1 : r ∣ (1 : ℤ) := h.2
      exact (show ¬ r ≤ 1 by omega) (Int.le_of_dvd (by decide) h1)
    have hpa : (r : Zsqrtd (-36)) ∣ p*a := by
      rw [Zsqrtd.intCast_dvd]
      simpa [a] using And.intro (dvd_mul_of_dvd_left hr p.im) hd
    obtain ⟨w,hw⟩ := hpa
    have hpr : p ∣ (r : Zsqrtd (-36)) := by
      rcases hp.dvd_or_dvd (show p ∣ (r : Zsqrtd (-36))*w from ⟨a,hw.symm⟩) with h|⟨t,ht⟩
      · exact h
      · exact False.elim (ha ⟨t, cancel p _ _ hp (by rw [hw,ht]; ring)⟩)
    have haa : (r : Zsqrtd (-36)) ∣ a*a := by
      rw [Zsqrtd.intCast_dvd]
      simpa [a] using hr
    have hdiv := hp.dvd_or_dvd (hpr.trans haa)
    obtain ⟨c,hc⟩ := hdiv.elim id id
    obtain ⟨b,hb⟩ := hpr
    have hba : (r : Zsqrtd (-36)) ∣ b*a :=
      ⟨c,by rw [hb,hc]; ring⟩
    have hbr : r ∣ b.re := by simpa [a] using ((Zsqrtd.intCast_dvd r _).mp hba).2
    have hrr : r*r ∣ r := by
      have he := congrArg Zsqrtd.re hb
      rw [Zsqrtd.re_intCast, Zsqrtd.re_mul] at he
      have htmp : r*r ∣ p.re * b.re + -36 * p.im * b.im := (dvd_add (mul_dvd_mul hd hbr) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _))
      rw [← he] at htmp
      exact htmp
    have hh := Int.le_of_dvd (by omega : 0 < r) hrr
    nlinarith
  have H (p : Zsqrtd (-36)) (hp : Prime p) : Odd p.re ∧ ¬ (3 ∣ p.re) := by
    have h2 : ¬ 2 ∣ p.re := exclude p hp 2 (by decide) (by decide)
    exact ⟨Int.odd_iff.mpr (by omega), exclude p hp 3 (by decide) (by decide)⟩
  refine ⟨H, ?_, ?_⟩
  · intro p q hp hq
    exact (H p hp).1.add_odd (H q hq).1
  · intro u hu
    rw [Int.even_iff] at hu
    by_cases h : 3 ∣ u-1
    · refine ⟨-1,u+1,by decide,by decide,Int.odd_iff.mpr (by omega),by omega,by omega⟩
    · refine ⟨1,u-1,by decide,by decide,Int.odd_iff.mpr (by omega),h,by omega⟩
