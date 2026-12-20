import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

theorem Conjectures.Goldbach.AlgwImaggenusEvenDThirtyeightFortysixSixtyfiveParityLock : (by
  classical
  exact
    (∀ d : ℕ, 3 ≤ d → Even d → ∀ p q : Zsqrtd (-(d : ℤ)),
      Prime p → Prime q → Even (p + q).re) ∧
    (∀ z : Zsqrtd (-38), z.re ^ 2 + 38 * z.im ^ 2 ≠ 2 ∧ z.re ^ 2 + 38 * z.im ^ 2 ≠ 3) ∧
    (∀ z : Zsqrtd (-65), z.re ^ 2 + 65 * z.im ^ 2 ≠ 2 ∧ z.re ^ 2 + 65 * z.im ^ 2 ≠ 5)) := by
  -- The norm argument generalizes uctpexx-hs (cce422454), AntoImagGenusZnegThirtyFourGroupParityLock.
  -- Multiplication by the square root handles every even d, including multiples of four.
  have small (x y D : ℤ) (hd : 4 ≤ D) :
      x ^ 2 + D * y ^ 2 = 0 ∨ x ^ 2 + D * y ^ 2 = 1 ∨ 4 ≤ x ^ 2 + D * y ^ 2 := by
    by_cases hy : y = 0
    · rw [hy]; norm_num
      by_cases h : -1 ≤ x ∧ x ≤ 1
      · obtain ⟨a,b⟩ := h
        interval_cases x <;> norm_num
      · right; right
        rcases lt_or_ge x (-1) with a|a
        · nlinarith
        · have : 2 ≤ x := by omega
          nlinarith
    · right; right
      have h : 1 ≤ y^2 := by rcases lt_or_gt_of_ne hy with b|b <;> nlinarith
      nlinarith [sq_nonneg x]
  refine ⟨?_, ?_, ?_⟩
  · rintro d hd ⟨m,hm⟩
    have hd4 : 4 ≤ (d : ℤ) := by omega
    have hd0 : -(d : ℤ) < 0 := by omega
    let two : Zsqrtd (-(d : ℤ)) := ⟨2,0⟩
    let r : Zsqrtd (-(d : ℤ)) := ⟨0,1⟩
    have no : ¬ two ∣ r := by
      rintro ⟨a,ha⟩
      have h := congrArg Zsqrtd.im ha
      simp [two,r,Zsqrtd.im_mul] at h
      omega
    have lock (p : Zsqrtd (-(d : ℤ))) (hp : Prime p) : Odd p.re := by
      have pn := mt (Zsqrtd.norm_eq_zero_iff hd0 p).mp hp.ne_zero
      have notwo : ¬ p ∣ two := by
        rintro ⟨a,ha⟩
        have hn := mt (Zsqrtd.norm_eq_one_iff' hd0.le p).mp hp.not_isUnit
        have hs : 4 ≤ p.norm := by
          have h := small p.re p.im d hd4
          rw [show p.re ^ 2 + (d:ℤ) * p.im ^ 2 = p.norm by rw [Zsqrtd.norm_def]; ring] at h
          omega
        have he : 4 = p.norm * a.norm := by
          rw [← Zsqrtd.norm_mul, ← ha, Zsqrtd.norm_def]
          simp [two]
        have hu : IsUnit a := by
          apply (Zsqrtd.norm_eq_one_iff' hd0.le a).mp
          rcases lt_or_ge a.norm 1 with h|h
          · have : a.norm ≤ 0 := by omega
            nlinarith
          · by_contra hh
            have : 2 ≤ a.norm := by omega
            nlinarith
        have hdv : p ∣ r * r := by
          refine dvd_trans (show p ∣ two from ⟨a,ha⟩) ⟨⟨-(m:ℤ),0⟩,?_⟩
          ext <;> simp [two,r,Zsqrtd.re_mul,Zsqrtd.im_mul]
          omega
        have hr : p ∣ r := or_self_iff.mp (hp.dvd_or_dvd hdv)
        apply no
        rw [ha]
        exact (mul_dvd_mul_left p (show a ∣ 1 from hu.dvd)).trans (by simpa using hr)
      by_contra h
      obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp h
      let w : Zsqrtd (-(d : ℤ)) := ⟨-(m:ℤ)*p.im,k⟩
      have hw : two*w = p*r := by
        ext <;> simp [two,w,r,Zsqrtd.re_mul,Zsqrtd.im_mul,hk,hm] <;> ring
      obtain ⟨a,ha⟩ := (hp.dvd_or_dvd (show p ∣ two*w from ⟨r,hw⟩)).resolve_left notwo
      have hz : p * (r-two*a) = 0 := by rw [mul_sub,←hw,ha]; ring
      have he := congrArg Zsqrtd.norm hz
      rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at he
      exact no ⟨a,sub_eq_zero.mp ((Zsqrtd.norm_eq_zero_iff hd0 _).mp
        ((mul_eq_zero.mp he).resolve_left pn))⟩
    intro p q hp hq
    rw [Zsqrtd.re_add]
    exact (lock p hp).add_odd (lock q hq)
  · intro z
    have := small z.re z.im 38 (by decide)
    omega
  · intro z
    have := small z.re z.im 65 (by decide)
    refine ⟨by omega, ?_⟩
    by_cases h : z.im = 0
    · rw [h]; norm_num
      by_cases b : -2 ≤ z.re ∧ z.re ≤ 2
      · obtain ⟨l,u⟩ := b
        interval_cases z.re <;> norm_num
      · rcases lt_or_ge z.re (-2) with a|a
        · nlinarith
        · have : 3 ≤ z.re := by omega
          nlinarith
    · have h1 : 1 ≤ z.im^2 := by rcases lt_or_gt_of_ne h with b|b <;> nlinarith
      nlinarith [sq_nonneg z.re]
