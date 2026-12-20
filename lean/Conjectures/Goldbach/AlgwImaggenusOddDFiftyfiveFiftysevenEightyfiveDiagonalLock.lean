import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private theorem excludesSmall (a b d n : ℤ) (hd : n < d)
    (hn : n = 2 ∨ n = 3 ∨ n = 5) : a ^ 2 + d * b ^ 2 ≠ n := by
  intro h
  have hb : b = 0 := by
    by_contra hb
    have hb' : 1 ≤ b ^ 2 := by
      rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with h' | h' <;> nlinarith
    nlinarith [sq_nonneg a, mul_nonneg (show 0 ≤ d by omega) (sub_nonneg.mpr hb')]
  rw [hb] at h
  rcases (show a ≤ -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega)
    with ha | ha | ha | ha | ha | ha | ha
  · nlinarith [show n ≤ 5 by omega]
  · rw [ha] at h; norm_num at h; omega
  · rw [ha] at h; norm_num at h; omega
  · rw [ha] at h; norm_num at h; omega
  · rw [ha] at h; norm_num at h; omega
  · rw [ha] at h; norm_num at h; omega
  · nlinarith [show n ≤ 5 by omega]

private theorem oneDiagonal {d : ℕ} (hd : 3 ≤ d) (ho : Odd d)
    {p : Zsqrtd (-(d : ℤ))} (hp : Prime p) : (p.re + p.im) % 2 ≠ 0 := by
  intro he
  have hd' : -(d : ℤ) < 0 := by omega
  obtain ⟨k,hk⟩ := ho
  have hk' : (d : ℤ) = 2 * (k : ℤ) + 1 := by omega
  let t : Zsqrtd (-(d : ℤ)) := ⟨2,0⟩
  let u : Zsqrtd (-(d : ℤ)) := ⟨1,1⟩
  have htu : ¬ t ∣ u := by
    rintro ⟨z,hz⟩
    have h := congrArg Zsqrtd.re hz
    simp [t,u] at h
    omega
  have hpt : p ∣ t := by
    let m := (p.re + p.im) / 2
    have hm : p.re + p.im = 2 * m := by unfold m; omega
    let z : Zsqrtd (-(d : ℤ)) := ⟨m - ((k : ℤ) + 1) * p.im, m⟩
    have hz : p * u = t * z := by
      ext <;> simp [t,u,z] <;> nlinarith [congrArg (fun a : ℤ => a * p.im) hk']
    rcases hp.dvd_or_dvd (show p ∣ t * z from ⟨u,hz.symm⟩) with ht | ⟨w,hw⟩
    · exact ht
    exfalso
    apply htu
    refine ⟨w, sub_eq_zero.mp ((Zsqrtd.norm_eq_zero_iff hd' _).mp ?_)⟩
    have hzero : p * (u - t * w) = 0 := by
      rw [mul_sub,hz,hw,mul_left_comm t,sub_self]
    have hn := congrArg Zsqrtd.norm hzero
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left (mt (Zsqrtd.norm_eq_zero_iff hd' p).mp hp.ne_zero)
  have hpu : p ∣ u := by
    have hu : t ∣ u * u := by
      refine ⟨⟨-(k : ℤ), 1⟩, ?_⟩
      ext <;> simp [t,u] <;> omega
    exact (hp.dvd_or_dvd (hpt.trans hu)).elim id id
  have hpn : 3 ≤ p.norm := by
    have hn := Zsqrtd.norm_nonneg hd'.le p
    have hn0 := mt (Zsqrtd.norm_eq_zero_iff hd' p).mp hp.ne_zero
    have hn1 := mt (Zsqrtd.norm_eq_one_iff' hd'.le p).mp hp.not_unit
    have hn2 : p.norm ≠ 2 := by
      rw [Zsqrtd.norm_def]
      convert excludesSmall p.re p.im (d : ℤ) 2 (by omega) (Or.inl rfl) using 1
      ring
    omega
  obtain ⟨w,hw⟩ := hpt
  have hprod : p.norm * w.norm = 4 := by
    rw [← Zsqrtd.norm_mul, ← hw]
    norm_num [t,Zsqrtd.norm_def]
  have hw1 : w.norm = 1 := by
    have hw0 := Zsqrtd.norm_nonneg hd'.le w
    have hn : w.norm ≠ 0 := by intro h; rw [h,mul_zero] at hprod; omega
    by_contra h
    nlinarith [show 2 ≤ w.norm by omega]
  obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp ((Zsqrtd.norm_eq_one_iff' hd'.le w).mp hw1)
  apply htu
  exact dvd_trans (show t ∣ p from ⟨y, by rw [hw,mul_assoc,← hy,mul_one]⟩) hpu

theorem Conjectures.Goldbach.AlgwImaggenusOddDFiftyfiveFiftysevenEightyfiveDiagonalLock : (by
  classical
  exact
    (∀ d : ℕ, 3 ≤ d → Odd d → ∀ p q : Zsqrtd (-(d : ℤ)),
      Prime p → Prime q → Even ((p + q).re + (p + q).im)) ∧
    (∀ z : Zsqrtd (-57), z.re ^ 2 + 57 * z.im ^ 2 ≠ 3) ∧
    (∀ z : Zsqrtd (-85), z.re ^ 2 + 85 * z.im ^ 2 ≠ 5)) := by
  refine ⟨?_, fun z => excludesSmall z.re z.im 57 3 (by decide) (by decide),
    fun z => excludesSmall z.re z.im 85 5 (by decide) (by decide)⟩
  intro d hd ho p q hp hq
  have h₁ := oneDiagonal hd ho hp
  have h₂ := oneDiagonal hd ho hq
  refine ⟨(p.re + p.im + (q.re + q.im)) / 2, ?_⟩
  rw [Zsqrtd.re_add, Zsqrtd.im_add]
  omega
