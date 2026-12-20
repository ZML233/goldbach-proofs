import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AlgwConsteltwodGaussianAndZsqrtnegtwoRamifiedParityLocks : (by
  classical
  exact
    (∀ p : GaussianInt, Prime p → Prime (p + ⟨6, 0⟩) → Odd (p.re + p.im)) ∧
    (∀ p : GaussianInt, Prime p → Prime (p + ⟨4, 2⟩) → Odd (p.re + p.im)) ∧
    (∀ p : GaussianInt, Prime p → Prime (p + ⟨2, 4⟩) → Odd (p.re + p.im)) ∧
    (∀ p : Zsqrtd (-2), Prime p → Prime (p + ⟨6, 0⟩) → Odd p.re) ∧
    (∀ p : Zsqrtd (-2), Prime p → Prime (p + ⟨0, 3⟩) → Odd p.re)) := by
  have small {d : ℤ} (hd : d < 0) (p u v : Zsqrtd d)
      (hp : Prime p) (hu : u.norm = 2) (he : p = u * v) :
      -1 ≤ p.re ∧ p.re ≤ 1 ∧ -1 ≤ p.im ∧ p.im ≤ 1 := by
    have pn := mt (Zsqrtd.norm_eq_zero_iff hd p).mp hp.ne_zero
    have pp := Zsqrtd.norm_nonneg hd.le p
    have ee := (congrArg Zsqrtd.norm he).trans (Zsqrtd.norm_mul u v)
    rw [hu] at ee
    have bound : p.norm ≤ 2 := by
      rcases hp.dvd_or_dvd (show p ∣ u * v from by rw [← he]) with ⟨r,hr⟩|⟨r,hr⟩
      · have H := (congrArg Zsqrtd.norm hr).trans (Zsqrtd.norm_mul p r)
        rw [hu] at H
        exact Int.le_of_dvd (by decide) ⟨r.norm,H⟩
      · have H := (congrArg Zsqrtd.norm hr).trans (Zsqrtd.norm_mul p r)
        have hv : 0 < v.norm := by omega
        have h := Int.le_of_dvd hv (show p.norm ∣ v.norm from ⟨r.norm,H⟩)
        omega
    rw [Zsqrtd.norm_def] at bound
    have neg : d ≤ -1 := by omega
    have e : p.re*p.re + p.im*p.im ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right neg (mul_self_nonneg p.im)]
    refine ⟨?_,?_,?_,?_⟩ <;> by_contra h <;>
      first
      | have h' : p.re ≤ -2 := by omega
        nlinarith [sq_nonneg p.im]
      | have h' : 2 ≤ p.re := by omega
        nlinarith [sq_nonneg p.im]
      | have h' : p.im ≤ -2 := by omega
        nlinarith [sq_nonneg p.re]
      | have h' : 2 ≤ p.im := by omega
        nlinarith [sq_nonneg p.re]
  have gauss (p : GaussianInt) (hp : Prime p) (h : Even (p.re + p.im)) :
      -1 ≤ p.re ∧ p.re ≤ 1 ∧ -1 ≤ p.im ∧ p.im ≤ 1 := by
    obtain ⟨j,hj⟩ := h
    apply small (by decide) p ⟨1,1⟩ ⟨j,p.im-j⟩ hp rfl
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega
  have two (p : Zsqrtd (-2)) (hp : Prime p) (h : Even p.re) :
      -1 ≤ p.re ∧ p.re ≤ 1 ∧ -1 ≤ p.im ∧ p.im ≤ 1 := by
    obtain ⟨j,hj⟩ := h
    apply small (by decide) p ⟨0,1⟩ ⟨p.im,-j⟩ hp rfl
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    intro p hp hq
    by_contra hn
    have h := Int.not_odd_iff_even.mp hn
    first
    | have a := gauss p hp h
      have b := gauss _ hq (by
        obtain ⟨j,hj⟩ := h
        simp only [Zsqrtd.re_add,Zsqrtd.im_add]
        exact ⟨j+3,by omega⟩)
      simp only [Zsqrtd.re_add,Zsqrtd.im_add] at b
      omega
    | have a := two p hp h
      have b := two _ hq (by
        obtain ⟨j,hj⟩ := h
        simp only [Zsqrtd.re_add]
        first | exact ⟨j+3,by omega⟩ | exact ⟨j,by omega⟩)
      simp only [Zsqrtd.re_add,Zsqrtd.im_add] at b
      omega

