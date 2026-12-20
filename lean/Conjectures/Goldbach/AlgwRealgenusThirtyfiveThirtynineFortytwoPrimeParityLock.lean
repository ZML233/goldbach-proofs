import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma realLockNorm (d : ℤ) (m : ℕ) (hm : 0 < m) (hd : d % (m:ℤ) = 0)
    (hs : ∀ a : Fin m, ((a.val:ℤ) * a.val) % m ≠ 2 % (m:ℤ) ∧
      ((a.val:ℤ) * a.val) % m ≠ (-2) % (m:ℤ)) (p : Zsqrtd d) : p.norm.natAbs ≠ 2 := by
  have lo := Int.emod_nonneg p.re (show (m:ℤ) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos p.re (show 0 < (m:ℤ) by omega)
  let a : Fin m := ⟨(p.re % (m:ℤ)).toNat, by omega⟩
  have ha : (a.val:ℤ) = p.re % (m:ℤ) := Int.toNat_of_nonneg lo
  have eq : p.norm % (m:ℤ) = ((a.val:ℤ) * a.val) % m := by
    rw [ha,Zsqrtd.norm_def,Int.sub_emod,Int.mul_emod (d*p.im),Int.mul_emod d,hd]
    simp only [zero_mul,Int.zero_emod,sub_zero,Int.emod_emod]
    exact Int.mul_emod _ _ _
  obtain ⟨h1,h2⟩ := hs a
  rw [← eq] at h1 h2
  intro h
  have e : p.norm = 2 ∨ p.norm = -2 := by omega
  rcases e with u|u
  · exact h1 (by rw [u])
  · exact h2 (by rw [u])

private lemma realLockOdd (d e m : ℤ) (dm : d = e*e + 2*m) (ns : ∀ n : ℤ, d ≠ n*n)
    (h2 : ∀ p : Zsqrtd d, p.norm.natAbs ≠ 2)
    (p : Zsqrtd d) (hp : Prime p) : ¬ (2 : ℤ) ∣ p.re + e*p.im := by
  rintro ⟨k,hk⟩
  have hn := mt (Zsqrtd.norm_eq_zero ns p).mp hp.ne_zero
  let t : Zsqrtd d := ⟨e,1⟩
  have no : ¬ (2 : Zsqrtd d) ∣ t := by
    rintro ⟨v,h⟩
    have hi := congrArg Zsqrtd.im h
    change 1 = 2*v.im + 0*v.re at hi
    omega
  let x : Zsqrtd d := ⟨e*k + m*p.im,k⟩
  have hx : p*t = 2*x := by
    ext
    · change p.re*e+d*p.im*1 = 2*(e*k + m*p.im) + d*0*k
      linarith only [congrArg (fun r : ℤ => r*p.im) dm, congrArg (fun r : ℤ => r*e) hk]
    · change p.re*1+p.im*e = 2*k+0*(e*k + m*p.im)
      linarith
  apply no
  rcases hp.dvd_or_dvd (show p ∣ 2*x from ⟨t,hx.symm⟩) with h|h
  · have hsq : p ∣ t*t := by
      refine h.trans ⟨⟨e*e+m,e⟩,?_⟩
      ext
      · change e*e + d*1*1 = 2*(e*e+m) + d*0*e
        linarith
      · change e*1+1*e = 2*e+0*(e*e+m)
        ring
    have ht : p ∣ t := (hp.dvd_or_dvd hsq).elim id id
    obtain ⟨v,hv⟩ := h
    have hn2 : (2 : Zsqrtd d).norm = 4 := by
      change 2*2-d*0*0 = (4:ℤ)
      ring
    rw [hv,Zsqrtd.norm_mul] at hn2
    have hn4 := congrArg Int.natAbs hn2
    rw [Int.natAbs_mul] at hn4
    change p.norm.natAbs * v.norm.natAbs = 4 at hn4
    have hne := mt (Zsqrtd.norm_eq_one_iff (x := p)).mp hp.not_isUnit
    have hp3 : 3 ≤ p.norm.natAbs := by have := h2 p; omega
    have hv1 : v.norm.natAbs = 1 := by
      by_contra h'
      have : v.norm.natAbs = 0 ∨ 2 ≤ v.norm.natAbs := by omega
      rcases this with u|u
      · rw [u,mul_zero] at hn4
        omega
      · have h6 := Nat.mul_le_mul hp3 u
        omega
    obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp (Zsqrtd.norm_eq_one_iff.mp hv1)
    apply dvd_trans _ ht
    refine ⟨w,?_⟩
    rw [hv,mul_assoc,← hw,mul_one]
  · obtain ⟨v,hv⟩ := h
    refine ⟨v,sub_eq_zero.mp ?_⟩
    apply (Zsqrtd.norm_eq_zero ns _).mp
    apply (mul_eq_zero.mp (show p.norm * (t - 2*v).norm = 0 from ?_)).resolve_left hn
    rw [← Zsqrtd.norm_mul, mul_sub,hx,hv, show p * (2*v) = 2*(p*v) by ring,
        sub_self,Zsqrtd.norm_zero]

private lemma realLockNonSquare (d k : ℤ) (h1 : k*k < d) (h2 : d < (k+1)*(k+1)) :
    ∀ n : ℤ, d ≠ n*n := by
  intro n
  have h : n ≤ -(k+1) ∨ (-k ≤ n ∧ n ≤ k) ∨ k+1 ≤ n := by omega
  rcases h with u|⟨u,v⟩|u
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ k-n by omega) (show 0 ≤ k+n by omega)]
  · nlinarith

theorem Conjectures.Goldbach.AlgwRealgenusThirtyfiveThirtynineFortytwoPrimeParityLock : (by
  classical
  exact
    (∀ p q : Zsqrtd 35, Prime p → Prime q → Even ((p + q).re + (p + q).im)) ∧
    (∀ p q : Zsqrtd 39, Prime p → Prime q → Even ((p + q).re + (p + q).im)) ∧
    (∀ p q : Zsqrtd 42, Prime p → Prime q → Even (p + q).re)) := by
  refine ⟨?_,?_,?_⟩
  · intro p q hp hq
    have H := realLockOdd 35 1 17 (by decide) (realLockNonSquare 35 5 (by decide) (by decide))
      (realLockNorm 35 5 (by decide) (by decide) (by decide))
    have a := H p hp
    have b := H q hq
    rw [Zsqrtd.re_add,Zsqrtd.im_add]
    exact ⟨(p.re+q.re+(p.im+q.im))/2,by omega⟩
  · intro p q hp hq
    have H := realLockOdd 39 1 19 (by decide) (realLockNonSquare 39 6 (by decide) (by decide))
      (realLockNorm 39 13 (by decide) (by decide) (by decide))
    have a := H p hp
    have b := H q hq
    rw [Zsqrtd.re_add,Zsqrtd.im_add]
    exact ⟨(p.re+q.re+(p.im+q.im))/2,by omega⟩
  · intro p q hp hq
    have H := realLockOdd 42 0 21 (by decide) (realLockNonSquare 42 6 (by decide) (by decide))
      (realLockNorm 42 21 (by decide) (by decide) (by decide))
    have a := H p hp
    have b := H q hq
    rw [Zsqrtd.re_add]
    exact ⟨(p.re+q.re)/2,by omega⟩
