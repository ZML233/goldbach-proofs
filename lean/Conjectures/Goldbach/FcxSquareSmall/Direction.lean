import Conjectures.Goldbach.FcxSquareSmall.Reduced

/-
SPDX-License-Identifier: Apache-2.0
A short congruence witness forces the distinguished direction.
-/

namespace SquareSmall

lemma coprime_add_power {n a b : ℤ} (h : IsCoprime n a) {k : ℕ} (hb : n ∣ b^k) (c : ℤ) :
    IsCoprime n (a+b*c) := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hn hc
  have h₁ := Int.natCast_dvd.mpr hn
  have h₂ := Int.natCast_dvd.mp (h₁.trans hb)
  rw [Int.natAbs_pow] at h₂
  have h₃ := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h₂)
  have h₄ := (dvd_add_left (dvd_mul_of_dvd_left h₃ c)).mp (Int.natCast_dvd.mpr hc)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hn
    (Int.isCoprime_iff_nat_coprime.mp h))) (Int.natCast_dvd.mp h₄)

def Modular (z D n F H : ℤ) : Prop :=
  (n ∣ D ∧ n ∣ F ∧ IsCoprime n (3*H)) ∨
  (9 ∣ z ∧ 3*n ∣ D ∧ 3*n ∣ F ∧ IsCoprime n H)

def Short (neg : Bool) (z D n F H : ℤ) : Prop :=
  2*D^2 * (|H|^3 + if neg then 0 else 2*z*F^2) < z^2*n^6

def Cert (neg : Bool) (z D : ℤ) (g : Form) (r s n : ℤ) : Prop :=
  IsCoprime r s ∧ |g.F r s| ≠ D ∧
  Modular z D n (g.F r s) (g.H r s) ∧ Short neg z D n (g.F r s) (g.H r s)

namespace Initial
variable {neg : Bool} {z D n u v : ℤ} {f : Form}

lemma congruence (hi : Initial neg z D f) (hn : n ∣ D) (hF : n ∣ f.F u v) :
    n ∣ v*(3*f.A*f.H u v + 4*f.disc*v^2) := by
  rw [← Form.T_eq]
  apply (hi.cpJ.of_isCoprime_of_dvd_left hn).dvd_of_dvd_mul_left
  have ha : n ∣ f.a := hi.ha.symm ▸ hn
  apply (dvd_add_right (dvd_mul_of_dvd_left ha (f.S u v))).mp
  rw [← Form.cubic hi.good]
  exact dvd_mul_of_dvd_right hF _

lemma divide (hi : Initial neg z D f) (h : Modular z D n (f.F u v) (f.H u v)) :
    n ∣ v := by
  obtain ⟨k,hk,_⟩ := hi.pow
  have hd : D ∣ f.disc^k := by
    rw [hk,hi.hd]
    split
    · exact pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl _)) _
    exact dvd_refl _
  rcases h with ⟨hn,hF,hc⟩|⟨h₉,hn,hF,hc⟩
  · apply IsCoprime.dvd_of_dvd_mul_right _ (hi.congruence hn hF)
    have h₁ := (hi.cpA.of_isCoprime_of_dvd_left hn).mul_right hc
    convert coprime_add_power h₁ (hn.trans hd) (4*v^2) using 1
    ring
  have ht : n ∣ D := (dvd_mul_left _ _).trans hn
  have h₀ : (9:ℤ) ∣ f.disc := by rw [hi.hd]; split <;> simp [h₉]
  obtain ⟨b,hb⟩ := h₀
  have hx : n ∣ (3*b)^(2*k) := by
    rw [pow_mul]
    exact (ht.trans hd).trans (pow_dvd_pow_of_dvd ⟨b,by rw [hb]; ring⟩ _)
  have h₁ := (hi.cpA.of_isCoprime_of_dvd_left ht).mul_right hc
  have hh := hi.congruence hn hF
  rw [hb,show v*(3*f.A*f.H u v + 4*(9*b)*v^2) =
    3*(v*(f.A*f.H u v + 3*b*(4*v^2))) by ring] at hh
  exact (coprime_add_power h₁ hx (4*v^2)).dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp hh)

lemma negative_height (hi : Initial true z D f) (u v : ℤ) :
    z^2*v^6 ≤ 2*D^2*|f.H u v|^3 := by
  have hz := hi.hz
  have h := f.hess u v
  rw [hi.hd,ite_eq_left rfl] at h
  have h₁ : z*v^2 ≤ f.A*|f.H u v| :=
    le_trans (show z*v^2 ≤ f.A*f.H u v by linarith [sq_nonneg (f.h u v)])
      (mul_le_mul_of_nonneg_left (le_abs_self _) (show 0 < f.A from hi.size.1).le)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
  apply (mul_le_mul_iff_left₀ hz).mp
  linarith only [h₂,mul_le_mul_of_nonneg_right (show f.A^3 ≤ 2*z*D^2 from hi.size.2)
    (show 0 ≤ |f.H u v|^3 by positivity)]

lemma positive_height (hi : Initial false z D f) (u v : ℤ) :
    z^2*v^6 ≤ 2*D^2*(|f.H u v|^3+2*z*(f.F u v)^2) := by
  have hz := hi.hz
  have h := Form.transfer hi.good hi.hA u v
  rw [hi.ha,hi.hd,ite_eq_right (by decide)] at h
  have ht : z^2*v^6 ≤ (f.T u v)^2 := by
    rw [Form.T,hi.hd,ite_eq_right (by decide)]
    have hl : 0 ≤ (f.h u v)^2 * v^2 * (9*(f.h u v)^2+6*z*v^2) := by positivity
    linarith only [hl]
  have hx : f.J^2 ≤ z*D^2 := hi.size
  have hh : (f.H u v)^3 ≤ |f.H u v|^3 := by
    rw [← abs_pow]
    exact le_abs_self _
  linarith only [h,ht,sq_nonneg (f.T u v - 2*f.J*f.F u v),
    mul_le_mul_of_nonneg_left hh (sq_nonneg D),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (f.F u v)),
    show 0 ≤ z*D^2*(f.F u v)^2 by positivity]

theorem no_cert (hi : Initial neg z D f) (hc : Cert neg z D f u v n) : False := by
  obtain ⟨hc,hne,hm,hs⟩ := hc
  have hn := hi.divide hm
  by_cases hv : v = 0
  · rw [hv] at hc hne
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero _))
    have hD := hi.hD
    rcases hu with h|h <;> simp [Form.F,h,hi.ha,abs_of_pos hD] at hne
  have he := Int.natAbs_le_of_dvd_ne_zero hn hv
  have h₁ : n^6 ≤ v^6 := by
    have hh : |n| ≤ |v| := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
      exact_mod_cast he
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 6
    simpa only [show (6:ℕ)=2*3 from rfl,pow_mul,sq_abs] using hh'
  have hh := mul_le_mul_of_nonneg_left h₁ (sq_nonneg z)
  apply (not_lt_of_ge hh)
  apply lt_of_le_of_lt _ hs
  cases neg
  · exact hi.positive_height u v
  simpa using hi.negative_height u v

end Initial

theorem Represents.no_cert {neg : Bool} {z D i j n : ℤ} {g : Form}
    (h : Represents neg z D g) (hc : Cert neg z D g i j n) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := h
  rw [Cert,Form.move_F,Form.move_H hi.good hd] at hc
  exact hi.no_cert (u:=u*i+r*j) (v:=v*i+s*j) (n:=n) ⟨coprime_transform hd hc.1,hc.2⟩

end SquareSmall
