import Conjectures.Goldbach.FcxSquareLarge.EndColumns

/-
SPDX-License-Identifier: Apache-2.0
For zero leading coefficient a large divisor of the discriminant is
coprime to the middle coefficient. This avoids enumerating the long
tails of the reduced columns.
-/
namespace EndGrid.Verify
open SquareSmall

variable {neg : Bool} {z b c : ℕ} {g : Form}

lemma bc_coprime (hg : Reduced neg z g) (ha : g.a = 0) :
    IsCoprime g.b g.c := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hb hc
  have hb' := Int.natCast_dvd.mpr hb
  have hc' := Int.natCast_dvd.mpr hc
  have h₁ : (p:ℤ) ∣ g.A := by simpa [Form.A,ha] using dvd_pow hb' (by decide : 2 ≠ 0)
  have h₂ : (p:ℤ) ∣ g.B := by
    have he : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
    by_cases ht : p=2
    · subst p
      obtain ⟨w,hw⟩ := hb'
      rw [hw,Nat.cast_ofNat,mul_assoc] at he
      rw [mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) he]
      exact dvd_mul_of_dvd_right hc' _
    have h : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    have hh : (p:ℤ) ∣ 2*g.B := by rw [he]; exact dvd_mul_of_dvd_left hb' _
    refine (h.dvd_or_dvd hh).resolve_left ?_
    have hs : ¬ p ∣ 2 := fun h' => ht ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left hp.ne_one)
    exact fun h' => hs (by exact_mod_cast h')
  have h₃ : (p:ℤ) ∣ g.C :=
    dvd_sub (dvd_pow hc' (by decide)) (dvd_mul_of_dvd_left hb' _)
  have hh := Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂))
    (Int.natCast_dvd.mp h₃)
  rw [hg.content] at hh
  exact hp.not_dvd_one hh

lemma split_part {u w : ℕ} (h : 4*w = b^2*u) (hc : u.Coprime b) :
    ∃ d, d ∣ w ∧ d.Coprime b ∧ w ≤ b^2*d := by
  have hu : u ∣ 4*w := by rw [h]; exact dvd_mul_left ..
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hu
  refine ⟨j,hj,hc.of_dvd_left (dvd_mul_left _ _),?_⟩
  have hm := Nat.mul_le_mul_left (b^2*j) (Nat.le_of_dvd (by decide : 0 < 4) hi)
  nlinarith only [h,hm]

lemma large_part (hz : Base neg z) (hg : Reduced neg z g)
    (ha : g.a = 0) (hb : g.b = b) :
    ∃ d, d ∣ z ∧ d.Coprime b ∧ z ≤ 3*b^2*d ∧ (3 ∣ d → 3*d ∣ z) := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : 4*g.disc = g.b^2*(4*g.b*g.e-3*g.c^2) := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  have hc := bc_coprime hg ha
  rw [hb] at hd hc
  have hh : 4*z = b^2*(4*(b:ℤ)*g.e-3*g.c^2).natAbs := by
    have he := congrArg Int.natAbs hd
    rw [hg.hd] at he
    split at he <;> simpa [Int.natAbs_mul,Int.natAbs_pow] using he
  by_cases h₃ : 3 ∣ z
  · obtain ⟨e',he⟩ := (hg.at3 (by exact_mod_cast h₃)).2
    let t : ℤ := 4*b*e'-g.c^2
    have ht : IsCoprime t b := by
      rw [show t=-(g.c^2)+(b:ℤ)*(4*e') by unfold t; ring]
      exact ((hc.symm.pow_left).neg_left).add_mul_left_left _
    have ht' : t.natAbs.Coprime b := by
      simpa [Int.isCoprime_iff_nat_coprime] using ht
    rw [he,show 4*(b:ℤ)*(3*e')-3*g.c^2=3*t by unfold t; ring,Int.natAbs_mul] at hh
    obtain ⟨w,rfl⟩ := h₃
    have hu : 4*w = b^2*t.natAbs := by
      change 4*(3*w) = b^2*(3*t.natAbs) at hh
      linarith only [hh]
    obtain ⟨d,h₁,h₂,h₄⟩ := split_part hu ht'
    exact ⟨d,dvd_mul_of_dvd_right h₁ _,h₂,by linarith,fun _ => mul_dvd_mul_left _ h₁⟩
  have h₁ : ¬3 ∣ b := by
    intro hdv
    have hw : 3 ∣ 4*z := by
      rw [hh]; exact dvd_mul_of_dvd_left (dvd_pow hdv (by decide)) _
    exact h₃ ((Nat.prime_three.dvd_mul.mp hw).resolve_left (by decide))
  have ht : IsCoprime (4*(b:ℤ)*g.e-3*g.c^2) (b:ℤ) := by
    have hm : IsCoprime (3:ℤ) (b:ℤ) := by
      simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h₁).isCoprime
    rw [show 4*(b:ℤ)*g.e-3*g.c^2=-(3*g.c^2)+(b:ℤ)*(4*g.e) by ring]
    exact ((hm.mul_left hc.symm.pow_left).neg_left).add_mul_left_left _
  obtain ⟨d,h₄,h₅,h₆⟩ := split_part hh (by simpa [Int.isCoprime_iff_nat_coprime] using ht)
  exact ⟨d,h₄,h₅,by linarith [Nat.zero_le (b^2*d)],fun h => False.elim (h₃ (h.trans h₄))⟩

end EndGrid.Verify
