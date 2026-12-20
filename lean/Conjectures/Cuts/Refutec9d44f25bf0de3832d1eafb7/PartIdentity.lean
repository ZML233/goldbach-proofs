import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk

noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem scale_gaps {Y A B P Q : ℕ} (s : Scale Y A B P Q) :
    4 * A ≤ B ∧ 4 * B ≤ P ∧ 4 * Q ≤ P := by
  have hY : 4 ≤ Y := le_trans (by decide : 4 ≤ 10^10) s.big
  have step {k l U V : ℕ} (hu : U ≤ Y^k) (hv : Y^l ≤ V) (hkl : k < l) :
      4 * U ≤ V := by
    calc
      4 * U ≤ Y * Y^k := Nat.mul_le_mul hY hu
      _ = Y^(k+1) := (pow_succ' Y k).symm
      _ ≤ Y^l := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hY) hkl
      _ ≤ V := hv
  exact ⟨step s.ah s.bl (by decide), step s.bh s.pl (by decide), step s.qh s.pl (by decide)⟩

private theorem different_coefficients {a b c d p r q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hc : 0 < c) (hcp : c < p)
    (heq : a * p + b * q = c * r + d * q) : b ≠ d := by
  rintro rfl
  have hdvd : p ∣ c * r := by
    rw [← Nat.add_right_cancel heq]
    exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact Nat.not_dvd_of_pos_of_lt hc hcp h
  · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)

private theorem different_columns {a b g h p q t : ℕ}
    (hp : p.Prime) (hpb : ¬ p ∣ b) (hqp : q < p) (htp : t < p) (hqt : q ≠ t)
    (heq : a * p + b * q = g * p + h * t) : b ≠ h := by
  rintro rfl
  have reduce (u v : ℕ) : u * p + v ≡ v [MOD p] := by
    have hz : u * p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa only [zero_add] using hz.add (Nat.ModEq.refl v)
  have hmod : b * q ≡ b * t [MOD p] := by
    calc
      b * q ≡ a * p + b * q [MOD p] := (reduce _ _).symm
      _ = g * p + b * t := heq
      _ ≡ b * t [MOD p] := reduce _ _
  have hcancel := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hpb) hmod
  exact hqt (hcancel.eq_of_lt_of_lt hqp htp)

private theorem rr_ne_zero {b c e f h d : ℕ}
    (hb : b.Prime) (hh : h.Prime) (hd : d.Prime)
    (he : 0 < e) (heb : e < b) (hbh : b ≠ h) (hbd : b ≠ d) :
    rr b c e f h d ≠ 0 := by
  intro hz
  unfold rr at hz
  have hdvd : b ∣ e * h * d := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(e : ℤ) * h - c * ((h : ℤ) - f), ?_⟩
    push_cast
    linear_combination -hz
  rcases hb.dvd_mul.mp hdvd with heh | hdiv
  · rcases hb.dvd_mul.mp heh with hdiv | hdiv
    · exact Nat.not_dvd_of_pos_of_lt he heb hdiv
    · exact hbh ((Nat.prime_dvd_prime_iff_eq hb hh).mp hdiv)
  · exact hbd ((Nat.prime_dvd_prime_iff_eq hb hd).mp hdiv)

private theorem eliminate_columns {n a b c d e f g h p q r t : ℕ}
    (h₁ : n = a * p + b * q) (h₂ : n = c * r + d * q)
    (h₃ : n = e * r + f * t) (h₄ : n = g * p + h * t) :
    (n : ℤ) * rr b c e f h d + (p : ℤ) * det4 b c e f h d g a = 0 := by
  have h₁' : (n : ℤ) = a * (p : ℤ) + b * (q : ℤ) := by exact_mod_cast h₁
  have h₂' : (n : ℤ) = c * (r : ℤ) + d * (q : ℤ) := by exact_mod_cast h₂
  have h₃' : (n : ℤ) = e * (r : ℤ) + f * (t : ℤ) := by exact_mod_cast h₃
  have h₄' : (n : ℤ) = g * (p : ℤ) + h * (t : ℤ) := by exact_mod_cast h₄
  unfold rr det4
  linear_combination
    - (d : ℤ) * e * h * h₁' + (b : ℤ) * e * h * h₂' -
      (b : ℤ) * c * h * h₃' + (b : ℤ) * c * f * h₄'

private theorem identity_divisors {n p : ℕ} {R D : ℤ}
    (hp : p.Prime) (hpn : ¬ p ∣ n) (hid : (n : ℤ) * R + (p : ℤ) * D = 0) :
    p ∣ R.natAbs ∧ R.natAbs / p ∣ D.natAbs := by
  have heq : n * R.natAbs = p * D.natAbs := by
    simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hid)
  have hpR : p ∣ R.natAbs :=
    (hp.dvd_mul.mp (heq.symm ▸ dvd_mul_right p D.natAbs : p ∣ n * R.natAbs)).resolve_left hpn
  refine ⟨hpR, n, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  rw [← heq, ← mul_assoc, Nat.mul_div_cancel' hpR, mul_comm]

theorem identity4 {Y A B P Q : ℕ} (s : Scale Y A B P Q) {z : Path4} (hz : z ∈ regulars (edges A B P Q)) :
 let b := z.1.1.1.2
 let c := z.1.2.1.1
 let e := z.2.1.1.1
 let f := z.2.1.1.2
 let h := z.2.2.1.2
 let d := z.1.2.1.2
 let g := z.2.2.1.1
 let a := z.1.1.1.1
 let p := z.1.1.2.1
 h ≠ f ∧ d ∈ validD B b c e f h ∧ p ∈ subD Y b c e f h d ∧ a ∈ possibilities Y A b c e f h d g p ∧
 (total z.1.1:ℤ)*rr b c e f h d + (p:ℤ)*det4 b c e f h d g a = 0 := by
  rcases z with ⟨⟨⟨⟨a, b⟩, ⟨p, q⟩⟩, ⟨⟨c, d⟩, ⟨r, q₂⟩⟩⟩,
    ⟨⟨⟨e, f⟩, ⟨r₂, t⟩⟩, ⟨⟨g, h⟩, ⟨p₂, t₂⟩⟩⟩⟩
  simp only [regulars, walks, mem_filter, mem_product, walk, col, row, Prod.mk.injEq,
    total] at hz
  rcases hz with ⟨⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h12, hq₂⟩, ⟨h23, hr₂⟩, ⟨h34, ht₂⟩,
    ⟨h41, hp₂⟩⟩, hpr, hqt⟩
  subst q₂ r₂ t₂ p₂
  simp only [edges, box, mem_filter, mem_product, pr, mem_Ioc] at h₁ h₂ h₃ h₄
  rcases h₁ with ⟨⟨⟨ha, ⟨⟨hblo, hbhi⟩, hb⟩⟩, ⟨⟨hplo, hphi⟩, hp⟩,
    ⟨_, hqhi⟩, hq⟩, _⟩
  rcases h₂ with ⟨⟨⟨⟨hclo, hchi⟩, ⟨hdmem, hd⟩⟩, ⟨_, hr⟩, _⟩, _⟩
  rcases h₃ with ⟨⟨⟨⟨helo, hehi⟩, _⟩, _, ⟨_, hthi⟩, _⟩, _⟩
  rcases h₄ with ⟨⟨⟨_, _, hh⟩, _, _⟩, _⟩
  obtain ⟨hAB, hBP, hQP⟩ := scale_gaps s
  have hbp := lt_of_le_of_lt (hbhi.trans hBP) hplo
  have hqp := lt_of_le_of_lt (hqhi.trans hQP) hplo
  have htp := lt_of_le_of_lt (hthi.trans hQP) hplo
  have hcb := lt_of_le_of_lt (hchi.trans hAB) hblo
  have heb := lt_of_le_of_lt (hehi.trans hAB) hblo
  have hc := lt_of_le_of_lt (Nat.zero_le A) hclo
  have he := lt_of_le_of_lt (Nat.zero_le A) helo
  have hbd := different_coefficients hp hr hpr hc (hcb.trans hbp) h12
  have hhf := different_coefficients hp hr hpr he (heb.trans hbp) h34.symm
  have hpb := Nat.not_dvd_of_pos_of_lt hb.pos hbp
  have hbh := different_columns hp hpb hqp htp hqt h41.symm
  have hR := rr_ne_zero (c := c) (f := f) hb hh hd he heb hbh hbd
  have hpn : ¬ p ∣ a * p + b * q := by
    rw [Nat.dvd_add_right (dvd_mul_left p a), hp.dvd_mul]
    exact not_or_intro hpb (Nat.not_dvd_of_pos_of_lt hq.pos hqp)
  have hid := eliminate_columns rfl h12 (h12.trans h23) h41.symm
  obtain ⟨hpR, hdiv⟩ := identity_divisors hp hpn hid
  refine ⟨hhf, mem_filter.mpr ⟨?_, hbd, hR⟩, mem_filter.mpr ⟨?_, hp, s.pl.trans hplo.le, hpR⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ha, hdiv⟩, hid⟩
  · exact mem_filter.mpr ⟨mem_Ioc.mpr hdmem, hd⟩
  · exact mem_Icc.mpr ⟨hp.pos, hphi.trans (Nat.mul_le_mul_left _ s.ph)⟩

end Mx
