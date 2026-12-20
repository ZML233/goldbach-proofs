import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem rr_bound {Y b c e f h d : ℕ} (hY : 4 ≤ Y)
    (hb : b ≤ Y^1600) (hc : c ≤ Y^1600) (he : e ≤ Y^1600)
    (hf : f ≤ Y^1600) (hh : h ≤ Y^1600) (hd : d ≤ Y^1600) :
    (rr b c e f h d).natAbs ≤ Y^5000 := by
  let L := Y^1600
  have sub_bound {x y : ℕ} (hx : x ≤ L) (hy : y ≤ L) :
      ((x : ℤ) - y).natAbs ≤ L + L :=
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx hy)
  have hY1 : 1 ≤ Y := le_trans (by decide : 1 ≤ 4) hY
  calc
    (rr b c e f h d).natAbs ≤ L*L*(L+L) + L*L*(L+L) := by
      unfold rr
      refine (Int.natAbs_sub_le _ _).trans ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul he hh) (sub_bound hb hd))
        (Nat.mul_le_mul (Nat.mul_le_mul hc hb) (sub_bound hh hf))
    _ = 4 * L^3 := by ring
    _ ≤ Y * L^3 := Nat.mul_le_mul_right _ hY
    _ ≤ Y^5000 := by
      unfold L
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right hY1 (by decide)

private def coeff (c e f h : ℕ) : ℤ :=
  (e : ℤ) * h - c * ((h : ℤ) - f)

private theorem coeff_ne {c e f h : ℕ} (hc : 0 < c) (hch : c < h)
    (hp : h.Prime) (fp : f.Prime) (hhf : h ≠ f) : coeff c e f h ≠ 0 := by
  intro hz
  have hdvd : h ∣ c * f := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(c : ℤ) - e, ?_⟩
    rw [Int.natCast_mul]
    calc
      (c : ℤ) * f = coeff c e f h + h * ((c : ℤ) - e) := by
        unfold coeff
        ring
      _ = _ := by rw [hz, zero_add]
  rcases hp.dvd_mul.mp hdvd with hdc | hdf
  · exact (not_le.mpr hch) (Nat.le_of_dvd hc hdc)
  · exact hhf ((Nat.prime_dvd_prime_iff_eq hp fp).mp hdf)

private theorem dvd_coeff {b c e f h d : ℕ} (bp : b.Prime) (dp : d.Prime)
    (hbd : b ≠ d) (hr : d ∣ (rr b c e f h d).natAbs) :
    d ∣ (coeff c e f h).natAbs := by
  have hr' : (d : ℤ) ∣ rr b c e f h d := Int.natAbs_dvd_natAbs.mp hr
  have hm : (d : ℤ) ∣ b * coeff c e f h := by
    rw [show (b : ℤ) * coeff c e f h = rr b c e f h d + (e : ℤ)*h*d by
      unfold coeff rr
      ring]
    exact dvd_add hr' (dvd_mul_left _ _)
  have hn := Int.natAbs_dvd_natAbs.mpr hm
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hn
  exact (dp.dvd_mul.mp hn).resolve_left fun hdb =>
    hbd ((Nat.prime_dvd_prime_iff_eq dp bp).mp hdb).symm

theorem exceptional {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ}
    (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A)
    (hf : f ∈ pr B) (hh : h ∈ pr B) (hhf : h ≠ f)
    (dvlim : ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y) :
    ((validD B b c e f h).filter fun d => d ∣ (rr b c e f h d).natAbs).card ≤ Y ∧
    (∀ d ∈ validD B b c e f h, (subD Y b c e f h d).card ≤ Y) := by
  have hY : 4 ≤ Y := le_trans (by decide : 4 ≤ 10^10) s.big
  have scale_bound {x n : ℕ} (hx : x ≤ Y^n) : 4*x ≤ Y^(n+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hY hx
  have ha : 4*A ≤ B := (scale_bound s.ah).trans s.bl
  have hB : 4*B ≤ Y^1600 := scale_bound s.bh
  have hA := ha.trans ((Nat.le_mul_of_pos_left B (by decide : 0 < 4)).trans hB)
  have pr_bound {x : ℕ} (hx : x ∈ pr B) : x ≤ Y^1600 :=
    (mem_Ioc.mp (mem_filter.mp hx).1).2.trans hB
  obtain ⟨hcl, hcu⟩ := mem_Ioc.mp hc
  have hcu' := hcu.trans hA
  have heu := (mem_Ioc.mp he).2.trans hA
  have hfu := pr_bound hf
  have hhu := pr_bound hh
  constructor
  · have hch := lt_of_le_of_lt (hcu.trans ha) (mem_Ioc.mp (mem_filter.mp hh).1).1
    have hpos : 0 < (coeff c e f h).natAbs :=
      Int.natAbs_pos.mpr (coeff_ne (Nat.zero_le A |>.trans_lt hcl) hch
        (mem_filter.mp hh).2 (mem_filter.mp hf).2 hhf)
    have hsize : (coeff c e f h).natAbs ≤ Y^5000 := by
      have h1 : 1 ≤ Y^1600 := Nat.one_le_pow 1600 Y (by omega)
      simpa [rr, coeff] using rr_bound hY h1 hcu' heu hfu hhu (Nat.zero_le _)
    refine le_trans (card_le_card ?_) (dvlim _ hpos hsize)
    intro d hd
    obtain ⟨hdv, hr⟩ := mem_filter.mp hd
    obtain ⟨hdp, hbd, _⟩ := mem_filter.mp hdv
    exact Nat.mem_divisors.mpr
      ⟨dvd_coeff (mem_filter.mp hb).2 (mem_filter.mp hdp).2 hbd hr, hpos.ne'⟩
  · intro d hd
    obtain ⟨hdp, _, hne⟩ := mem_filter.mp hd
    have hpos := Int.natAbs_pos.mpr hne
    have hsize := rr_bound hY (pr_bound hb) hcu' heu hfu hhu (pr_bound hdp)
    refine le_trans (card_le_card ?_) (dvlim _ hpos hsize)
    intro p hp
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2.2.2, hpos.ne'⟩

end Mx
