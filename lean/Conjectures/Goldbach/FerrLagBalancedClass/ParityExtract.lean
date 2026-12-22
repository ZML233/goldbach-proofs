import Conjectures.Goldbach.FerrLagBalancedClass.ParityPacking

namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic

noncomputable def Fxy (x y : ℂ) := ‖x‖^2 * ‖y‖^2
noncomputable def Fsix (x _y : ℂ) := ‖x‖^6
noncomputable def Ftwo (x _y : ℂ) := ‖x‖^2

theorem raw_xy {q : ℕ} (hg : good q = true) (hl : period q ≤ 80) :
    raw4 Fxy q * (period q : ℝ)^4 = (q : ℝ) * (combine q).1 := by
  have hq := ((good_iff q).mp hg).2.1.pos
  have hs := spectrum_sum hq (xlist q) (word_lt hq _ _)
  have hx (a : ℕ) : orbitSpectrum q a (xlist q) =
      ((Fxy (avg q a) (avg q (2*a)) * (period q : ℝ)^4 : ℝ) : ℂ) := by
    rw [xlist, orbit_spectrum_convolve hq, delta_spectrum hg, delta_spectrum hg,
      pow_zero, one_mul, pow_one, ← Complex.ofReal_mul, Fxy]
    congr 1
    ring
  simp_rw [hx] at hs
  rw [← Complex.ofReal_sum, ← sum_mul] at hs
  rw [packed hq hl]
  unfold raw4
  exact_mod_cast hs

theorem raw_six {q : ℕ} (hg : good q = true) (hl : period q ≤ 80) :
    raw4 Fsix q * (period q : ℝ)^6 = (q : ℝ) * (combine q).2 := by
  have hq := ((good_iff q).mp hg).2.1.pos
  have hs := spectrum_sum hq (ylist q) (word_lt hq _ _)
  have hx (a : ℕ) : orbitSpectrum q a (ylist q) =
      ((Fsix (avg q a) (avg q (2*a)) * (period q : ℝ)^6 : ℝ) : ℂ) := by
    rw [ylist, orbit_spectrum_convolve hq, orbit_spectrum_convolve hq,
      delta_spectrum hg, pow_zero, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Fsix]
    congr 1
    ring
  simp_rw [hx] at hs
  rw [← Complex.ofReal_sum, ← sum_mul] at hs
  rw [packed hq hl]
  unfold raw4
  exact_mod_cast hs

structure Row (q : ℕ) : Prop where
  small : q < 8192
  good : GBLin.AliasPack.good q = true
  prime3 : ¬ 3 ∣ q

variable {q d : ℕ}

theorem row_iff : Row q ↔ q < 8192 ∧ useRow q = true := by
  simp only [useRow, Bool.and_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => ⟨h.small,h.good,h.prime3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem Row.odd (h : Row q) : Odd q := ((good_iff q).mp h.good).2.1

theorem Row.dvd (h : Row q) (hd : d ∣ q) : Row d :=
  ⟨(Nat.le_of_dvd h.odd.pos hd).trans_lt h.small, (good_dvd h.good hd).1,
    fun e => h.prime3 (dvd_trans e hd)⟩

theorem Row.identities (h : Row q) :
    (q = divisorSum ord binary 1 q ∧ q = divisorSum period quartic 1 q) ∧
    (period q ≤ 80 → q*(combine q).1 = divisorSum period mixed 4 q ∧
      q*(combine q).2 = divisorSum period pureSix 6 q) := by
  have hv := checked h.small
  rw [valid, ite_eq_left (row_iff.mp h).2] at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨h₁,h₂⟩ := hv
  refine ⟨?_, fun hp => ?_⟩
  · simpa only [Bool.and_eq_true, beq_iff_eq] using h₁
  · rw [ite_eq_left hp] at h₂
    simpa only [Bool.and_eq_true, beq_iff_eq] using h₂

theorem divisor_cast {D T : ℕ → ℕ} {j : ℕ} (hg : good q = true) :
    (divisorSum D T j q : ℝ) =
      ∑ d ∈ q.divisors, ((D q / D d : ℕ) : ℝ)^j * (T d : ℝ) := by
  rw [divisorSum, ← List.sum_toFinset _ (divs_nodup hg), divs_eq hg]
  push_cast
  rfl

/-- Recover a primitive moment from a family of complete moment equations.
    The power of D can differ between the different rows of a certificate. -/
theorem extract {D T : ℕ → ℕ} {P : ℕ → ℝ} {j : ℕ} (hq : Row q)
    (hp : ∀ {k : ℕ}, Row k → 0 < D k)
    (hdvd : ∀ {k d : ℕ}, Row k → d ∣ k → D d ∣ D k)
    (heq : ∀ k : ℕ, k ∣ q → (∑ d ∈ k.divisors, P d) * (D k : ℝ)^j = (divisorSum D T j k : ℝ)) :
    P q * (D q : ℝ)^j = (T q : ℝ) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have he := heq q (dvd_refl _)
    rw [sum_mul, divisor_cast hq.good] at he
    have hmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hq.odd.pos.ne'⟩
    have hsum :
        (∑ d ∈ q.divisors.erase q, P d * (D q : ℝ)^j) =
          ∑ d ∈ q.divisors.erase q, ((D q / D d : ℕ) : ℝ)^j * (T d : ℝ) := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hne, hd'⟩ := mem_erase.mp hd
      have hdq := (Nat.mem_divisors.mp hd').1
      have hlt := (Nat.le_of_dvd hq.odd.pos hdq).lt_of_ne hne
      have hmul : (D q : ℝ) = ((D q / D d : ℕ) : ℝ) * (D d : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel (hdvd hq hdq)).symm
      rw [← ih d hlt (hq.dvd hdq) (fun k hk => heq k (dvd_trans hk hdq))]
      conv => lhs; rw [hmul, mul_pow]
      ring
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem, hsum,
      Nat.div_self (hp hq), Nat.cast_one, one_pow, one_mul] at he
    exact add_right_cancel he

end LagBalanced.Cert
