import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

private lemma cp_norm_p (p : Nat.Primes) :
    ‖((p.val : ℕ) : Conjectures.Bsd.SeedPlace.Cp p)‖ = (p.val : ℝ)⁻¹ := by
  rw [show ‖((p.val : ℕ) : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(p.val : Padic p.val)‖ from by
        simpa using norm_algebraMap (Conjectures.Bsd.SeedPlace.Cp p) (p.val : Padic p.val)]
  exact Padic.norm_p

private lemma cp_norm_nat_unit (p : Nat.Primes) (x : ℕ) :
    ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [show ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(x : Padic p.val)‖ from by
        simpa using norm_algebraMap (Conjectures.Bsd.SeedPlace.Cp p) (x : Padic p.val),
    Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

private noncomputable def adel (x : ℚ) : ℝ :=
  Real.log |(x : ℝ)| + ∑ᶠ p : Nat.Primes, Real.log ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖

private lemma cofinite_rat_log (x : ℚ) :
    (Function.support fun p : Nat.Primes =>
      Real.log ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  have hnum_ne : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hden_ne : x.den ≠ 0 := x.den_ne_zero
  refine ((Set.finite_Iic (max x.num.natAbs x.den)).preimage
    (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hp : Real.log ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ ≠ 0 := hp
  have hnorm_ne1 : ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ ≠ 1 := by
    intro h1
    apply hp
    rw [h1, Real.log_one]
  have hnum_eq : ‖(x.num : Conjectures.Bsd.SeedPlace.Cp p)‖ =
      ‖(x.num.natAbs : Conjectures.Bsd.SeedPlace.Cp p)‖ := by
    rw [← norm_neg]
    rcases Int.natAbs_eq x.num with hz | hz
    · rw [norm_neg, show (x.num : Conjectures.Bsd.SeedPlace.Cp p) = ((x.num.natAbs : ℤ) : Conjectures.Bsd.SeedPlace.Cp p) from congrArg Int.cast hz, Int.cast_natCast]
    · rw [show (x.num : Conjectures.Bsd.SeedPlace.Cp p) = ((-↑x.num.natAbs : ℤ) : Conjectures.Bsd.SeedPlace.Cp p) from congrArg Int.cast hz, Int.cast_neg, Int.cast_natCast, neg_neg]
  have hdiv : ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ =
      ‖(x.num.natAbs : Conjectures.Bsd.SeedPlace.Cp p)‖ /
      ‖(x.den : Conjectures.Bsd.SeedPlace.Cp p)‖ := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [Rat.cast_div, norm_div, Rat.cast_intCast, Rat.cast_natCast, hnum_eq]
  have hor : p.val ∣ x.num.natAbs ∨ p.val ∣ x.den := by
    by_contra h
    push Not at h
    have h1 := (cp_norm_nat_unit p x.num.natAbs).mpr h.1
    have h2 := (cp_norm_nat_unit p x.den).mpr h.2
    apply hnorm_ne1
    rw [hdiv, h1, h2, div_one]
  simp only [Set.mem_preimage, Set.mem_Iic, le_max_iff]
  rcases hor with h1 | h2
  · exact Or.inl (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum_ne) h1)
  · exact Or.inr (Nat.le_of_dvd (Nat.pos_of_ne_zero hden_ne) h2)

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x * y) = adel x + adel y := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hfx := cofinite_rat_log x
  have hfy := cofinite_rat_log y
  have hsum :
      (∑ᶠ p : Nat.Primes, Real.log ‖((x * y : ℚ) : Conjectures.Bsd.SeedPlace.Cp p)‖) =
        (∑ᶠ p : Nat.Primes, Real.log ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖) +
        (∑ᶠ p : Nat.Primes, Real.log ‖(y : Conjectures.Bsd.SeedPlace.Cp p)‖) := by
    have hpt : ∀ p : Nat.Primes,
        Real.log ‖((x * y : ℚ) : Conjectures.Bsd.SeedPlace.Cp p)‖ =
          Real.log ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ +
          Real.log ‖(y : Conjectures.Bsd.SeedPlace.Cp p)‖ := by
      intro p
      have hxp : (x : Conjectures.Bsd.SeedPlace.Cp p) ≠ 0 := by exact_mod_cast hx
      have hyp : (y : Conjectures.Bsd.SeedPlace.Cp p) ≠ 0 := by exact_mod_cast hy
      rw [Rat.cast_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hxp) (norm_ne_zero_iff.mpr hyp)]
    simp_rw [hpt]
    exact finsum_add_distrib hfx hfy
  unfold adel
  rw [Rat.cast_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hx') (abs_ne_zero.mpr hy'), hsum]
  ring

private lemma adel_prime (q : Nat.Primes) : adel (q.val : ℚ) = 0 := by
  unfold adel
  have hsum :
      (∑ᶠ p : Nat.Primes, Real.log ‖((q.val : ℚ) : Conjectures.Bsd.SeedPlace.Cp p)‖) =
        -Real.log (q.val : ℝ) := by
    rw [finsum_eq_single _ q]
    · rw [Rat.cast_natCast, cp_norm_p q, Real.log_inv]
    · intro p hp
      have hndvd : ¬ p.val ∣ q.val := by
        intro hdvd
        rcases q.prop.eq_one_or_self_of_dvd p.val hdvd with h1 | hself
        · exact p.prop.ne_one h1
        · exact hp (Subtype.ext hself)
      rw [Rat.cast_natCast, (cp_norm_nat_unit p q.val).mpr hndvd, Real.log_one]
  rw [hsum, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q.val)]
  ring

private lemma adel_nat : ∀ n : ℕ, adel (n : ℚ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [adel]
    · simp [adel]
    · have hne1 : n + 2 ≠ 1 := by omega
      have hp : (n + 2).minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (n + 2).minFac ∣ n + 2 := Nat.minFac_dvd (n + 2)
      let p : Nat.Primes := ⟨(n + 2).minFac, hp⟩
      let m : ℕ := (n + 2) / p.val
      have hmul : n + 2 = p.val * m := (Nat.mul_div_cancel' hdvd).symm
      have hm_lt : m < n + 2 := Nat.div_lt_self (by omega) hp.one_lt
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hmul
        omega
      have hp_ne : (p.val : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hm_q_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm_ne
      rw [hmul, Nat.cast_mul, adel_mul hp_ne hm_q_ne, adel_prime p, ih m hm_lt, add_zero]

private lemma adel_int (z : ℤ) : adel (z : ℚ) = 0 := by
  have h : adel (z : ℚ) = adel (z.natAbs : ℚ) := by
    rcases Int.natAbs_eq z with hz | hz
    · rw [show (z : ℚ) = ((z.natAbs : ℤ) : ℚ) from congrArg Int.cast hz, Int.cast_natCast]
    · rw [show (z : ℚ) = (-(z.natAbs : ℤ) : ℚ) from congrArg Int.cast hz, Int.cast_natCast]
      unfold adel
      rw [Rat.cast_neg, abs_neg]
      simp_rw [Rat.cast_neg, norm_neg]
  rw [h]
  exact adel_nat z.natAbs

theorem Conjectures.Goldbach.BsdClosurePlaceRatProductFormula : (by classical exact ∀ (x : ℚ), Real.log |(x : ℝ)| + ∑ᶠ p : Nat.Primes, Real.log ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = 0) := by
  intro x
  change adel x = 0
  by_cases hx : x = 0
  · simp [adel, hx]
  · have hden_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hmul : x * (x.den : ℚ) = (x.num : ℚ) := by
      calc x * (x.den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by rw [Rat.num_div_den]
        _ = (x.num : ℚ) := div_mul_cancel₀ _ hden_ne
    have h := adel_mul hx hden_ne
    rw [hmul, adel_int x.num, adel_nat x.den, add_zero] at h
    exact h.symm
