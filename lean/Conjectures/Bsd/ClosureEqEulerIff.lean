import Mathlib

namespace ClosureEqEulerAux

private def eulerCoeff {R : Type*} [CommRing R] (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | n + 2 => t * eulerCoeff t d (n + 1) - d * eulerCoeff t d n

private lemma mk_eulerCoeff {R : Type*} [CommRing R] (t d : R) :
    PowerSeries.mk (eulerCoeff t d) =
      PowerSeries.invOfUnit (1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C d * PowerSeries.X ^ 2) 1 := by
  let u : PowerSeries R := 1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C d * PowerSeries.X ^ 2
  have hu : u * PowerSeries.mk (eulerCoeff t d) = 1 := by
    ext n
    simp only [u, add_mul, sub_mul, one_mul, map_add, map_sub]
    rcases n with _ | _ | n
    · simp [eulerCoeff, PowerSeries.coeff_zero_X_mul]
    · simp [eulerCoeff, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
        pow_two]
    · have h1 : PowerSeries.coeff (n + 2) (PowerSeries.C t * PowerSeries.X * PowerSeries.mk (eulerCoeff t d)) =
          t * eulerCoeff t d (n + 1) := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have h2 : PowerSeries.coeff (n + 2) (PowerSeries.C d * PowerSeries.X ^ 2 * PowerSeries.mk (eulerCoeff t d)) =
          d * eulerCoeff t d n := by
        rw [pow_two, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      rw [h1, h2, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eulerCoeff]
      ring
  have hinv := PowerSeries.mul_invOfUnit u 1 (by simp [u])
  have h1 : PowerSeries.mk (eulerCoeff t d) =
      PowerSeries.mk (eulerCoeff t d) * (u * PowerSeries.invOfUnit u 1) := by rw [hinv, mul_one]
  rw [h1, ← mul_assoc, mul_comm (PowerSeries.mk (eulerCoeff t d)) u, hu, one_mul]

end ClosureEqEulerAux

theorem Conjectures.Bsd.ClosureEqEulerIff : (by classical exact ∀ {R : Type*} [CommRing R] (t d : Nat.Primes → R), let E : ArithmeticFunction R := ArithmeticFunction.eulerProduct (fun q : Nat.Primes => ArithmeticFunction.ofPowerSeries q.val (PowerSeries.invOfUnit (1 - PowerSeries.C (t q) * PowerSeries.X + PowerSeries.C (d q) * PowerSeries.X ^ 2) 1)); ∀ (a : ArithmeticFunction R), a = E ↔ a 1 = 1 ∧ ∀ (p : Nat.Primes) (n : ℕ), t p * a n = a (p.val * n) + d p * (if p.val ∣ n then a (n / p.val) else 0)) := by
  classical
  intro R _ t d E a
  let ps : Nat.Primes → PowerSeries R := fun q =>
    PowerSeries.invOfUnit (1 - PowerSeries.C (t q) * PowerSeries.X + PowerSeries.C (d q) * PowerSeries.X ^ 2) 1
  have hps_eq : ∀ q : Nat.Primes, ps q = PowerSeries.mk (ClosureEqEulerAux.eulerCoeff (t q) (d q)) :=
    fun q => (ClosureEqEulerAux.mk_eulerCoeff (t q) (d q)).symm
  have hps_const : ∀ q : Nat.Primes, (ps q).constantCoeff = 1 := fun q => by
    rw [hps_eq q, PowerSeries.constantCoeff_mk]; rfl
  let f : Nat.Primes → ArithmeticFunction R := fun q => ArithmeticFunction.ofPowerSeries q.val (ps q)
  have hE_def : E = ArithmeticFunction.eulerProduct f := rfl
  have hE_mult : E.IsMultiplicative := by
    rw [hE_def]
    apply ArithmeticFunction.isMultiplicative_eulerProduct
    intro q
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow q.val
      q.prop.isPrimePow (ps q) (hps_const q)
  have : Northcott (fun q : Nat.Primes => q.val) :=
    ⟨fun B => (Set.finite_le_nat B).preimage Subtype.val_injective.injOn⟩
  have hE_prime_pow : ∀ (p : Nat.Primes) (k : ℕ), E (p.val ^ k) = ClosureEqEulerAux.eulerCoeff (t p) (d p) k := by
    intro p k
    have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => q.val) ps hps_const (p.val ^ k)
    have hmem : ∀ᶠ s : Finset Nat.Primes in Filter.atTop, p ∈ s :=
      Filter.eventually_atTop.mpr ⟨{p}, fun s hs => hs (Finset.mem_singleton_self p)⟩
    obtain ⟨s, hs_eq, hps⟩ := (htend.and hmem).exists
    rw [hE_def, ← hs_eq, ← Finset.mul_prod_erase s f hps]
    have hrest : ∀ (w : Finset Nat.Primes), p ∉ w → ∀ m : ℕ,
        (∏ q ∈ w, f q) (p.val ^ m) = (1 : ArithmeticFunction R) (p.val ^ m) := by
      intro w
      induction w using Finset.induction_on with
      | empty => intro _ m; simp
      | insert q w hqw ih =>
        intro hpnw m
        have hqp : q ≠ p := fun h => hpnw (h ▸ Finset.mem_insert_self q w)
        have hpnw' : p ∉ w := fun h => hpnw (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hqw, ArithmeticFunction.mul_apply]
        have hfq : ∀ r : ℕ, f q (p.val ^ r) = (1 : ArithmeticFunction R) (p.val ^ r) := by
          intro r
          cases r with
          | zero => simp [f, ArithmeticFunction.ofPowerSeries_apply_one, hps_const q]
          | succ r =>
            have hne1 : p.val ^ (r + 1) ≠ 1 := by
              have := p.prop.one_lt
              have : 1 < p.val ^ (r + 1) := one_lt_pow₀ this (Nat.succ_ne_zero r)
              omega
            rw [ArithmeticFunction.one_apply_ne hne1]
            rw [ArithmeticFunction.ofPowerSeries_apply q.prop.one_lt, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              have hj0 : j ≠ 0 := fun h => hne1 (by simpa [h] using hj.symm)
              have hdvd : q.val ∣ p.val ^ (r + 1) := by
                rw [← hj]; exact dvd_pow_self q.val hj0
              have hdvd' : q.val ∣ p.val := q.prop.dvd_of_dvd_pow hdvd
              have heq : q.val = p.val := (Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hdvd'
              exact hqp (Subtype.ext heq)
        have hsum : ∑ x ∈ (p.val ^ m).divisorsAntidiagonal, f q x.1 * (∏ r ∈ w, f r) x.2 =
            ∑ x ∈ (p.val ^ m).divisorsAntidiagonal,
              (1 : ArithmeticFunction R) x.1 * (1 : ArithmeticFunction R) x.2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have h1 : x.1 ∣ p.val ^ m := Nat.fst_mem_divisors_of_mem_antidiagonal hx |> Nat.dvd_of_mem_divisors
          have h2 : x.2 ∣ p.val ^ m := Nat.snd_mem_divisors_of_mem_antidiagonal hx |> Nat.dvd_of_mem_divisors
          obtain ⟨r₁, _, hr₁⟩ := (Nat.dvd_prime_pow p.prop).mp h1
          obtain ⟨r₂, _, hr₂⟩ := (Nat.dvd_prime_pow p.prop).mp h2
          rw [hr₁, hr₂, hfq r₁, ih hpnw' r₂]
        rw [hsum, ← ArithmeticFunction.mul_apply, one_mul]
    rw [ArithmeticFunction.mul_apply]
    have hsum : ∑ x ∈ (p.val ^ k).divisorsAntidiagonal, f p x.1 * (∏ q ∈ s.erase p, f q) x.2 =
        ∑ x ∈ (p.val ^ k).divisorsAntidiagonal, f p x.1 * (1 : ArithmeticFunction R) x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have h2 : x.2 ∣ p.val ^ k := Nat.snd_mem_divisors_of_mem_antidiagonal hx |> Nat.dvd_of_mem_divisors
      obtain ⟨r₂, _, hr₂⟩ := (Nat.dvd_prime_pow p.prop).mp h2
      rw [hr₂, hrest (s.erase p) (Finset.notMem_erase p s) r₂]
    rw [hsum, ← ArithmeticFunction.mul_apply, mul_one]
    rw [ArithmeticFunction.ofPowerSeries_apply_pow p.prop.one_lt, hps_eq p, PowerSeries.coeff_mk]
  have hE_hecke : ∀ (p : Nat.Primes) (n : ℕ),
      t p * E n = E (p.val * n) + d p * (if p.val ∣ n then E (n / p.val) else 0) := by
    intro p n
    by_cases hn : n = 0
    · subst hn; simp
    · obtain ⟨k, m, hndvd, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p.val p.prop.ne_one
      have hcop : ∀ j : ℕ, Nat.Coprime (p.val ^ j) m := fun j =>
        (p.prop.coprime_iff_not_dvd.mpr hndvd).pow_left j
      cases k with
      | zero =>
        simp only [pow_zero, one_mul] at hnm
        rw [hnm]
        simp only [hndvd, ↓reduceIte, mul_zero, add_zero]
        have hmul : E (p.val * m) = E (p.val ^ 1) * E m := by
          rw [pow_one]
          exact hE_mult.map_mul_of_coprime (p.prop.coprime_iff_not_dvd.mpr hndvd)
        rw [hmul, hE_prime_pow p 1]
        rfl
      | succ k =>
        have hdvd : p.val ∣ n := by
          rw [hnm, pow_succ', mul_assoc]
          exact dvd_mul_right p.val _
        have hdiv : n / p.val = p.val ^ k * m := by
          rw [hnm, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ p.prop.pos]
        have hpn : p.val * n = p.val ^ (k + 2) * m := by
          rw [hnm, ← mul_assoc, ← pow_succ']
        simp only [hdvd, ↓reduceIte, hdiv, hpn]
        rw [hnm, hE_mult.map_mul_of_coprime (hcop (k + 1)),
          hE_mult.map_mul_of_coprime (hcop (k + 2)),
          hE_mult.map_mul_of_coprime (hcop k),
          hE_prime_pow p (k + 1), hE_prime_pow p (k + 2), hE_prime_pow p k]
        simp only [ClosureEqEulerAux.eulerCoeff]
        ring
  constructor
  · rintro rfl
    exact ⟨hE_mult.map_one, hE_hecke⟩
  · rintro ⟨ha1, ha_hecke⟩
    ext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · simp
      · rw [ha1, hE_mult.map_one]
      · have hgt : 1 < n + 2 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n + 2 ≠ 1)
        obtain ⟨k, hk⟩ := hpdvd
        have hk_lt : k < n + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hdiv_lt : k / p < n + 2 := lt_of_le_of_lt (Nat.div_le_self k p) hk_lt
        have h1 := ha_hecke ⟨p, hp⟩ k
        have h2 := hE_hecke ⟨p, hp⟩ k
        rw [ih k hk_lt] at h1
        by_cases hpk : p ∣ k
        · simp only [hpk, ↓reduceIte] at h1 h2
          rw [ih (k / p) hdiv_lt] at h1
          rw [hk]
          exact add_right_cancel (h1.symm.trans h2)
        · simp only [hpk, ↓reduceIte, mul_zero, add_zero] at h1 h2
          rw [hk]
          exact h1.symm.trans h2
