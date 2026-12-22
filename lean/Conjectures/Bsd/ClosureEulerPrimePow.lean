import Mathlib

namespace ClosureEulerPrimePowAux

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
    · simp [eulerCoeff]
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

end ClosureEulerPrimePowAux

theorem Conjectures.Bsd.ClosureEulerPrimePow : (by classical exact ∀ {R : Type*} [CommRing R] (t d : Nat.Primes → R), let E : ArithmeticFunction R := ArithmeticFunction.eulerProduct (fun q : Nat.Primes => ArithmeticFunction.ofPowerSeries q.val (PowerSeries.invOfUnit (1 - PowerSeries.C (t q) * PowerSeries.X + PowerSeries.C (d q) * PowerSeries.X ^ 2) 1)); ∀ (p : Nat.Primes) (k : ℕ), E (p.val ^ k) = PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.C (t p) * PowerSeries.X + PowerSeries.C (d p) * PowerSeries.X ^ 2) 1)) := by
  classical
  intro R _ t d E p k
  let ps : Nat.Primes → PowerSeries R := fun q =>
    PowerSeries.invOfUnit (1 - PowerSeries.C (t q) * PowerSeries.X + PowerSeries.C (d q) * PowerSeries.X ^ 2) 1
  have hps_eq : ∀ q : Nat.Primes, ps q = PowerSeries.mk (ClosureEulerPrimePowAux.eulerCoeff (t q) (d q)) :=
    fun q => (ClosureEulerPrimePowAux.mk_eulerCoeff (t q) (d q)).symm
  have hps_const : ∀ q : Nat.Primes, (ps q).constantCoeff = 1 := fun q => by
    rw [hps_eq q, PowerSeries.constantCoeff_mk]; rfl
  let f : Nat.Primes → ArithmeticFunction R := fun q => ArithmeticFunction.ofPowerSeries q.val (ps q)
  have hE_def : E = ArithmeticFunction.eulerProduct f := rfl
  have : Northcott (fun q : Nat.Primes => q.val) :=
    ⟨fun B => (Set.finite_le_nat B).preimage Subtype.val_injective.injOn⟩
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
  exact ArithmeticFunction.ofPowerSeries_apply_pow p.prop.one_lt (ps p) k
