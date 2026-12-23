import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormLeOne
import Conjectures.Bsd.ClosurePlaceCpNormNatUnit
import Conjectures.Bsd.ClosurePlaceIntegralOfFin

private lemma ultrametric_bounded {F : Type*} [NormedField F] [IsUltrametricDist F]
    {z : F} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  let v : Valuation F NNReal := NormedField.toValued.v
  let O := v.valuationSubring
  have hi : IsIntegral O z := hz.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hm : z ∈ v.valuationSubring := hy ▸ y.property
  exact NNReal.coe_le_coe.mpr ((v.mem_valuationSubring_iff z).mp hm)

private lemma ultrametric_image {K F : Type*} [Field K] [NormedField F] [IsUltrametricDist F]
    (v : K →+* F) {x : K} (hx : IsIntegral ℤ x) : ‖v x‖ ≤ 1 :=
  ultrametric_bounded (hx.map v.toIntAlgHom)

private lemma strip_prime (p : ℕ) (hp : p.Prime) :
    ∀ m : ℕ, m ≠ 0 → ∃ r k : ℕ, m = p ^ r * k ∧ ¬ p ∣ k := by
  intro m
  refine Nat.strongRecOn m fun m ih hm0 => ?_
  by_cases hdvd : p ∣ m
  · set m' : ℕ := m / p
    have hmm' : m = p * m' := (Nat.mul_div_cancel' hdvd).symm
    have hm'0 : m' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmm'
      exact hm0 hmm'
    have hlt : m' < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
    rcases ih m' hlt hm'0 with ⟨r, k, hrk, hndvd⟩
    refine ⟨r + 1, k, ?_, hndvd⟩
    rw [hmm', hrk]
    ring
  · exact ⟨0, m, by simp, hdvd⟩

open Conjectures.Bsd.SeedPlace in
private lemma clear_p_aux {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {x : K}
    (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) :
    ∃ z : ℤ, ‖(z : Cp p)‖ = 1 ∧ IsIntegral ℤ ((z : K) * x) := by
  classical
  have hxq : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hxz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 hxq
  obtain ⟨n, hn, hInt_n⟩ := hxz.exists_integral_multiple
  have hInt_mul : IsIntegral ℤ ((n : K) * x) := by
    simpa [zsmul_eq_mul] using hInt_n
  set m : ℕ := n.natAbs
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hInt_m : IsIntegral ℤ ((m : K) * x) := by
    rcases Int.natAbs_eq n with h | h
    · have hc : (n : K) = (m : K) :=
        (congrArg (Int.cast (R := K)) h).trans (Int.cast_natCast m)
      rwa [← hc]
    · have hc : (n : K) = -(m : K) :=
        (congrArg (Int.cast (R := K)) h).trans (by rw [Int.cast_neg, Int.cast_natCast])
      have hneg : IsIntegral ℤ (-((n : K) * x)) := hInt_mul.neg
      have heq : -((n : K) * x) = (m : K) * x := by rw [hc]; ring
      rwa [← heq]
  rcases p with ⟨pval, hpPrime⟩
  rcases strip_prime pval hpPrime m hm0 with ⟨r, k, hmrk, hndvd⟩
  refine ⟨(k : ℤ), ?_, ?_⟩
  · simpa using (Conjectures.Bsd.ClosurePlaceCpNormNatUnit ⟨pval, hpPrime⟩ k).mpr hndvd
  · refine Conjectures.Bsd.ClosurePlaceIntegralOfFin fun q hqFact w => ?_
    cases hqFact with
    | mk hqPrime =>
      by_cases hqp : q = pval
      · subst hqp
        rw [Int.cast_natCast, map_mul, map_natCast, norm_mul]
        have hk1 : ‖(k : Cp ⟨q, hpPrime⟩)‖ = 1 :=
          (Conjectures.Bsd.ClosurePlaceCpNormNatUnit ⟨q, hpPrime⟩ k).mpr hndvd
        change ‖(k : Cp ⟨q, hpPrime⟩)‖ * ‖w x‖ ≤ 1
        rw [hk1, one_mul]
        exact hx w
      · have hndvd_qp : ¬ q ∣ pval := by
          intro hdvd
          rcases (Nat.dvd_prime hpPrime).mp hdvd with h1 | heq
          · exact hqPrime.ne_one h1
          · exact hqp heq
        have hp_unit : ‖(pval : Cp ⟨q, hqPrime⟩)‖ = 1 :=
          (Conjectures.Bsd.ClosurePlaceCpNormNatUnit ⟨q, hqPrime⟩ pval).mpr hndvd_qp
        have hwm_le : ‖w ((m : K) * x)‖ ≤ 1 := ultrametric_image w hInt_m
        have hwm_eq : w ((m : K) * x) = ((pval : Cp ⟨q, hqPrime⟩) ^ r) * w (((k : ℤ) : K) * x) := by
          rw [Int.cast_natCast, hmrk]
          push_cast
          simp [map_mul, map_pow, mul_assoc]
        rw [hwm_eq, norm_mul, norm_pow] at hwm_le
        change ‖(pval : Cp ⟨q, hqPrime⟩)‖ ^ r * ‖w (((k : ℤ) : K) * x)‖ ≤ 1 at hwm_le
        rw [hp_unit, one_pow, one_mul] at hwm_le
        exact hwm_le

theorem Conjectures.Goldbach.BsdClosurePlaceCoordLe : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {x : K}, (∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, ‖v x‖ ≤ 1) → ∀ i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K), ‖((NumberField.integralBasis K).repr x i : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) := by
  classical
  intro K _ _ p x hx i
  obtain ⟨z, hz_norm, hz_int⟩ := clear_p_aux hx
  let y : NumberField.RingOfIntegers K := ⟨(z : K) * x, hz_int⟩
  have hrepr : (NumberField.integralBasis K).repr (algebraMap (NumberField.RingOfIntegers K) K y) i =
      (z : ℚ) * (NumberField.integralBasis K).repr x i := by
    have heq : algebraMap (NumberField.RingOfIntegers K) K y = (z : ℚ) • x := by
      have hy_val : algebraMap (NumberField.RingOfIntegers K) K y = (z : K) * x := rfl
      rw [hy_val, Algebra.smul_def]
      simp
    rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hint_norm : ‖(((NumberField.integralBasis K).repr
      (algebraMap (NumberField.RingOfIntegers K) K y) i : ℚ) : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1 := by
    have hz_eq : ((NumberField.integralBasis K).repr (algebraMap (NumberField.RingOfIntegers K) K y) i : ℚ) =
        (((NumberField.RingOfIntegers.basis K).repr y i : ℤ) : ℚ) := by
      simp [NumberField.integralBasis_repr_apply]
    rw [hz_eq, Rat.cast_intCast]
    exact Conjectures.Bsd.ClosurePlaceCpNormLeOne p _
  rw [hrepr, Rat.cast_mul, norm_mul, Rat.cast_intCast, hz_norm, one_mul] at hint_norm
  exact hint_norm
