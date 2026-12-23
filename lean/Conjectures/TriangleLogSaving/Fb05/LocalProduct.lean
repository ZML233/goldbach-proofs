import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset
open scoped Classical

theorem g_expand (n x : ℕ) :
    g n x = ∑ s ∈ (primes n).powerset, if mulset s ∣ x then coeff s else 0 := by
  have family : ((primes n).filter (· ∣ x)).powerset =
      (primes n).powerset.filter fun s => mulset s ∣ x := by
    ext s
    simp only [mem_filter, mem_powerset]
    constructor
    · intro hs
      refine ⟨hs.trans (filter_subset _ _), prod_primes_dvd x ?_ ?_⟩
      · exact fun p hp => (mem_filter.mp (mem_filter.mp (hs hp)).1).2.prime
      · exact fun p hp => (mem_filter.mp (hs hp)).2
    · rintro ⟨hs, hx⟩ p hp
      exact mem_filter.mpr ⟨hs hp, dvd_trans (dvd_prod_of_mem (fun i => i) hp) hx⟩
  rw [g, prod_one_add, family, sum_filter]
  rfl

private def extraPrime (d p : ℕ) : ℕ := if p ∣ d then 1 else p

private theorem local_lcm (d : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Nat.lcm d (mulset s) = d * ∏ p ∈ s, extraPrime d p := by
  apply Nat.dvd_antisymm
  · refine Nat.lcm_dvd (dvd_mul_right _ _) (prod_primes_dvd _ (fun p hp => (hs p hp).prime) ?_)
    intro p hp
    by_cases h : p ∣ d
    · exact dvd_mul_of_dvd_left h _
    · apply dvd_mul_of_dvd_right
      have e : extraPrime d p = p := ite_eq_right h
      exact e ▸ dvd_prod_of_mem (extraPrime d) hp
  · have hc : Nat.Coprime d (∏ p ∈ s, extraPrime d p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      unfold extraPrime
      split
      · exact Nat.coprime_one_right _
      · next h => exact ((hs p hp).coprime_iff_not_dvd.mpr h).symm
    refine hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
      (dvd_trans ?_ (Nat.dvd_lcm_right _ _))
    refine prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    unfold extraPrime
    split
    · exact one_dvd _
    · exact dvd_refl _

private def localTerm (d p : ℕ) : ℝ := (1/((p:ℝ)-2)) / (extraPrime d p : ℝ)

private theorem local_expand (n d : ℕ) :
    (∑ s ∈ (primes n).powerset, coeff s / (Nat.lcm d (mulset s) : ℝ)) =
      (∏ p ∈ primes n, (1 + localTerm d p)) / d := by
  rw [prod_one_add, sum_div]
  refine sum_congr rfl fun s hs => ?_
  have h : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => (mem_filter.mp (mem_powerset.mp hs hp)).2
  rw [local_lcm d h, Nat.cast_mul, Nat.cast_prod, div_mul_eq_div_div_swap]
  unfold coeff localTerm
  rw [← prod_div_distrib]

private theorem local_phi (n d : ℕ) (hd : Odd d) (hle : d ≤ n) :
    (d.totient : ℝ) = (d:ℝ) * ∏ p ∈ primes n, if p ∣ d then 1 - (p:ℝ)⁻¹ else 1 := by
  have hf : d.primeFactors = (primes n).filter (· ∣ d) := by
    ext p
    simp only [Nat.mem_primeFactors, primes, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hp, hp', _⟩
      have hn : p ≠ 2 := by
        rintro rfl
        exact hd.not_two_dvd_nat hp'
      have h2 := hp.two_le
      exact ⟨⟨⟨by omega, (Nat.le_of_dvd hd.pos hp').trans hle⟩, hp⟩, hp'⟩
    · rintro ⟨⟨_, hp⟩, hp'⟩
      exact ⟨hp, hp', hd.pos.ne'⟩
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors d)
  simp only [map_natCast, map_mul, map_prod, map_sub, map_one, map_inv₀] at h
  rw [h, hf, prod_filter]

private theorem local_prime (d p : ℕ) (hp : 3 ≤ p) :
    (1 + localTerm d p) * (if p ∣ d then 1 - (p:ℝ)⁻¹ else 1) =
      1 + 1 / ((p:ℝ)*((p:ℝ)-2)) := by
  by_cases h : p ∣ d
  · simp only [localTerm, extraPrime, h, ite_true, Nat.cast_one, div_one]
    have h2 : (2:ℝ) < p := by exact_mod_cast (show 2 < p from hp)
    have h0 : (p:ℝ) ≠ 0 := by linarith
    have hne : (p:ℝ)-2 ≠ 0 := by linarith
    field_simp
    ring
  · simp only [localTerm, extraPrime, h, ite_false, mul_one]
    rw [div_mul_eq_div_div_swap]

theorem expected (n d : ℕ) (hd : Odd d) (hle : d ≤ n) :
    (∑ s ∈ (primes n).powerset, coeff s / (Nat.lcm d (mulset s) : ℝ)) =
      euler n / d.totient := by
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hφ : (d.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd.pos).ne'
  rw [local_expand, div_eq_div_iff hd0 hφ, local_phi n d hd hle, mul_left_comm,
    ← prod_mul_distrib, mul_comm (d:ℝ)]
  congr 1
  exact prod_congr rfl fun p hp =>
    local_prime d p (mem_Icc.mp (mem_filter.mp hp).1).1

end Band
end
