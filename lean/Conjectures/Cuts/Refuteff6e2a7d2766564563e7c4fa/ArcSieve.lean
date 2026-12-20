import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcSieveThin

-- ArcSieveSeries.lean
section
/-!
The primes dividing d and the rational part of the phase give the
periodic sequence. For the other primes, multiplication by the inverse
sieve density exactly cancels the main density in the discrepancy.
-/

namespace GN06.Arc.Sieve

open Finset GN06.ColumnGraph.PrimeWeights
noncomputable section

variable {R T : Finset ℕ} {d j M : ℕ}

def mass (R : Finset ℕ) : ℝ := ∏ p ∈ R, (1 - 1 / (p:ℝ))⁻¹

def base (T : Finset ℕ) (M r d : ℕ) (a : ℤ) (n : ℕ) : ℂ :=
  (G T (↑(r+M*n)) : ℂ) * phase ((n:ℝ)*((a:ℝ)/d))

theorem mass_cancel (hr : Band R j) : (mass R : ℂ) * (clean R : ℂ) = 1 := by
  have he : mass R = (clean R)⁻¹ := prod_inv_distrib (s := R) (fun p => 1 - 1 / (p:ℝ))
  rw [← Complex.ofReal_mul, he, inv_mul_cancel₀ hr.clean_pos.ne',
    Complex.ofReal_one]

theorem G_nat (R : Finset ℕ) (x : ℕ) :
    G R x = if ∀ p ∈ R, ¬p ∣ x then mass R else 0 := by
  simp only [G, mass, Int.natCast_dvd_natCast]

theorem G_union (hdis : Disjoint R T) (x : ℕ) :
    G (R ∪ T) x = if ∀ p ∈ R, ¬p ∣ x then mass R * G T x else 0 := by
  simp only [G_nat, forall_mem_union, show mass (R ∪ T) = mass R * mass T from prod_union hdis]
  split_ifs <;> simp_all

theorem base_periodic (hd : 0 < d) (ht : ∀ p ∈ T, p ∣ d) (M r : ℕ) (a : ℤ) :
    Function.Periodic (base T M r d a) d := by
  intro n
  have hi : (∀ p ∈ T, ¬p ∣ r+M*(n+d)) ↔ (∀ p ∈ T, ¬p ∣ r+M*n) := by
    rw [Nat.mul_add, ← Nat.add_assoc]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    exact not_congr (Nat.dvd_add_left (dvd_mul_of_dvd_right (ht p hp) M))
  have he : ((n:ℝ) + d) * ((a:ℝ)/d) = n * ((a:ℝ)/d) + a := by
    rw [add_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  rw [base,base,G_nat,G_nat]
  simp only [hi, Nat.cast_add, he, phase_add, phase_int, mul_one]

theorem base_bound (ht : Band T j) (hj : 5 ≤ j) (M r d : ℕ) (a : ℤ) (n : ℕ) :
    ‖base T M r d a n‖ ≤ (2:ℝ)^160 := by
  obtain ⟨h₀,h₁,_⟩ := model hj ht (↑(r+M*n))
  rw [base, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg h₀]
  exact h₁

theorem series_base (T : Finset ℕ) (J M r d : ℕ) (a : ℤ) (β : ℝ) :
    series J M r (G T) ((a:ℝ)/d+β) =
      ∑ n ∈ range J, twist (base T M r d a) β n := by
  apply sum_congr rfl
  intro n _
  rw [twist,base,← Int.natCast_mul,← Int.natCast_add,mul_add,phase_add,mul_assoc]

theorem series_sift (hdis : Disjoint R T) (J M r d : ℕ) (a : ℤ) (β : ℝ) :
    series J M r (G (R ∪ T)) ((a:ℝ)/d+β) =
      (mass R : ℂ) * sift J (fun n => r+M*n) (twist (base T M r d a) β) R ∅ := by
  rw [series_base,sift,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [twist,twist,base,base,G_union hdis]
  simp only [notMem_empty, IsEmpty.forall_iff, forall_const, and_true]
  split <;> simp [mul_assoc]

theorem difference (hr : Band R j) (hdis : Disjoint R T) (J M r d : ℕ) (a : ℤ) (β : ℝ) :
    series J M r (G (R ∪ T)) ((a:ℝ)/d+β) - series J M r (G T) ((a:ℝ)/d+β) =
      (mass R : ℂ) * dev J (fun n => r+M*n) (twist (base T M r d a) β) R ∅ := by
  rw [series_sift hdis, series_base, dev, show den ∅ = 1 by simp [den, GN06.Centers.modulus],
    Complex.ofReal_one, mul_one, mul_sub, ← mul_assoc, mass_cancel hr, one_mul]

theorem compare (hr : Band R j) (ht : Band T j) (hj : 5 ≤ j) (hd : 0 < d)
    (hdis : Disjoint R T) (hD : ∀ p ∈ R, ¬p ∣ d) (hm : ∀ p ∈ R, ¬p ∣ M)
    (htd : ∀ p ∈ T, p ∣ d) (J r : ℕ) (a : ℤ) (β : ℝ) (b : ℕ) :
    ‖series J M r (G (R ∪ T)) ((a:ℝ)/d+β) - series J M r (G T) ((a:ℝ)/d+β)‖ ≤
      (2:ℝ)^160 * ((2:ℝ)^160 * ((J:ℝ) * (2 * ((2:ℝ)^160)^(2^b : ℕ) / (2:ℝ)^(b*j)) +
        (2:ℝ)^(4096*j*j)*d*(1+(J:ℝ)*|β|))) := by
  have hn : 1 ≤ mass R ∧ mass R ≤ (2:ℝ)^160 := normalization hj hr
  rw [difference hr hdis, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hn.1)]
  exact mul_le_mul hn.2 (hr.discrepancy hj hd hD hm (base_periodic hd htd M r a)
    (base_bound ht hj M r d a) (by positivity) r J β b) (norm_nonneg _) (by positivity)

end
end GN06.Arc.Sieve

end

-- ArcSieve.lean
section
/-!
Uniform comparison of the rough weight with the weight using only
primes dividing d. The constant is independent of the progression,
the rational approximation and the scale. The concrete bound uses
b = 500. The proof treats b as a parameter throughout.
-/

namespace GN06.Arc

open Finset GN06.ColumnGraph.Concrete GN06.ColumnGraph.PrimeWeights
noncomputable section

theorem sieve_bound_for (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M K j d : ℕ}, 5 ≤ j →
      (∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j)) → 0 < d →
      ∀ (J r : ℕ) (a : ℤ) (β : ℝ),
      ‖series J M r (G (primes M K)) ((a:ℝ)/d+β) -
        series J M r (G (common M K d)) ((a:ℝ)/d+β)‖ ≤
        (2:ℝ)^160 * ((2:ℝ)^160 * ((J:ℝ) * (C / (2:ℝ)^(b*j)) +
          (2:ℝ)^(4096*j*j)*d*(1+(J:ℝ)*|β|))) := by
  refine ⟨2 * ((2:ℝ)^160)^(2^b : ℕ),
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num))), ?_⟩
  intro M K j d hj hp hd J r a β
  let T := common M K d
  let R := primes M K \ T
  have ht : T ⊆ primes M K := filter_subset ..
  have hr : R ⊆ primes M K := sdiff_subset
  have hb : Sieve.Band (primes M K) j :=
    fun p h => ⟨(mem_primes.mp h).2.1, hp p h⟩
  have hdis : Disjoint R T := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hD (p : ℕ) (h : p ∈ R) : ¬p ∣ d :=
    fun hpd => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hr h,hpd⟩)
  have hm (p : ℕ) (h : p ∈ R) : ¬p ∣ M := (mem_primes.mp (hr h)).2.2
  have htd (p : ℕ) (h : p ∈ T) : p ∣ d := (mem_filter.mp h).2
  have hc := Sieve.compare (hb.subset hr) (hb.subset ht) hj hd hdis hD hm htd J r a β b
  rw [show R ∪ T = primes M K from sdiff_union_of_subset ht] at hc
  exact hc

/-- Truncate after j selected primes with a fixed loss 2^(-500j)
in the main term. This conclusion does not require a reduced r. -/
theorem sieve_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {M K j d : ℕ}, 5 ≤ j →
      (∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j)) → 0 < d →
      ∀ (J r : ℕ) (a : ℤ) (β : ℝ),
      ‖series J M r (G (primes M K)) ((a:ℝ)/d+β) -
        series J M r (G (common M K d)) ((a:ℝ)/d+β)‖ ≤
        (2:ℝ)^160 * ((2:ℝ)^160 * ((J:ℝ) * (C / (2:ℝ)^(500*j)) +
          (2:ℝ)^(4096*j*j)*d*(1+(J:ℝ)*|β|))) := by
  obtain ⟨C,hC,h⟩ := sieve_bound_for 500
  exact ⟨C,zero_lt_one.trans_le hC,h⟩

end
end GN06.Arc

end
