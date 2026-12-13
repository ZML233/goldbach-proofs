import QuarterBoundary

namespace QuarterFifth.Recovery
open Finset Filter OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- The remaining coprimality test allows powers of primes in d. -/
theorem gcd_switch {P d m : ℕ} (hd : d ∣ P) (hpos : 0 < d) :
    Nat.gcd P (d*m) = d ↔ (P/d).Coprime m := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.gcd_mul_left, Nat.mul_div_cancel_left _ hpos, Nat.Coprime]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hpos (h.trans (mul_one d).symm),
    fun h => by rw [h,mul_one]⟩

noncomputable def row (S : BoundingSieve) (N d : ℕ) : ℝ :=
  ∑ m ∈ (range (N+1)).filter (fun m =>
    d*m ∈ S.support ∧ (S.prodPrimes/d).Coprime m), S.weights (d*m)

theorem row_eq (S : BoundingSieve) (N d : ℕ) (hd : d ∈ S.prodPrimes.divisors)
    (hs : ∀ n ∈ S.support, n ≤ N) :
    row S N d =
      ∑ n ∈ S.support with Nat.gcd S.prodPrimes n = d, S.weights n := by
  have hpos := Nat.pos_of_mem_divisors hd
  have hg := fun m => gcd_switch (m := m) (Nat.dvd_of_mem_divisors hd) hpos
  unfold row
  apply sum_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨_,ht,hc⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨ht,(hg m).mpr hc⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hpos hab
  · intro n hn
    obtain ⟨ht,he⟩ := mem_filter.mp hn
    have h : d ∣ n := he ▸ Nat.gcd_dvd_right S.prodPrimes n
    have eq := Nat.mul_div_cancel' h
    refine ⟨n/d,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.div_le_self n d).trans (hs n ht))),?_,(hg _).mp ?_⟩,eq⟩
    · rwa [eq]
    · rwa [eq]
  · intros; rfl

noncomputable def loss (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  (if d = 1 then 1 else 0) - ∑ e ∈ d.divisors, w e

theorem exchange (S : BoundingSieve) (N : ℕ) (w : ℕ → ℝ)
    (hs : ∀ n ∈ S.support, n ≤ N) :
    gap S w = ∑ d ∈ S.prodPrimes.divisors, loss w d * row S N d := by
  let g := Nat.gcd S.prodPrimes
  have hg : ∀ n ∈ S.support, g n ∈ S.prodPrimes.divisors :=
    fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,S.prodPrimes_ne_zero⟩
  change (∑ n ∈ S.support, S.weights n * loss w (g n)) = _
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro d hd
  rw [row_eq S N d hd hs, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [(mem_filter.mp hn).2, mul_comm]

/-- One-sided relative second moment over an arbitrary subset of rows. -/
noncomputable def energy (T : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ T, (max (b d - a d) 0)^2 / b d

theorem energy_bound (T : Finset ℕ) (a b : ℕ → ℝ)
    (hb : ∀ d ∈ T, 0 < b d) {δ : ℝ} (hd : 0 < δ)
    (he : energy T a b ≤ δ^2 * ∑ d ∈ T, b d) :
    (1-δ) * ∑ d ∈ T, b d ≤ ∑ d ∈ T, a d := by
  have h : 2*δ*((1-δ/2)*(∑ d ∈ T, b d) - ∑ d ∈ T, a d) ≤ energy T a b := by
    unfold energy
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro d ht
    rw [le_div_iff₀ (hb d ht)]
    have hle := mul_le_mul_of_nonneg_left (le_max_left (b d - a d) 0)
      (mul_pos hd (hb d ht)).le
    nlinarith only [hle,sq_nonneg (max (b d - a d) 0 - δ*b d)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,he]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.exchange
#print axioms QuarterFifth.Recovery.energy_bound

namespace QuarterFifth.Recovery
open Finset Filter OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- A model of the gcd rows is specified by its divisibility sums.
    This identity removes the Rosser main term from the combined bound. -/
theorem model_sum (S : BoundingSieve) (w b : ℕ → ℝ)
    (hb : ∀ e ∈ S.prodPrimes.divisors,
      (∑ d ∈ S.prodPrimes.divisors with e ∣ d, b d) = S.totalMass * S.nu e) :
    ∑ d ∈ S.prodPrimes.divisors, loss w d * b d = b 1 - S.totalMass * S.mainSum w := by
  let T := S.prodPrimes.divisors
  have h : (∑ d ∈ T, (∑ e ∈ d.divisors, w e) * b d) = S.totalMass * S.mainSum w := by
    calc
      _ = ∑ d ∈ T, ∑ e ∈ T, if e ∣ d then w e * b d else 0 := by
        apply sum_congr rfl
        intro d hd
        rw [sum_mul, ← sum_filter]
        have ht : T.filter (fun e => e ∣ d) = d.divisors := by
          ext e
          simp only [T, mem_filter,Nat.mem_divisors]
          exact ⟨fun h => ⟨h.2,(Nat.pos_of_mem_divisors hd).ne'⟩,
            fun h => ⟨⟨h.1.trans (Nat.dvd_of_mem_divisors hd),S.prodPrimes_ne_zero⟩,h.1⟩⟩
        rw [ht]
      _ = _ := by
        rw [sum_comm,BoundingSieve.mainSum,mul_sum]
        apply sum_congr rfl
        intro e he
        rw [← sum_filter, ← mul_sum, show (∑ d ∈ T with e ∣ d, b d) = _ from hb e he]
        ring
  unfold loss
  simp_rw [sub_mul]
  rw [sum_sub_distrib,h]
  have hone : 1 ∈ S.prodPrimes.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,S.prodPrimes_ne_zero⟩
  simp [ite_mul,hone]

theorem combined (S : BoundingSieve) (N D : ℕ) (w b : ℕ → ℝ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hw : HasLowerLevelSupport S.prodPrimes D w)
    (hb : ∀ e ∈ S.prodPrimes.divisors,
      (∑ d ∈ S.prodPrimes.divisors with e ∣ d, b d) = S.totalMass * S.nu e)
    (hp : ∀ d ∈ S.prodPrimes.divisors, loss w d ≠ 0 → 0 < loss w d * b d)
    {δ : ℝ} (hd : 0 < δ)
    (he : energy (S.prodPrimes.divisors.filter fun d => loss w d ≠ 0)
      (fun d => loss w d * row S N d) (fun d => loss w d * b d) ≤
      δ^2 * (b 1 - S.totalMass * S.mainSum w)) :
    (1-δ)*b 1 + δ*(S.totalMass * S.mainSum w) - lowerErrSum S D w ≤ S.siftedSum := by
  let T := S.prodPrimes.divisors.filter fun d => loss w d ≠ 0
  have full (f : ℕ → ℝ) : (∑ d ∈ T, loss w d * f d) =
      ∑ d ∈ S.prodPrimes.divisors, loss w d * f d := by
    apply sum_subset (filter_subset _ _)
    intro d h hnot
    have hz : loss w d = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨h,hn⟩)
    rw [hz,zero_mul]
  have hB := (full b).trans (model_sum S w b hb)
  have hA := (full (row S N)).trans (exchange S N w hs).symm
  have h := energy_bound T (fun d => loss w d * row S N d) (fun d => loss w d * b d)
    (fun d h => hp d (mem_filter.mp h).1 (mem_filter.mp h).2) hd (by rw [hB]; exact he)
  rw [hA,hB] at h
  linarith only [h,retain (S := S) D w hw]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.combined
