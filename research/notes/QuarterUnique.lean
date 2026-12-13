import QuarterModel

namespace QuarterFifth.Recovery
open Finset Filter OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

theorem unique_rows (T : Finset ℕ) (hp : ∀ d ∈ T, 0 < d) (f g : ℕ → ℝ)
    (h : ∀ e ∈ T, (∑ d ∈ T with e ∣ d, f d) = ∑ d ∈ T with e ∣ d, g d) :
    ∀ d ∈ T, f d = g d := by
  intro d hd
  by_contra hn
  obtain ⟨k,hk,hmax⟩ := exists_max_image (T.filter fun j => f j ≠ g j) id
    ⟨d,mem_filter.mpr ⟨hd,hn⟩⟩
  obtain ⟨hkT,hneq⟩ := mem_filter.mp hk
  let U := T.filter fun j => k ∣ j
  have hu : k ∈ U := mem_filter.mpr ⟨hkT,dvd_refl _⟩
  have he : ∑ i ∈ U.erase k, f i = ∑ i ∈ U.erase k, g i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hne,hiu⟩ := mem_erase.mp hi
    obtain ⟨hit,hki⟩ := mem_filter.mp hiu
    by_contra hne'
    exact hne (le_antisymm (hmax i (mem_filter.mpr ⟨hit,hne'⟩))
      (Nat.le_of_dvd (hp i hit) hki))
  apply hneq
  have hs : ∑ i ∈ U, f i = ∑ i ∈ U, g i := h k hkT
  rw [← sum_erase_add _ _ hu, ← sum_erase_add _ g hu, he] at hs
  exact add_left_cancel hs

theorem model_unique (S : BoundingSieve) (b : ℕ → ℝ)
    (hb : ∀ e ∈ S.prodPrimes.divisors,
      (∑ d ∈ S.prodPrimes.divisors with e ∣ d, b d) = S.totalMass * S.nu e) :
    ∀ d ∈ S.prodPrimes.divisors, b d = canonical S d :=
  unique_rows _ (fun _ hd => Nat.pos_of_mem_divisors hd) b (canonical S)
    (fun e he => (hb e he).trans (canonical_sums S e he).symm)

theorem central_one (N : ℕ) (he : Even N) :
    canonical (centralSieve N he) 1 =
      (centralSieve N he).totalMass * GoldbachRoughFifth.sieveDensity N := by
  simp only [canonical,Nat.primeFactors_one,prod_empty,one_mul,sdiff_empty]
  congr 1
  change (∏ p ∈ (GoldbachRoughFifth.primorial N).primeFactors,
    (1 - GoldbachRoughFifth.progressionDensity p)) = _
  rw [GoldbachRoughFifth.primorial_factors]
  apply prod_congr rfl
  intro p hp
  rw [GoldbachRoughFifth.progressionDensity_prime (mem_filter.mp hp).2.1]


def deficitBound (S : BoundingSieve) (N D : ℕ) : Prop :=
  let w := lowerRosserWeight S.prodPrimes D
  energy (S.prodPrimes.divisors.filter fun d => loss w d ≠ 0)
    (fun d => loss w d * row S N d) (fun d => loss w d * canonical S d) ≤
      0.17^2 * (canonical S 1 - S.totalMass * S.mainSum w)

theorem accurate_iff (S : BoundingSieve) (N D : ℕ) (v : ℝ)
    (hv : canonical S 1 = S.totalMass * v) (hm : 0 < S.totalMass)
    (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    Accurate S N D v ↔ deficitBound S N D := by
  let w := lowerRosserWeight S.prodPrimes D
  constructor
  · rintro ⟨b,h1,hb,_,he⟩
    have hz : energy (S.prodPrimes.divisors.filter fun d => loss w d ≠ 0)
        (fun d => loss w d * row S N d) (fun d => loss w d * canonical S d) =
        energy (S.prodPrimes.divisors.filter fun d => loss w d ≠ 0)
        (fun d => loss w d * row S N d) (fun d => loss w d * b d) := by
      unfold energy
      apply sum_congr rfl
      intro d h
      simp only [model_unique S b hb d (mem_filter.mp h).1]
    change _ ≤ 0.17^2 * (b 1 - S.totalMass * S.mainSum w) at he
    rw [h1,← hv,← hz] at he
    exact he
  · intro he
    refine ⟨canonical S,hv,canonical_sums S,?_,he⟩
    intro d h hn
    have hw := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero hd
    have h0 : 0 ≤ loss w d := sub_nonneg.mpr (hw d (Nat.dvd_of_mem_divisors h))
    exact mul_pos (lt_of_le_of_ne h0 (Ne.symm hn)) (canonical_pos S hm h)

open ExplicitRoughFifth
theorem reduce :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      Accurate (QuarterFifth.centralSieve N he) N (levelFor exponent N)
        (GoldbachRoughFifth.sieveDensity N) ↔
      deficitBound (QuarterFifth.centralSieve N he) N (levelFor exponent N) := by
  filter_upwards [eventually_ge_atTop 6, eventually_support_lt_level
    (show 1 ≤ exponent by norm_num [exponent])] with N hN hd he
  apply accurate_iff _ _ _ _ (central_one N he) _ hd
  change 0 < ((3*N/4 : ℕ) : ℝ) - (((N-1)/4 : ℕ) : ℝ)
  exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))

theorem mass_from_deficit :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      deficitBound (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      2.60 * theta N ≤ Signed.mass N := by
  filter_upwards [reduce,conditional_mass] with N hr hm he h
  exact hm he ((hr he).mpr h)

theorem pairs_from_deficit :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      deficitBound (QuarterFifth.centralSieve N he) N (levelFor exponent N) →
      Signed.moment N ≤ 1.80 * Signed.mass N → Signed.bias N ≤ 0.04 * theta N →
      0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  filter_upwards [mass_from_deficit] with N hm he h
  exact Signed.target N (hm he h)
end QuarterFifth.Recovery

#print axioms QuarterFifth.Recovery.model_unique
#print axioms QuarterFifth.Recovery.reduce
#print axioms QuarterFifth.Recovery.pairs_from_deficit
