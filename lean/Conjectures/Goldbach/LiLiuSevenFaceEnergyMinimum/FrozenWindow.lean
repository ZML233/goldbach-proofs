import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.ActualSieve

/-! Compare the actual, nonempty-face central sum with the exact rational
objective of the frozen window-sieve question. The two example moduli enter
only through the certified list of small primes. -/

namespace GoldbachFrozenWindow

open GoldbachDivisorBridge GoldbachWindowCounts GoldbachClassSum
open scoped Classical

def primes (N j : ℕ) :=
  (Finset.range N).filter (fun p =>
    Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N)

noncomputable def semis (N j : ℕ) :=
  (primes N j).filter (fun p =>
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p)

def upper (N j : ℕ) (w : ℕ →₀ ℚ) :=
  ∑ p ∈ primes N j, (∑ d ∈ (N - p).divisors, w d) ^ 2

def nonemptyRows (N : ℕ) :=
  (window N).filter (fun p => Nat.Prime p ∧ face N p ≠ [])

private theorem central_subset {N j : ℕ} (hN : 0 < N) (hj : 3 ≤ j) :
    nonemptyRows N ⊆ primes N j := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpwindow, hpprime, _⟩
  rcases Finset.mem_Ico.mp hpwindow with ⟨hlo, hhi⟩
  have hpN : p < N := by omega
  have hleft : N ≤ 3 * p := by omega
  have hright : 3 * p ≤ 2 * N := by omega
  have hrest := Nat.mul_le_mul_left (j-3) hpN.le
  have hj0 : (j-3)+3=j := by omega
  have hj1 : (j-3)+2=j-1 := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hpprime,
    hleft.trans (Nat.mul_le_mul_right p hj), ?_⟩
  calc j*p = ((j-3)+3)*p := congrArg (· * p) hj0.symm
       _ ≤ ((j-3)+2)*N := by simpa only [Nat.add_mul] using Nat.add_le_add hrest hright
       _ = (j-1)*N := congrArg (· * N) hj1

private theorem rough_no_small {N p j q : ℕ} (hp : p ∈ semis N j)
    (hq : q.Prime) (hqN : q^3 ≤ N) (hd : q ∣ N-p) : False := by
  obtain ⟨r,s,hr,hs,hrs,hrN,he⟩ := (Finset.mem_filter.mp hp).2
  rw [← he] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp hd] at hqN
    exact (Nat.not_le_of_lt hrN) hqN
  · rw [(Nat.prime_dvd_prime_iff_eq hq hs).mp hd] at hqN
    exact (Nat.not_le_of_lt hrN) ((Nat.pow_le_pow_left hrs 3).trans hqN)

private theorem rough_row {N p j : ℕ} (hN : 0 < N) (hp : p ∈ semis N j)
    (w : ℕ →₀ ℚ) (hw : Legal N w) (h1 : w 1 = 1) :
    ∑ d ∈ (N-p).divisors, w d = 1 := by
  have hpN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hm : N-p ≠ 0 := by omega
  have hs : smallFactors N (N-p) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hf, hqN⟩
    rcases Nat.mem_primeFactors.mp hf with ⟨hqp,hd,_⟩
    exact rough_no_small hp hqp hqN hd
  have hrad : smallRad N (N-p) = 1 := by simp [smallRad, hs]
  rw [row_of_rad hm w hw hrad]
  have hcols : columns N 1 = {1} := by
    ext d
    constructor
    · exact fun hd => by simpa using (Finset.mem_filter.mp hd).1
    · intro hd
      have hd1 := Finset.mem_singleton.mp hd
      subst d
      exact Finset.mem_filter.mpr ⟨by simp, by simpa using Nat.one_le_of_lt hN⟩
  simp [reducedRow, hcols, h1]

theorem upper_gt_of_central {N j : ℕ} (hN : N = 32768 ∨ N = 32772) (hj : 3 ≤ j)
    (w : ℕ →₀ ℚ) (hw : Legal N w) (h1 : w 1 = 1)
    (hE : 2 < ∑ p ∈ nonemptyRows N, (∑ d ∈ (N-p).divisors, w d)^2) :
    (↑(semis N j).card : ℚ) + 2 < upper N j w := by
  have hpos : 0 < N := by omega
  have hdis : Disjoint (semis N j) (nonemptyRows N) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hc
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (Finset.mem_filter.mp hc).2.2
    rcases (mem_face hN).mp hq with ⟨hq, hqN, hd⟩
    exact rough_no_small hp hq hqN hd
  let row := fun p : ℕ => (∑ d ∈ (N-p).divisors, w d)^2
  have hsum : ∑ p ∈ semis N j, row p = (↑(semis N j).card : ℚ) := by
    calc ∑ p ∈ semis N j, row p = ∑ _p ∈ semis N j, (1 : ℚ) := by
           apply Finset.sum_congr rfl
           intro p hp
           simp [row, rough_row hpos hp w hw h1]
         _ = _ := by simp
  have hinc : semis N j ∪ nonemptyRows N ⊆ primes N j :=
    Finset.union_subset (Finset.filter_subset _ _) (central_subset hpos hj)
  have hbound : ∑ p ∈ semis N j ∪ nonemptyRows N, row p ≤ upper N j w := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hinc (fun p _ _ => sq_nonneg _)
  rw [Finset.sum_union hdis, hsum] at hbound
  exact lt_of_lt_of_le (add_lt_add_right hE _) hbound

/-- At each of the two moduli the exact frozen inequality fails for every
window parameter j ≥ 3 and every legal rational weight. -/
theorem examples_all_windows {N j : ℕ} (hN : N = 32768 ∨ N = 32772) (hj : 3 ≤ j)
    (w : ℕ →₀ ℚ) (hw : Legal N w) (h1 : w 1 = 1) :
    (↑(semis N j).card : ℚ) + 2 < upper N j w := by
  apply upper_gt_of_central hN hj w hw h1
  rcases hN with rfl | rfl
  · exact GoldbachActualSieve.first_gt_two w hw h1
  · exact GoldbachActualSieve.second_gt_two w hw h1

/-- The extra mandatory prime rows are those whose complementary prime has no
permitted small prime factor. -/
def roughPrimes (N j : ℕ) :=
  (primes N j).filter (fun p => Nat.Prime (N-p) ∧ N < (N-p)^3)

private theorem rough_prime_row {N p j : ℕ} (hp : p ∈ roughPrimes N j)
    (w : ℕ →₀ ℚ) (hw : Legal N w) (h1 : w 1 = 1) :
    ∑ d ∈ (N-p).divisors, w d = 1 := by
  obtain ⟨hprime,hrough⟩ := (Finset.mem_filter.mp hp).2
  have hw0 : w (N-p) = 0 := by
    by_contra hne
    have hc := (hw (N-p) (Finsupp.mem_support_iff.mpr hne)).2.2 (N-p)
    exact (Nat.not_le_of_lt hrough) (hc (by simp [hprime.primeFactors]))
  rw [hprime.divisors]
  simp [Finset.sum_insert, hprime.ne_one.symm, h1, hw0]

/-- Energy beyond both mandatory row classes is strictly greater than two. -/
theorem examples_beyond_prime_and_semi {N j : ℕ} (hN : N = 32768 ∨ N = 32772)
    (hj : 3 ≤ j) (w : ℕ →₀ ℚ) (hw : Legal N w) (h1 : w 1 = 1) :
    (↑(roughPrimes N j).card : ℚ) + (↑(semis N j).card : ℚ) + 2 < upper N j w := by
  have hpos : 0 < N := by omega
  have hdisPS : Disjoint (roughPrimes N j) (semis N j) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hs
    obtain ⟨a,b,ha,hb,_,_,he⟩ := (Finset.mem_filter.mp hs).2
    exact (Nat.not_prime_mul ha.ne_one hb.ne_one) (he ▸ (Finset.mem_filter.mp hp).2.1)
  have hdisRows : Disjoint (roughPrimes N j ∪ semis N j) (nonemptyRows N) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpc hc
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (Finset.mem_filter.mp hc).2.2
    rcases (mem_face hN).mp hq with ⟨hq, hqN, hd⟩
    rcases Finset.mem_union.mp hpc with hp | hs
    · obtain ⟨hprime,hrough⟩ := (Finset.mem_filter.mp hp).2
      rw [(Nat.prime_dvd_prime_iff_eq hq hprime).mp hd] at hqN
      exact (Nat.not_le_of_lt hrough) hqN
    · exact rough_no_small hs hq hqN hd
  let row := fun p : ℕ => (∑ d ∈ (N-p).divisors, w d)^2
  have hbase : ∑ p ∈ roughPrimes N j ∪ semis N j, row p =
      (↑(roughPrimes N j).card : ℚ) + (↑(semis N j).card : ℚ) := by
    calc ∑ p ∈ roughPrimes N j ∪ semis N j, row p =
        ∑ _p ∈ roughPrimes N j ∪ semis N j, (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · simp [row, rough_prime_row hp w hw h1]
          · simp [row, rough_row hpos hp w hw h1]
         _ = _ := by simp [Finset.card_union_of_disjoint hdisPS]
  have hinc : (roughPrimes N j ∪ semis N j) ∪ nonemptyRows N ⊆ primes N j :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (central_subset hpos hj)
  have hbound : ∑ p ∈ (roughPrimes N j ∪ semis N j) ∪ nonemptyRows N, row p ≤ upper N j w :=
    Finset.sum_le_sum_of_subset_of_nonneg hinc (fun p _ _ => sq_nonneg _)
  rw [Finset.sum_union hdisRows, hbase] at hbound
  have hE : 2 < ∑ p ∈ nonemptyRows N, row p := by
    rcases hN with rfl | rfl
    · exact GoldbachActualSieve.first_gt_two w hw h1
    · exact GoldbachActualSieve.second_gt_two w hw h1
  exact lt_of_lt_of_le (add_lt_add_right hE _) hbound

/-- Under the frozen size condition all prime complements in the window count. -/
theorem roughPrimes_eq {N j : ℕ} (hj : 3 ≤ j) (hsize : j^3 < N) :
    roughPrimes N j = (primes N j).filter (fun p => Nat.Prime (N-p)) := by
  ext p
  constructor
  · intro h
    obtain ⟨hp, hprime, _⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hp,hprime⟩
  · intro h
    obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    refine ⟨hp, hprime, ?_⟩
    have hwin := (Finset.mem_filter.mp hp).2.2.2
    have he : j*N = (j-1)*N + N := by
      calc j*N = ((j-1)+1)*N := congrArg (· * N) (by omega)
           _ = _ := by simp [Nat.add_mul]
    have hbudget : N ≤ j*(N-p) := by rw [Nat.mul_sub_left_distrib]; omega
    have hjm : j < N-p := by
      by_contra! hsmall
      have hh := Nat.mul_le_mul_left j hsmall
      have hpow : j^2 ≤ j^3 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_two] at hpow
      omega
    have hstrict : j*(N-p) < (N-p)*(N-p) :=
      Nat.mul_lt_mul_of_pos_right hjm hprime.pos
    have hpow : (N-p)^2 ≤ (N-p)^3 := Nat.pow_le_pow_right hprime.pos (by decide)
    rw [pow_two] at hpow
    exact (lt_of_le_of_lt hbudget hstrict).trans_le hpow

/-- Beyond all prime representations, in the frozen range for the window. -/
theorem examples_beyond_all_prime_and_semi {N j : ℕ} (hN : N = 32768 ∨ N = 32772)
    (hj : 3 ≤ j) (hsize : j^3 < N) (w : ℕ →₀ ℚ) (hw : Legal N w) (h1 : w 1 = 1) :
    (↑((primes N j).filter (fun p => Nat.Prime (N-p))).card : ℚ) +
      (↑(semis N j).card : ℚ) + 2 < upper N j w := by
  simpa only [roughPrimes_eq hj hsize] using examples_beyond_prime_and_semi hN hj w hw h1

end GoldbachFrozenWindow
