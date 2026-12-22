import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Defs
import Conjectures.Goldbach.RoughReflectedGcdAndSquareTail
import Conjectures.Goldbach.RoughUniformSelbergDenominator

noncomputable section
open Finset Filter
open scoped Classical
namespace QRank

-- ReflectedTail and DenEuler are due to carl-joseph-lee.
theorem twin_pos : 0 < twin := DenEuler.Cfac_prod.2

theorem fac_one (N : ℕ) : 1 ≤ fac N := by
  refine one_le_prod₀ ?_
  intro p hp
  have ht : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)

theorem h_range (N n : ℕ) : 0 ≤ H N n ∧ H N n ≤ 1 := by
  have h0 : ∀ p ∈ n.primeFactors, 0 ≤ w N p := by
    intro p _
    exact le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num)
      (Real.log_natCast_nonneg p)) (Real.log_natCast_nonneg N))
  exact ⟨prod_nonneg h0, Finset.prod_le_prod₀ h0 (fun p _ => min_le_left _ _) |>.trans (by simp)⟩

theorem w_range (N n : ℕ) : 0 ≤ W N n ∧ W N n ≤ 1 := by
  obtain ⟨a,b⟩ := h_range N n
  obtain ⟨c,d⟩ := h_range N (N-n)
  exact ⟨mul_nonneg a c, (mul_le_mul b d c zero_le_one).trans (by simp)⟩

theorem mem_bounds {N n : ℕ} (h : n ∈ I N) : 2 ≤ n ∧ n ≤ N ∧ 2 ≤ N-n ∧ N-n ≤ N := by
  obtain ⟨_,_⟩ := mem_Ico.mp h
  omega

private theorem card_fac (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2 * L N := by
  have hp : ∀ p ∈ N.primeFactors, (2:ℝ) ≤ p :=
    fun p h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have h : ∑ p ∈ N.primeFactors, 1 / (2:ℝ) ≤ L N := calc
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p := sum_le_sum fun p h =>
      le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
        (Real.log_le_log (by norm_num) (hp p h))
    _ = Real.log (∏ p ∈ N.primeFactors, (p:ℝ)) :=
      (Real.log_prod fun p h => by linarith [hp p h]).symm
    _ ≤ _ := Real.log_le_log (prod_pos fun p h => by linarith [hp p h])
      (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  rw [sum_const, nsmul_eq_mul] at h
  linarith

def cut (N : ℕ) := ⌊(L N)^4⌋₊
def exceptions (N : ℕ) :=
  Icc 1 ⌊(N:ℝ) / L N^3⌋₊ ∪
  ((Icc 1 N).filter fun n => ∃ p ∈ Ioc (cut N) N, p^2 ∣ n) ∪
  ((Icc 1 N).filter fun n => ∃ p ∈ N.primeFactors.filter (cut N < ·), p ∣ n)

private theorem count_cov (N : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ T, 1 ≤ f p) :
    (((Icc 1 N).filter fun n => ∃ p ∈ T, f p ∣ n).card : ℝ) ≤
      N * ∑ p ∈ T, (f p : ℝ)⁻¹ := by
  have h := ReflectedTail.cover (N := N) ((Icc 1 N).filter fun n => ∃ p ∈ T, f p ∣ n)
    T f N (fun _ => 1) (fun _ => zero_le_one) (fun _ hn => mem_filter.mp hn) hf
    (fun p _ => by simpa [Nat.card_Icc, div_eq_mul_inv] using
      (Nat.cast_div_le (m := N) (n := f p) (α := ℝ)))
  simpa using h

theorem exc_card (N : ℕ) (hN : 0 < N) (hL : 3 ≤ L N) :
    ((exceptions N).card : ℝ) ≤ 5 * ((N:ℝ)/L N^3) := by
  have hl : 0 < L N := by linarith
  have h4 : (3:ℝ)^4 ≤ L N^4 := pow_le_pow_left₀ (by norm_num) hL 4
  have hc : L N^4 ≤ 2 * (cut N:ℝ) := by
    unfold cut
    linarith [Nat.lt_floor_add_one (L N ^ 4)]
  have h1 : 1 ≤ cut N := Nat.le_floor (by push_cast; linarith)
  have hc0 : (0:ℝ) < cut N := by exact_mod_cast h1
  let T := N.primeFactors.filter (cut N < ·)
  have ht : (∑ p ∈ T, (p:ℝ)⁻¹) ≤ 2 / L N^3 := calc
    _ ≤ ∑ _p ∈ T, (L N^4)⁻¹ := sum_le_sum fun p hp =>
      inv_anti₀ (by positivity : 0 < L N^4)
        ((Nat.floor_lt (by positivity : 0 ≤ L N^4)).mp (mem_filter.mp hp).2).le
    _ = (T.card:ℝ) * (L N^4)⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * L N * (L N^4)⁻¹ := mul_le_mul_of_nonneg_right
      (le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (card_fac N hN)) (by positivity)
    _ = _ := by field_simp
  have hs : (∑ p ∈ Ioc (cut N) N, ((p^2 : ℕ):ℝ)⁻¹) ≤ 2 / L N^3 :=
    (ReflectedTail.tail_sq N _ h1).trans (by
      rw [div_le_div_iff₀ hc0 (by positivity)]
      have h3 : L N^3 ≤ L N^4 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith)
  have hs' := (count_cov N (Ioc (cut N) N) (·^2) (fun p hp =>
    Nat.one_le_pow _ _ (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hp).1))).trans
      (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  have ht' := (count_cov N T id (fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le)).trans
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have he : ((Icc 1 ⌊(N:ℝ) / L N^3⌋₊).card : ℝ) ≤ (N:ℝ) / L N^3 := by
    simpa [Nat.card_Icc] using (Nat.floor_le (by positivity : 0 ≤ (N:ℝ) / L N^3))
  have cu (a b : Finset ℕ) : ((a ∪ b).card : ℝ) ≤ a.card + (b.card:ℝ) := by
    exact_mod_cast card_union_le a b
  unfold exceptions
  refine (cu _ _).trans ((add_le_add ((cu _ _).trans (add_le_add he hs')) ht').trans ?_)
  exact le_of_eq (by ring)
