import Conjectures.Goldbach.RoughProfileMajorApproximation.Factors
import Conjectures.Goldbach.RoughProfileMajorApproximation.Transfer
import Conjectures.Goldbach.RoughProfileMajorApproximation.Phases

/-! # Comparison for every real endpoint -/

section RPPrefixPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset

lemma cutoff {X N : ℕ} {T : ℝ} (hn : N = min (2*X) ⌊T⌋₊) {n : ℕ}
    (h1 : 2 ≤ n) (hx : n ≤ 2*X) : (n:ℝ) ≤ T ↔ n ≤ N := by
  rw [hn,le_min_iff,and_iff_right hx]
  exact (Nat.le_floor_iff' (by omega : n ≠ 0)).symm

lemma norm_cut (X : ℕ) (T : ℝ) :
    (∑ n ∈ (Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ T), (log (n:ℝ))⁻¹) =
    nums (min (2*X) ⌊T⌋₊) := by
  unfold nums
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter,mem_Icc]
  by_cases h : 2 ≤ n
  · rw [← Nat.le_floor_iff' (show n ≠ 0 by omega),le_min_iff]
    tauto
  · tauto

lemma match_nat {X N : ℕ} {T : ℝ} (hn : N = min (2*X) ⌊T⌋₊) (hN : 2 ≤ N)
    (i q b : ℕ) :
    (∑ n ∈ (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ T ∧ n ≡ b [MOD q]), f i n) =
    Nt i X (log N) (fun n => n ≡ b [MOD q]) := by
  unfold Nt
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter]
  refine and_congr_right fun h => ?_
  have hm := mem_Icc.mp (mem_filter.mp h).1
  rw [log_le_log_iff (by exact_mod_cast (show 0 < n from by omega))
    (by exact_mod_cast (show 0 < N from by omega)), Nat.cast_le, cutoff hn hm.1 hm.2]

lemma abs_price {a b c d K X L : ℝ} (n : ℕ) (hL : 5 ≤ L) (hx : 0 ≤ X)
    (hk : 0 ≤ K) (hk' : K ≤ 3)
    (ha : |a-b| ≤ X/L^(n+1)) (hb : |b-K*c| ≤ X/L^(n+1))
    (hc : |d-c| ≤ X/L^(n+1)) :
    |a - K*d| ≤ X/L^n := by
  have hp : 0 < L := by linarith
  have he : |K*c - K*d| ≤ 3*(X/L^(n+1)) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hk,abs_sub_comm]
    exact mul_le_mul hk' hc (abs_nonneg _) (by norm_num)
  have hsum := (abs_sub_le a (K*c) (K*d)).trans
    (add_le_add ((abs_sub_le a b (K*c)).trans (add_le_add ha hb)) he)
  refine hsum.trans ?_
  calc
    _ = (5/L) * (X / L^n) := by rw [pow_succ];field_simp;ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr hL)

lemma profiles {k i : ℕ} (hi : i ≤ 3) (hk : k = rnk i) (hm : 0 ≤ mass k i)
    (hm' : mass k i ≤ 3) : Profiles i (mass k i) := by
  unfold Profiles
  filter_upwards [nat_tuple (5000+1),tuple_ap (5000+1),li_small (5000+1),log_large 5] with
    X hn ht hl hL
  intro q hq hqL b hb T
  rw [norm_cut]
  let N := min (2*X) ⌊T⌋₊
  by_cases hN : 2 ≤ N
  · rw [match_nat (N:=N) rfl hN]
    have hu : log (N:ℝ) ≤ top X := by
      have he : N ≤ 2*X := min_le_left _ _
      exact log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast he)
    have hq' : (1:ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq : 1 ≤ q.totient)
    exact abs_price 5000 hL (by positivity) (div_nonneg hm (by positivity))
      ((div_le_self hm hq').trans hm')
      (hn k i hi hk _ _) (ht q hq hqL k ((hk ▸ rnk_le i) : k ≤ 2) i _ hu b hb) (hl N hN)
  · have he : (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ T ∧ n ≡ b [MOD q]) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n h
      have h1 := mem_filter.mp h
      have h2 := mem_Icc.mp (mem_filter.mp h1.1).1
      exact hN (h2.1.trans ((cutoff rfl h2.1 h2.2).mp h1.2.1))
    rw [he, sum_empty,nums, Icc_eq_empty_of_lt (not_le.mp hN), sum_empty,
      mul_zero,sub_zero,abs_zero]
    positivity

end RPM
end

end RPPrefixPart
