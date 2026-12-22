import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Marks
import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Pair
import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Sieve

noncomputable section
open Finset Filter
open scoped Classical
namespace QRank

theorem assembled : ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → Even N →
    ∀ (η : ℝ) (f g : ℕ → ℝ → ℝ), 0 ≤ η → η ≤ 1 → ok N f → ok N g →
    (∑ n ∈ I N, pair N (fun j k => R N f j n * R N g k (N-n))) ≤
      K * (2 * twin * fac N * N / L N^2) ∧
    (∑ n ∈ I N, pair N (fun j k => R N f j n * R N g k (N-n) -
      if good N η n then U f j n * U g k (N-n) else 0)) ≤
      K * rate N η * (2 * twin * fac N * N / L N^2) := by
  obtain ⟨B,hB,hpair⟩ := pairs
  obtain ⟨C,hC,hs⟩ := sieveRows
  obtain ⟨D,hD,hd⟩ := loss C hC
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (eventually_large.and hs)
  have ht := twin_pos
  let K := B * (C + D) / (2 * twin)
  refine ⟨K,by unfold K; positivity,N₀,?_⟩
  intro N hN _ heven
  obtain ⟨h,hse⟩ := h₀ N hN
  obtain ⟨hsum,hmark⟩ := hse heven
  intro η f g he _ hf hg
  have hp (n : ℕ) (hn : n ∈ I N) :=
    hpair N h.2.1 h.2.2.2 n hn η f g he hf hg
  have hz : K * (2 * twin * fac N * N / L N^2) = B * (C+D) * Y N := by
    unfold K Y
    rw [show 2*twin*fac N*N / L N^2 = 2*twin * (fac N*N / L N^2) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (by positivity : 2 * twin ≠ 0)]
  constructor
  · rw [hz]
    refine (sum_le_sum (fun n hn => (hp n hn).1)).trans ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD.le) (y_pos h).le)) hB.le
  · rw [mul_right_comm K, hz]
    refine (sum_le_sum (fun n hn => (hp n hn).2)).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have hbad : (∑ n ∈ I N, if good N η n then 0 else B * W N n) =
        B * ∑ n ∈ (I N).filter (fun n => ¬ good N η n), W N n := by
      rw [mul_sum, sum_filter]
      simp only [ite_not]
    rw [hbad]
    refine (add_le_add (mul_le_mul_of_nonneg_left hsum (mul_nonneg hB.le (rate_ge h he).2.2))
      (mul_le_mul_of_nonneg_left (hd N h hsum hmark η he) hB.le)).trans ?_
    exact le_of_eq (by ring)

end QRank
