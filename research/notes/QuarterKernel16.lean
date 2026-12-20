import QuarterSpike15
namespace QuarterFifth.Dyadic11
open Finset
noncomputable section

/-- Real part of the Fourier pairing integrated on a chosen set of arcs. -/
def pair16 (I J : Finset ℕ) (f g : ℕ → ℝ) (K : ℕ → ℝ) :=
  ∑ n ∈ I, ∑ p ∈ J, f n * g p * K (n+p)

theorem signedPair16 (I J : Finset ℕ) (f h g K : ℕ → ℝ) :
    pair16 I J f g K - pair16 I J h g K =
    pair16 I J (fun i => f i - h i) g K := by
  unfold pair16
  simp only [sub_mul,sum_sub_distrib]

theorem kernel16 (I J : Finset ℕ) (f g K : ℕ → ℝ) (N : ℕ)
    (h : ∀ n ∈ I, n ≤ N) :
    pair16 I J f g (fun t => (if t = N then 1 else 0) - K t) =
    (∑ n ∈ I, if N-n ∈ J then f n * g (N-n) else 0) - pair16 I J f g K := by
  unfold pair16
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hh := h n hn
  have he (p : ℕ) : n+p=N ↔ p=N-n := by omega
  simp [he, mul_ite]

/-- Integer-valued signed multiplicities retain energy even after matching. -/
theorem massEnergy16 (I : Finset ℕ) (w : ℕ → ℤ) :
    |∑ n ∈ I, (w n : ℝ)| ≤ ∑ n ∈ I, (w n : ℝ)^2 := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n _
  have h : |w n| ≤ (w n)^2 := by
    rw [← sq_abs]
    rcases eq_or_ne |w n| 0 with he|he
    · simp [he]
    · have hh := abs_nonneg (w n)
      have h1 : 1 ≤ |w n| := by omega
      nlinarith
  exact_mod_cast h

theorem barrier16 {F G A B N L : ℝ} (hn : 0 < N) (hl : 0 < L)
    (hf : 0.06*N ≤ L*F) (hg : N*L ≤ G)
    (ha : L*A ≤ 0.03*N) (hb : B ≤ 0.5*N*L) :
    0.015*N^2 ≤ (F-A)*(G-B) := by
  have h1 : 0.03*N ≤ L*(F-A) := by linarith
  have h2 : 0.5*N*L ≤ G-B := by linarith
  have hh := mul_le_mul h1 h2 (by positivity) (by linarith [show 0 < 0.03*N by positivity])
  apply le_of_mul_le_mul_left _ hl
  linarith only [hh]

end
end QuarterFifth.Dyadic11
