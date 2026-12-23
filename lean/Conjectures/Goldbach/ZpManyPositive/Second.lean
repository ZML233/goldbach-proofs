import Conjectures.Goldbach.ZpManyPositive.Block
import Conjectures.Goldbach.CentralSecondMoment

namespace ZpMass

open Finset Filter

theorem raw_second (hc : ∀ {X n : ℕ}, 8 ≤ X → n ∈ Ioc X (2*X) →
    0 ≤ raw X n ∧ raw X n ≤ GoldbachFiniteSieve.centralMass n) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ (Ioc X (2*X)).filter Even, (raw X n / (2*(X:ℝ)))^2) ≤ d * X := by
  have hmain : ∃ K : ℝ, 0 < K ∧ ∃ A : ℕ, ∀ X ≥ A,
      (∑ n ∈ (Icc X (2*X)).filter Even, (GoldbachFiniteSieve.centralMass n)^2) ≤
        K * (X:ℝ)^3 := Conjectures.Goldbach.CentralSecondMoment
  obtain ⟨K, hK, A, hA⟩ := hmain
  refine ⟨K/4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (8:ℕ)] with X hXA hX
  have hpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  simp only [div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (by positivity : 0 < (2*(X:ℝ))^2)).mpr
  calc
    _ ≤ ∑ n ∈ (Ioc X (2*X)).filter Even, (GoldbachFiniteSieve.centralMass n)^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨h0, hle⟩ := hc hX (mem_filter.mp hn).1
      exact pow_le_pow_left₀ h0 hle 2
    _ ≤ ∑ n ∈ (Icc X (2*X)).filter Even, (GoldbachFiniteSieve.centralMass n)^2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hI, hEven⟩ := mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.le, hhi⟩, hEven⟩
      · exact fun n _ _ => sq_nonneg _
    _ ≤ K * (X:ℝ)^3 := hA X hXA
    _ = _ := by ring

end ZpMass
