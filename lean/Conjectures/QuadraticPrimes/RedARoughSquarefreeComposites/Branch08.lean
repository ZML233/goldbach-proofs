import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch02
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch03
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch04
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch07

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch08_assemble (hraw : RawPair1323) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p q : ℕ, X < n ∧ n ≤ 2*X ∧ Even n ∧ Squarefree (n^2+1) ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n^2+1 ∧ q ∣ n^2+1 ∧
      n^1323 < p^1000 ∧ n < q^5 ∧ q^4 < n := by
  obtain ⟨X₀, hX₀, hmain⟩ := hraw
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  obtain ⟨n, p, m, q, w⟩ := hmain X hX
  exact ⟨n, p, q, w.hXn, w.hn2X, w.heven, w.hsf, w.hp, w.hq,
    branch07_p_ne_q w, branch02_p_dvd w, branch03_q_dvd w,
    w.hlarge, w.hnq5, branch04_q4_lt_n w⟩

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
