import Mathlib
import Conjectures.CenterManuscripts.BinomialMaximizerLimit.Approx
import Conjectures.CenterManuscripts.BinomialMaximizerLimit.Grid
import Conjectures.CenterManuscripts.BinomialMaximizerLimit.Shape

/- Based on the problem of Ziyu Neroli, The largest iterated binomial coefficient, revision 846b13f23c. -/

theorem Conjectures.CenterManuscripts.BinomialMaximizerLimit : (by
  classical
  exact ∀ d : ℕ, let C := fun n k : ℕ => (fun a : ℕ => a.choose k)^[d] (n.choose k); let eq := fun x : ℝ => (x - d / ((d:ℝ)+1))*Real.log (1-x) - x*Real.log x = 0; ∃ θ ∈ Set.Ioo (0:ℝ) 1, eq θ ∧ (∀ y ∈ Set.Ioo (0:ℝ) 1, eq y → y = θ) ∧ ∀ k : ℕ → ℕ, (∀ n, k n ≤ n ∧ ∀ j ≤ n, C n j ≤ C n (k n)) → Filter.Tendsto (fun n => (k n : ℝ)/n) Filter.atTop (nhds θ)) := by
  intro d
  obtain ⟨θ, ht, root, unique, strict⟩ := BinMax.shape d
  refine ⟨θ, ht, root, unique, ?_⟩
  intro k hmax
  apply BinMax.grid_argmax (fun x : ℝ => x^d * Real.binEntropy x) (BinMax.score d) θ k
    ((continuous_id.pow d).mul Real.binEntropy_continuous).continuousOn ⟨ht.1.le, ht.2.le⟩
    strict (BinMax.uniform d)
  intro n
  refine ⟨(hmax n).1, ?_⟩
  intro j hj
  exact div_le_div_of_nonneg_right (BinMax.nat_log_mono ((hmax n).2 j hj)) (by positivity)
