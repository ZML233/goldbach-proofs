import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffPow : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ) (n : ℕ), MeromorphicAt f z → meromorphicTrailingCoeffAt (fun x => (f x) ^ n) z = (meromorphicTrailingCoeffAt f z) ^ n) := by
  intro f z n hf
  have key : ∀ g : ℂ → ℂ, MeromorphicAt g z →
      meromorphicTrailingCoeffAt (fun x => (g x) ^ n) z = (meromorphicTrailingCoeffAt g z) ^ n := by
    intro g hg
    have hfn : (fun x => (g x) ^ n) = fun x => ∏ i ∈ Finset.range n, g x := by
      funext x; simp
    rw [hfn, meromorphicTrailingCoeffAt_fun_prod (f := fun _ => g) (s := Finset.range n)
      (fun i _ => hg)]
    rw [Finset.prod_const, Finset.card_range]
  exact key f hf
