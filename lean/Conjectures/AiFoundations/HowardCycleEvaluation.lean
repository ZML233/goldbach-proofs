import Mathlib

theorem Conjectures.AiFoundations.HowardCycleEvaluation : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Fin n, ∀ r v : Fin n → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 → (∀ i, v i = r i + d * v (f i)) →
    ∀ i : Fin n, ∀ a b : ℕ, 0 < b → f^[a+b] i = f^[a] i →
    (1-d^b)*v i =
    (1-d^b)*(∑ t ∈ Finset.range a, d^t*r (f^[t] i)) +
    d^a*(∑ t ∈ Finset.range b, d^t*r (f^[a+t] i))) := by
  intro n f r v d _ _ h i a b _ hb
  have expand (m : ℕ) (j : Fin n) :
      v j = (∑ t ∈ Finset.range m, d^t * r (f^[t] j)) + d^m * v (f^[m] j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ, Function.iterate_succ_apply']
      calc
        _ = _ := ih
        _ = _ := by rw [h (f^[m] j)]; ring
  have back : f^[b] (f^[a] i) = f^[a] i := by
    rw [← Function.iterate_add_apply, Nat.add_comm b a, hb]
  have h1 := expand b (f^[a] i)
  rw [back] at h1
  have sh (t : ℕ) : f^[a+t] i = f^[t] (f^[a] i) := by
    rw [Nat.add_comm a t, Function.iterate_add_apply]
  simp only [sh]
  rw [expand a i]
  linear_combination d^a * h1
