import Mathlib

theorem Conjectures.Goldbach.Hpz40mExtend : (by
  classical
  exact
    ∀ (T I : Finset ℕ) (w h : ℕ → ℚ) (f : ℕ → ℕ → ℚ),
      let dot := fun a b : ℕ → ℚ => ∑ t ∈ T, w t * a t * b t
      let d := fun i => dot (f i) (f i)
      let c := fun i => dot h (f i) / d i
      let err := fun (a : ℕ → ℚ) (t : ℕ) => h t - ∑ i ∈ I, a i * f i t
      let g := err c
      (∀ t ∈ T, 0 ≤ w t) → (∀ i ∈ I, 0 < d i) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → dot (f i) (f j) = 0) →
      (∀ i ∈ I, dot g (f i) = 0) ∧
        ∀ a : ℕ → ℚ, dot (err a) (err a) = dot g g + ∑ i ∈ I, d i * (a i - c i)^2) := by
  classical
  intro T I w h f dot d c err g _ hd ho
  have symm (u v : ℕ → ℚ) : dot u v = dot v u := by
    exact Finset.sum_congr rfl fun t _ => by ring
  have expand (a b : ℕ → ℚ) : dot (err a) b =
      dot h b - ∑ i ∈ I, a i * dot (f i) b := by
    unfold dot err
    simp_rw [Finset.mul_sum (s := T)]
    rw [Finset.sum_comm (s := I), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have coeff (a : ℕ → ℚ) (j : ℕ) (hj : j ∈ I) :
      dot (err a) (f j) = (c j - a j) * d j := by
    rw [expand, Finset.sum_eq_single_of_mem j hj (fun i hi ne => by rw [ho i hi j hj ne, mul_zero])]
    change dot h (f j) - a j * d j = (dot h (f j) / d j - a j) * d j
    rw [sub_mul, div_mul_cancel₀ _ (hd j hj).ne']
  have orth (j : ℕ) (hj : j ∈ I) : dot g (f j) = 0 := by
    change dot (err c) (f j) = _
    rw [coeff c j hj, sub_self, zero_mul]
  refine ⟨orth, fun a => ?_⟩
  have along (b : ℕ → ℚ) : dot (err b) g = dot h g := by
    rw [expand, Finset.sum_eq_zero (fun i hi => by rw [symm (f i) g, orth i hi, mul_zero]), sub_zero]
  have mixed : dot g (err a) = dot g g := by
    rw [symm g (err a), along a]
    exact (along c).symm
  change dot (err c) (err a) = _ at mixed
  rw [expand] at mixed
  rw [expand, ← mixed]
  have step : (∑ i ∈ I, c i * dot (f i) (err a)) - (∑ i ∈ I, a i * dot (f i) (err a)) =
      ∑ i ∈ I, d i * (a i - c i)^2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [symm (f i) (err a), coeff a i hi]
    ring
  rw [← step]
  ring
