import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSepRademacherRms : (by classical exact ∀ {J : Type*} [Fintype J] (a : J → ℝ), Finset.expect Finset.univ (fun b : J → Bool => (∑ i, a i * (if b i then (-1 : ℝ) else 1)) ^ 2) = ∑ i, a i ^ 2) := by
  classical
  intro J _ a
  let v := fun (b : J → Bool) (i : J) => a i * (if b i then (-1 : ℝ) else 1)
  change Finset.expect Finset.univ (fun b => (∑ i, v b i)^2) = _
  simp only [sq, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have he (b : J → Bool) : v b i * v b i = a i * a i := by
      cases hb : b i <;> simp [v, hb]
    simp only [he, Fintype.expect_const]
  · intro j _ hji
    let flip := fun (b : J → Bool) (k : J) => if k = i then !(b k) else b k
    have hf : Function.Involutive flip := by
      intro b
      funext k
      by_cases h : k = i <;> simp [flip, h]
    have h := Fintype.expect_bijective flip hf.bijective
      (fun b => v b j * v b i) (fun b => -(v b j * v b i)) (by
        intro b
        cases hb : b i <;> cases hc : b j <;> simp [v, flip, hji, hb, hc])
    rw [Finset.expect_neg_distrib] at h
    linarith only [h]
  · simp
