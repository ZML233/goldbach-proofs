import Mathlib

theorem Conjectures.Goldbach.Hpx24sCutPass : (by
  classical
  exact
    ∀ (p m n r d : ℕ) (K : Fin p → Fin m → Fin n → ℚ)
        (R : Fin r → Fin m → Fin n → ℚ) (S : Fin d → Fin n → ℚ)
        (A : Fin p → Fin r → ℚ) (B : Fin p → Fin m → Fin d → ℚ)
        (s : Fin d → Fin n) (W : Fin d → Fin d → ℚ),
      (∀ x a y, K x a y = ∑ i, A x i * R i a y) →
      (∀ x a y, K x a y = ∑ j, B x a j * S j y) →
      (∀ j k, (∑ t, S j (s t) * W t k) = if j = k then 1 else 0) →
      ∀ (u : Fin p → ℚ) (v : Fin m → ℚ) (k : Fin d),
        (∑ x, ∑ a, u x * v a * B x a k) =
        ∑ i, (∑ x, u x * A x i) * (∑ a, ∑ t, v a * R i a (s t) * W t k)) := by
  classical
  intro p m n r d K R S A B s W hA hB hRight u v k
  have extract (x : Fin p) (a : Fin m) :
      B x a k = ∑ t, K x a (s t)*W t k := by
    symm
    calc
      _ = ∑ t, ∑ j, B x a j * (S j (s t)*W t k) := by
        simp_rw [hB,Finset.sum_mul,mul_assoc]
      _ = ∑ j, ∑ t, B x a j * (S j (s t)*W t k) := Finset.sum_comm
      _ = ∑ j, B x a j * (if j=k then 1 else 0) := by
        simp_rw [← Finset.mul_sum,hRight]
      _ = _ := by simp [mul_ite]
  let H (x : Fin p) (a : Fin m) (t : Fin d) (i : Fin r) :=
    (u x*A x i)*(v a*R i a (s t)*W t k)
  calc
    _ = ∑ x, ∑ a, ∑ t, ∑ i, H x a t i := by
      simp_rw [extract,hA,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [H]
      ring
    _ = ∑ x, ∑ a, ∑ i, ∑ t, H x a t i := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ x, ∑ i, ∑ a, ∑ t, H x a t i :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ i, ∑ x, ∑ a, ∑ t, H x a t i := Finset.sum_comm
    _ = _ := by simp_rw [Finset.sum_mul,Finset.mul_sum,H]
