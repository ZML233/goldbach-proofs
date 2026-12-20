import Mathlib

private lemma pair_sq_expand {α : Type*} (S : Finset α) (w a : α → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) ^ 2) =
      2 * ((∑ i ∈ S, w i) * (∑ i ∈ S, w i * (a i) ^ 2) - (∑ i ∈ S, w i * a i) ^ 2) := by
  have h1 : ∀ i ∈ S,
      (∑ j ∈ S, w i * w j * (a i - a j) ^ 2) =
        w i * (a i) ^ 2 * (∑ j ∈ S, w j) -
        2 * (w i * a i) * (∑ j ∈ S, w j * a j) +
        w i * (∑ j ∈ S, w j * (a j) ^ 2) := by
    intro i _
    have hterm : ∀ j ∈ S,
        w i * w j * (a i - a j) ^ 2 =
          (w i * (a i) ^ 2 * w j - 2 * (w i * a i) * (w j * a j)) +
          w i * (w j * (a j) ^ 2) := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have h2 : (∑ i ∈ S, 2 * (w i * a i)) = 2 * ∑ i ∈ S, w i * a i := by
    rw [← Finset.mul_sum]
  rw [h2]
  ring

theorem Conjectures.Goldbach.Hpz63sScatter : (by
  classical
  exact
    ∀ (n : ℕ) (w a : Fin n → ℝ) (G : Finset (Fin n)) (b : ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      let u := ∑ i, w i * a i
      let p := ∑ i ∈ G, w i
      let D := fun S : Finset (Fin n) =>
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j)^2
      (∑ i ∈ Gᶜ, w i * a i) ≤ b →
      2 * (max 0 ((1-p)*u-b))^2 + (1-p)*D G + p*D Gᶜ ≤
        2*p*(1-p)*(∑ i, w i * (a i - u)^2)) := by
  classical
  intro n w a G b _hw hw1 u p D hb
  set q : ℝ := ∑ i ∈ Gᶜ, w i
  set sG : ℝ := ∑ i ∈ G, w i * a i
  set sB : ℝ := ∑ i ∈ Gᶜ, w i * a i
  set qG : ℝ := ∑ i ∈ G, w i * (a i) ^ 2
  set qB : ℝ := ∑ i ∈ Gᶜ, w i * (a i) ^ 2
  have hpq : p + q = 1 := by
    have h := Finset.sum_add_sum_compl G w
    simpa [p, q, hw1] using h
  have hs : sG + sB = u := by
    have h := Finset.sum_add_sum_compl G (fun i => w i * a i)
    simpa [sG, sB, u] using h
  have hQ : qG + qB = ∑ i : Fin n, w i * (a i) ^ 2 := by
    have h := Finset.sum_add_sum_compl G (fun i => w i * (a i) ^ 2)
    simpa [qG, qB] using h
  have hDG : D G = 2 * (p * qG - sG ^ 2) := pair_sq_expand G w a
  have hDB : D Gᶜ = 2 * (q * qB - sB ^ 2) := pair_sq_expand Gᶜ w a
  have hV : (∑ i : Fin n, w i * (a i - u) ^ 2) = (∑ i : Fin n, w i * (a i) ^ 2) - u ^ 2 := by
    have hterm : ∀ i : Fin n,
        w i * (a i - u) ^ 2 = (w i * (a i) ^ 2 - 2 * u * (w i * a i)) + u ^ 2 * w i := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw1]
    change (∑ i : Fin n, w i * (a i) ^ 2) - 2 * u * u + u ^ 2 * 1 =
      (∑ i : Fin n, w i * (a i) ^ 2) - u ^ 2
    ring
  have hid :
      2 * ((1 - p) * u - sB) ^ 2 + (1 - p) * D G + p * D Gᶜ =
        2 * p * (1 - p) * ∑ i : Fin n, w i * (a i - u) ^ 2 := by
    rw [hDG, hDB, hV, ← hQ]
    have hq_eq : q = 1 - p := by linarith
    have hsG_eq : sG = u - sB := by linarith
    rw [hq_eq, hsG_eq]
    ring
  have hmax_sq : (max 0 ((1 - p) * u - b)) ^ 2 ≤ ((1 - p) * u - sB) ^ 2 := by
    by_cases h0 : 0 ≤ (1 - p) * u - b
    · rw [max_eq_right h0]
      have hle : (1 - p) * u - b ≤ (1 - p) * u - sB := by linarith
      nlinarith
    · rw [max_eq_left (le_of_not_ge h0)]
      nlinarith
  linarith
