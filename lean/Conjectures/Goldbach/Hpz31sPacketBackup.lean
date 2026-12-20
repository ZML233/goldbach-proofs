import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz31sPacketBackup : (by
  classical
  exact
    ∀ (G : Finset ℕ) (w : ℕ → ℕ) (L H t : ℤ),
      0 ≤ t → (G.card : ℤ) * t ≤ L → L ≤ (∑ i ∈ G, (w i : ℤ)) →
      (∑ i ∈ G, (w i : ℤ)^2) ≤ H →
      (L - G.card*t)^2 ≤ ((G.filter fun i => t < (w i : ℤ)).card : ℤ) *
        (H + G.card*t^2 - 2*t*L)) := by
  classical
  intro G w L H t ht hLt hLsum hH
  let P : Finset ℕ := G.filter (fun i => t < (w i : ℤ))
  let A : ℤ := L - (G.card : ℤ) * t
  let B : ℤ := ∑ i ∈ G, ((w i : ℤ) - t)
  let Ap : ℤ := ∑ i ∈ P, ((w i : ℤ) - t)
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    linarith
  have hB_eq : B = (∑ i ∈ G, (w i : ℤ)) - (G.card : ℤ) * t := by
    dsimp only [B]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hA_le_B : A ≤ B := by
    linarith [hB_eq, hLsum]
  have hsplit : B = Ap + ∑ i ∈ G.filter (fun i => ¬ t < (w i : ℤ)),
      ((w i : ℤ) - t) := by
    dsimp only [B, Ap, P]
    have h := Finset.sum_filter_add_sum_filter_not (s := G)
      (p := fun i => t < (w i : ℤ)) (f := fun i => (w i : ℤ) - t)
    exact h.symm
  have hneg : ∑ i ∈ G.filter (fun i => ¬ t < (w i : ℤ)),
      ((w i : ℤ) - t) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hnot : ¬ t < (w i : ℤ) := (Finset.mem_filter.1 hi).2
    omega
  have hB_le_Ap : B ≤ Ap := by
    rw [hsplit]
    linarith
  have hAp0 : 0 ≤ Ap := by linarith
  have hCauchy : Ap^2 ≤ (P.card : ℤ) * ∑ i ∈ P, ((w i : ℤ) - t)^2 := by
    simpa [Ap, P] using
      (sq_sum_le_card_mul_sum_sq (s := P) (f := fun i => (w i : ℤ) - t))
  have hPsq_le : ∑ i ∈ P, ((w i : ℤ) - t)^2 ≤
      ∑ i ∈ G, ((w i : ℤ) - t)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro i hi hnot
      positivity
  have hExpand : ∑ i ∈ G, ((w i : ℤ) - t)^2 =
      (∑ i ∈ G, (w i : ℤ)^2) - 2 * t * (∑ i ∈ G, (w i : ℤ)) +
        (G.card : ℤ) * t^2 := by
    calc
      ∑ i ∈ G, ((w i : ℤ) - t)^2
          = ∑ i ∈ G, ((w i : ℤ)^2 - 2 * t * (w i : ℤ) + t^2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i ∈ G, (w i : ℤ)^2) - (∑ i ∈ G, 2 * t * (w i : ℤ)) +
            ∑ i ∈ G, t^2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i ∈ G, (w i : ℤ)^2) - 2 * t * (∑ i ∈ G, (w i : ℤ)) +
            (G.card : ℤ) * t^2 := by
              have hcross : ∑ i ∈ G, 2 * t * (w i : ℤ) =
                  2 * t * (∑ i ∈ G, (w i : ℤ)) := by
                rw [Finset.mul_sum]
              have hconst : ∑ i ∈ G, t^2 = (G.card : ℤ) * t^2 := by
                rw [Finset.sum_const]
                simp [nsmul_eq_mul]
              rw [hcross, hconst]
  have hsum_sq_bound : ∑ i ∈ G, ((w i : ℤ) - t)^2 ≤
      H + (G.card : ℤ) * t^2 - 2 * t * L := by
    rw [hExpand]
    have hle : t * L ≤ t * (∑ i ∈ G, (w i : ℤ)) :=
      mul_le_mul_of_nonneg_left hLsum ht
    nlinarith [hH, hle]
  have hA_sq_le : A^2 ≤ Ap^2 := by
    have h1 : 0 ≤ Ap - A := by linarith
    have h2 : 0 ≤ Ap + A := by linarith
    have hm := mul_nonneg h1 h2
    nlinarith
  have hTnonneg : (0 : ℤ) ≤ (P.card : ℤ) := by
    exact_mod_cast Nat.zero_le P.card
  calc
    (L - (G.card : ℤ) * t)^2 = A^2 := by rfl
    _ ≤ Ap^2 := hA_sq_le
    _ ≤ (P.card : ℤ) * ∑ i ∈ P, ((w i : ℤ) - t)^2 := hCauchy
    _ ≤ (P.card : ℤ) * ∑ i ∈ G, ((w i : ℤ) - t)^2 :=
          mul_le_mul_of_nonneg_left hPsq_le hTnonneg
    _ ≤ (P.card : ℤ) * (H + (G.card : ℤ) * t^2 - 2 * t * L) :=
          mul_le_mul_of_nonneg_left hsum_sq_bound hTnonneg
