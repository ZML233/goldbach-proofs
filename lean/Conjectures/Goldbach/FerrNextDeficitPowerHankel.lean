import Mathlib
import Conjectures.Goldbach.FerrNextDeficitPairCount

-- Choose r distinct rows and the first r powers, also when r is zero.
private theorem powerEvaluationRank {α : Type*} [Fintype α] (x : α → ℝ)
    (hx : Function.Injective x) (m : ℕ) :
    (Matrix.of fun (a : α) (i : Fin m) => x a ^ i.val).rank =
      min m (Fintype.card α) := by
  classical
  let V : Matrix α (Fin m) ℝ := Matrix.of fun a i => x a ^ i.val
  change V.rank = _
  refine le_antisymm (le_min ?_ V.rank_le_card_height) ?_
  · simpa only [Fintype.card_fin] using V.rank_le_card_width
  · let r := min m (Fintype.card α)
    obtain ⟨rows⟩ : Nonempty (Fin r ↪ α) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin]
        exact min_le_right _ _)
    let cols : Fin r → Fin m := Fin.castLE (min_le_left _ _)
    have block : V.submatrix rows cols = Matrix.vandermonde (x ∘ rows) := by
      rfl
    have hdet : (Matrix.vandermonde (x ∘ rows)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp rows.injective)
    have bound := V.rank_submatrix_le rows cols
    rw [block, Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at bound
    exact bound

theorem Conjectures.Goldbach.FerrNextDeficitPowerHankel : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N-x)
    let H := X.filter (fun x => x.Prime ∧ (N-x).Prime)
    let S := fun (u : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, u x * (P x - P (N-x)) * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    let D := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K, S u k * S v k
    ∀ m : ℕ, let u := fun (i : Fin m) (x : ℕ) => (x:ℝ)^i.val
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => D (u i) (u j))
    A.rank = min m H.card) := by
  classical
  intro N hn _ X K P M H S D m u A
  -- Defect.base in FerrNextDeficitPairCount gives the full sine projection.
  have hD (f g : ℕ → ℝ) : D f g = 2 * ∑ x ∈ H, f x * g x :=
    Defect.base N hn f g
  let V : Matrix H (Fin m) ℝ := Matrix.of fun x i => u i x
  have gram : A = (2 : ℝ) • (V.transpose * V) := by
    ext i j
    change D (u i) (u j) = _
    rw [hD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, V, Matrix.of_apply]
    rw [Finset.sum_coe_sort H (fun x => u i x * u j x)]
  have hx : Function.Injective (fun a : H => (a.val : ℝ)) := by
    intro a b hab
    change (a.val : ℝ) = (b.val : ℝ) at hab
    exact Subtype.ext (Nat.cast_injective hab)
  rw [gram, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0)),
    Matrix.rank_transpose_mul_self]
  simpa only [Fintype.card_coe] using
    powerEvaluationRank (fun a : H => (a.val : ℝ)) hx m
