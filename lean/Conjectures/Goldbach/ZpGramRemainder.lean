import Mathlib

theorem Conjectures.Goldbach.ZpGramRemainder : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
    let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
    let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
    let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
    let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
    let A := I.filter (fun m => ok m ∧ (N-m).Prime)
    let B := A.filter (fun m => m.Prime)
    let Q := A.filter (fun m => ¬ m.Prime)
    let V := fun χ => 2 * W (J 5) χ - W (J 4) χ
    ∀ U : Finset (DirichletCharacter ℂ N),
    let R := Finset.univ \ U
    let H := ∑ χ ∈ U, (χ (-1) * V χ * star (W D χ)).re
    0 < H → (∑ χ ∈ R, ‖V χ‖^2) * (∑ χ ∈ R, ‖W D χ‖^2) < H^2 → 0 < 2*C 5 - C 4) := by
  intro N hN hN8 hEven I ok x D J W C A B Q V U R H hH hCS
  have htot : (0 : ℝ) < (N.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hdiff :
      2 * C 5 - C 4 =
        (∑ χ : DirichletCharacter ℂ N, (χ (-1) * V χ * star (W D χ)).re) / (N.totient : ℝ) := by
    simp only [C, V]
    rw [mul_div_assoc', ← sub_div]
    congr 1
    have h2 :
        (2 : ℝ) * (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J 5) χ * star (W D χ)).re =
          ((2 : ℂ) * ∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J 5) χ * star (W D χ)).re := by
      simp [Complex.mul_re]
    rw [h2, ← Complex.sub_re, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    congr 1
    ring
  rw [hdiff]
  refine div_pos ?_ htot
  have hsplit :
      ∑ χ : DirichletCharacter ℂ N, (χ (-1) * V χ * star (W D χ)).re =
        H + ∑ χ ∈ R, (χ (-1) * V χ * star (W D χ)).re := by
    have hdisj : Disjoint U R := disjoint_sdiff_self_right
    have hunion : U ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    rw [← hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hnorm_neg_one : ∀ χ : DirichletCharacter ℂ N, ‖χ (-1)‖ = 1 := by
    intro χ
    have hsq : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul, neg_one_mul, neg_neg, map_one]
    have hnsq : ‖χ (-1)‖ * ‖χ (-1)‖ = 1 := by
      rw [← norm_mul, hsq, norm_one]
    nlinarith only [hnsq, norm_nonneg (χ (-1))]
  have hbound :
      -∑ χ ∈ R, (χ (-1) * V χ * star (W D χ)).re ≤ ∑ χ ∈ R, ‖V χ‖ * ‖W D χ‖ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun χ _ => ?_
    calc -(χ (-1) * V χ * star (W D χ)).re
        ≤ |(χ (-1) * V χ * star (W D χ)).re| := neg_le_abs _
      _ ≤ ‖χ (-1) * V χ * star (W D χ)‖ := Complex.abs_re_le_norm _
      _ = ‖χ (-1)‖ * ‖V χ‖ * ‖star (W D χ)‖ := by rw [norm_mul, norm_mul]
      _ = 1 * ‖V χ‖ * ‖W D χ‖ := by rw [hnorm_neg_one, norm_star]
      _ = ‖V χ‖ * ‖W D χ‖ := by ring
  have hcs_sum :
      (∑ χ ∈ R, ‖V χ‖ * ‖W D χ‖) ^ 2 ≤
        (∑ χ ∈ R, ‖V χ‖ ^ 2) * (∑ χ ∈ R, ‖W D χ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq R (fun χ => ‖V χ‖) (fun χ => ‖W D χ‖)
  have hsq_lt : (∑ χ ∈ R, ‖V χ‖ * ‖W D χ‖) ^ 2 < H ^ 2 := lt_of_le_of_lt hcs_sum hCS
  have hsum_nonneg : 0 ≤ ∑ χ ∈ R, ‖V χ‖ * ‖W D χ‖ :=
    Finset.sum_nonneg fun χ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hlt : ∑ χ ∈ R, ‖V χ‖ * ‖W D χ‖ < H := by
    nlinarith only [hsq_lt, hsum_nonneg, hH]
  linarith only [hbound, hlt]
