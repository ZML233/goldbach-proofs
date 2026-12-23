import Mathlib
import Conjectures.Goldbach.ZpFactorGap

open Finset Polynomial

theorem Conjectures.Goldbach.ExplorepAAnnihilatorDepth : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let R := ((A.filter (fun m => ¬ m.Prime)).image x).erase (1/2)
    let G := fun (f g : ℝ → ℝ) => ∑ m ∈ A, (1-2*x m)*f (x m)*g (x m)
    ∀ d : ℕ, Iff (∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ P.eval 1 = 1 ∧ G (fun t => P.eval t) (fun t => P.eval t) = -(B.card : ℝ)) (R.card ≤ d)) := by
  classical
  intro N hN _hE A x B R G d
  let T := A.filter (fun m => ¬ m.Prime)
  have htwo (m : ℕ) (hm : m ∈ A) : 2 ≤ m := by
    have h := (mem_filter.mp hm).2.1
    omega
  have hp (m : ℕ) (hm : m ∈ B) : x m = 1 := by
    obtain ⟨hma,hmp⟩ := mem_filter.mp hm
    exact (Conjectures.Goldbach.ZpFactorGap m (htwo m hma)).1 hmp
  have ht (m : ℕ) (hm : m ∈ T) : x m ≤ 1/2 := by
    obtain ⟨hma,hmp⟩ := mem_filter.mp hm
    exact ((Conjectures.Goldbach.ZpFactorGap m (htwo m hma)).2 hmp).2.1
  have hr (r : ℝ) (hr : r ∈ R) : r < 1/2 := by
    obtain ⟨hne,him⟩ := mem_erase.mp hr
    obtain ⟨m,hm,rfl⟩ := mem_image.mp him
    exact lt_of_le_of_ne (ht m hm) hne
  have criterion (P : Polynomial ℝ) (hP : P.eval 1 = 1) :
      G (fun t => P.eval t) (fun t => P.eval t) = -(B.card : ℝ) ↔
      ∀ r ∈ R, P.eval r = 0 := by
    let F := fun m => (1-2*x m) * P.eval (x m) * P.eval (x m)
    have hsum : ∑ m ∈ B, F m = -(B.card : ℝ) := by
      calc
        _ = ∑ _m ∈ B, (-1 : ℝ) := by
          apply sum_congr rfl
          intro m hm
          dsimp [F]
          rw [hp m hm, hP]
          norm_num
        _ = _ := by simp
    have hnon (m : ℕ) (hm : m ∈ T) : 0 ≤ F m := by
      dsimp [F]
      rw [mul_assoc, ← sq]
      exact mul_nonneg (by linarith [ht m hm]) (sq_nonneg _)
    have hsplit : (∑ m ∈ B, F m) + ∑ m ∈ T, F m = ∑ m ∈ A, F m :=
      sum_filter_add_sum_filter_not A Nat.Prime F
    change (∑ m ∈ A, F m) = -(B.card : ℝ) ↔ _
    rw [← hsplit, hsum, add_eq_left, sum_eq_zero_iff_of_nonneg hnon]
    constructor
    · intro h r hr'
      obtain ⟨m,hm,rfl⟩ := mem_image.mp (mem_erase.mp hr').2
      have hpos : 0 < 1 - 2*x m := by linarith [hr _ hr']
      have he := h m hm
      simpa only [F, mul_eq_zero, hpos.ne', false_or, or_self] using he
    · intro h m hm
      by_cases he : x m = 1/2
      · norm_num [F, he]
      · have hroot := h (x m) (mem_erase.mpr ⟨he, mem_image_of_mem x hm⟩)
        simp [F, hroot]
  constructor
  · rintro ⟨P,hd,hP,hG⟩
    have hne : P ≠ 0 := by
      rintro rfl
      simp at hP
    refine le_trans (card_le_degree_of_subset_roots (p := P) ?_) hd
    intro r hr'
    exact (mem_roots hne).mpr ((criterion P hP).mp hG r hr')
  · intro hcard
    let Q : Polynomial ℝ := ∏ r ∈ R, (X - C r)
    have hQ : Q.eval 1 ≠ 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      apply prod_ne_zero_iff.mpr
      intro r hr'
      linarith [hr r hr']
    let P := C (Q.eval 1)⁻¹ * Q
    have hP : P.eval 1 = 1 := by
      simp only [P, eval_mul, eval_C, inv_mul_cancel₀ hQ]
    refine ⟨P, ?_, hP, (criterion P hP).mpr ?_⟩
    · exact (natDegree_C_mul_le _ Q).trans
        ((natDegree_finsetProd_X_sub_C_eq_card R id).le.trans hcard)
    · intro r hr'
      have hroot : Q.eval r = 0 := by
        simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero hr' (sub_self r)
      simp [P, hroot]
