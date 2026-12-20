import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpl18mIntegerShiftAux

private def leadSub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => A (Fin.castLE hk i) (Fin.castLE hk j)

private lemma leadSub_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.transpose = A)
    (k : ℕ) (hk : k ≤ d) : (leadSub A k hk).transpose = leadSub A k hk := by
  ext i j
  have hij := congrFun (congrFun hA (Fin.castLE hk i)) (Fin.castLE hk j)
  simpa [leadSub, Matrix.transpose_apply] using hij

private lemma leadSub_leadSub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (m k : ℕ) (hm : m ≤ d) (hk : k ≤ m) :
    leadSub (leadSub A m hm) k hk = leadSub A k (le_trans hk hm) := by
  ext i j
  simp [leadSub]

private lemma castLE_succ_eq {d : ℕ} (i : Fin d) :
    Fin.castLE (Nat.le_succ d) i = Fin.castSucc i :=
  Fin.ext rfl

private lemma det_last_col_zero {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hcol : ∀ i : Fin d, M (Fin.castSucc i) (Fin.last d) = 0) :
    M.det = M (Fin.last d) (Fin.last d) * (leadSub M d (Nat.le_succ d)).det := by
  rw [Matrix.det_succ_column M (Fin.last d)]
  have hsingle : ∀ i : Fin (d + 1),
      (-1 : ℝ) ^ ((i : ℕ) + (Fin.last d : ℕ)) * M i (Fin.last d) *
        (M.submatrix i.succAbove (Fin.last d).succAbove).det =
      if i = Fin.last d then
        M (Fin.last d) (Fin.last d) * (leadSub M d (Nat.le_succ d)).det
      else 0 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [↓reduceIte, Fin.val_last]
      have hpow : (-1 : ℝ) ^ (d + d) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hsub : M.submatrix (Fin.last d).succAbove (Fin.last d).succAbove =
          leadSub M d (Nat.le_succ d) := by
        ext a b
        simp [leadSub, Fin.succAbove_last, castLE_succ_eq]
      rw [hpow, one_mul, hsub]
    · intro j
      have hne : Fin.castSucc j ≠ Fin.last d := Fin.castSucc_ne_last j
      simp [hne, hcol j]
  rw [Finset.sum_congr rfl fun i _ => hsingle i, Finset.sum_ite_eq']
  simp

private lemma jacobi_congruence :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
      A.transpose = A →
      (∀ k (hk : k ≤ d), (leadSub A k hk).det ≠ 0) →
      ∃ P : Matrix (Fin d) (Fin d) ℝ,
        P.det = 1 ∧
        P * A * P.transpose =
          Matrix.diagonal (fun i : Fin d =>
            (leadSub A (i.val + 1) (Nat.succ_le_of_lt i.isLt)).det /
              (leadSub A i.val (Nat.le_of_lt i.isLt)).det) := by
  intro d
  induction d with
  | zero =>
    intro A _ _
    refine ⟨1, by simp, ?_⟩
    ext i j
    exact Fin.elim0 i
  | succ d ih =>
    intro A hAsymm hdet
    set A' : Matrix (Fin d) (Fin d) ℝ := leadSub A d (Nat.le_succ d)
    have hA'symm : A'.transpose = A' := leadSub_symm hAsymm d (Nat.le_succ d)
    have hA'det : ∀ k (hk : k ≤ d), (leadSub A' k hk).det ≠ 0 := by
      intro k hk
      rw [leadSub_leadSub]
      exact hdet k (le_trans hk (Nat.le_succ d))
    have hA'det_ne : A'.det ≠ 0 := hdet d (Nat.le_succ d)
    have hA'unit : IsUnit A'.det := isUnit_iff_ne_zero.mpr hA'det_ne
    let b : Fin d → ℝ := fun i => A (Fin.castSucc i) (Fin.last d)
    let c : ℝ := A (Fin.last d) (Fin.last d)
    let u : Fin d → ℝ := A'⁻¹.mulVec b
    have hAu : A'.mulVec u = b := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A' hA'unit, Matrix.one_mulVec]
    let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.lastCases
          (Fin.lastCases 1 (fun j' => -u j') j)
          (fun i' => Fin.lastCases 0 (fun j' => if i' = j' then 1 else 0) j)
          i
    have hL_cast_cast : ∀ i j : Fin d,
        L (Fin.castSucc i) (Fin.castSucc j) = if i = j then 1 else 0 := by
      intro i j; simp [L]
    have hL_cast_last : ∀ i : Fin d, L (Fin.castSucc i) (Fin.last d) = 0 := by
      intro i; simp [L]
    have hL_last_cast : ∀ j : Fin d, L (Fin.last d) (Fin.castSucc j) = -u j := by
      intro j; simp [L]
    have hL_last_last : L (Fin.last d) (Fin.last d) = 1 := by
      simp [L]
    have hLdet : L.det = 1 := by
      rw [det_last_col_zero L hL_cast_last, hL_last_last, one_mul]
      have hlead : leadSub L d (Nat.le_succ d) = 1 := by
        ext i j
        simp [leadSub, Matrix.one_apply, castLE_succ_eq, hL_cast_cast]
      rw [hlead, Matrix.det_one]
    set B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := L * A * L.transpose
    have hA_symm_entry : ∀ i j : Fin (d + 1), A j i = A i j := by
      intro i j
      exact congrFun (congrFun hAsymm i) j
    have hLA_cast : ∀ (i : Fin d) (j : Fin (d + 1)),
        (L * A) (Fin.castSucc i) j = A (Fin.castSucc i) j := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [hL_cast_last, hL_cast_cast]
    have hLA_last_cast : ∀ j : Fin d, (L * A) (Fin.last d) (Fin.castSucc j) = 0 := by
      intro j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [hL_last_cast, hL_last_last, one_mul]
      have hbj : A (Fin.last d) (Fin.castSucc j) = b j := by
        dsimp only [b]
        exact hA_symm_entry (Fin.castSucc j) (Fin.last d)
      have hdot : ∑ x : Fin d, (-u x) * A (Fin.castSucc x) (Fin.castSucc j) = -(A'.mulVec u j) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsym : A' j x = A (Fin.castSucc x) (Fin.castSucc j) := by
          dsimp only [A', leadSub]
          exact hA_symm_entry (Fin.castSucc x) (Fin.castSucc j)
        rw [hsym]
        ring
      rw [hdot, hAu, hbj]
      ring
    have hLA_last_last : (L * A) (Fin.last d) (Fin.last d) = c - dotProduct u b := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [hL_last_cast, hL_last_last, one_mul, dotProduct]
      have hsum : ∑ x : Fin d, (-u x) * A (Fin.castSucc x) (Fin.last d) =
          -(∑ x : Fin d, u x * b x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by dsimp only [b]; ring
      rw [hsum]
      dsimp only [c]
      ring
    have hB_cast_cast : ∀ i j : Fin d, B (Fin.castSucc i) (Fin.castSucc j) = A' i j := by
      intro i j
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [Matrix.transpose_apply, hLA_cast, hL_cast_cast, hL_cast_last, A', leadSub, castLE_succ_eq]
    have hB_cast_last : ∀ i : Fin d, B (Fin.castSucc i) (Fin.last d) = 0 := by
      intro i
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Matrix.transpose_apply, hLA_cast, hL_last_cast, hL_last_last, mul_one]
      have hdot : ∑ x : Fin d, A (Fin.castSucc i) (Fin.castSucc x) * (-u x) = -(A'.mulVec u i) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          dsimp only [A', leadSub, Matrix.of_apply]
          rw [castLE_succ_eq, castLE_succ_eq]
          ring
      rw [hdot, hAu]
      dsimp only [b]
      ring
    have hB_last_cast : ∀ j : Fin d, B (Fin.last d) (Fin.castSucc j) = 0 := by
      intro j
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [Matrix.transpose_apply, hLA_last_cast, hL_cast_last]
    have hB_last_last : B (Fin.last d) (Fin.last d) = c - dotProduct u b := by
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [Matrix.transpose_apply, hLA_last_cast, hLA_last_last, hL_last_last]
    set s : ℝ := c - dotProduct u b
    have hs_eq : s = A.det / A'.det := by
      have hBdet1 : B.det = A.det := by
        dsimp only [B]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet]
        ring
      have hBdet2 : B.det = s * A'.det := by
        rw [det_last_col_zero B hB_cast_last, hB_last_last]
        have hlead : leadSub B d (Nat.le_succ d) = A' := by
          ext i j
          simpa [leadSub, castLE_succ_eq] using hB_cast_cast i j
        rw [hlead]
      rw [← hBdet1, hBdet2, mul_div_cancel_right₀ s hA'det_ne]
    rcases ih A' hA'symm hA'det with ⟨P', hP'det, hP'diag⟩
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.lastCases
          (Fin.lastCases 1 (fun _ => 0) j)
          (fun i' => Fin.lastCases 0 (fun j' => P' i' j') j)
          i
    have hQ_cast_cast : ∀ i j : Fin d, Q (Fin.castSucc i) (Fin.castSucc j) = P' i j := by
      intro i j; simp [Q]
    have hQ_cast_last : ∀ i : Fin d, Q (Fin.castSucc i) (Fin.last d) = 0 := by
      intro i; simp [Q]
    have hQ_last_cast : ∀ j : Fin d, Q (Fin.last d) (Fin.castSucc j) = 0 := by
      intro j; simp [Q]
    have hQ_last_last : Q (Fin.last d) (Fin.last d) = 1 := by
      simp [Q]
    have hQdet : Q.det = 1 := by
      rw [det_last_col_zero Q hQ_cast_last, hQ_last_last, one_mul]
      have hlead : leadSub Q d (Nat.le_succ d) = P' := by
        ext i j
        simp [leadSub, castLE_succ_eq, hQ_cast_cast]
      rw [hlead, hP'det]
    refine ⟨Q * L, ?_, ?_⟩
    · rw [Matrix.det_mul, hQdet, hLdet, mul_one]
    · have hassoc : (Q * L) * A * (Q * L).transpose = Q * B * Q.transpose := by
        rw [Matrix.transpose_mul]
        dsimp only [B]
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      have hQB_cast_cast : ∀ i j : Fin d,
          (Q * B) (Fin.castSucc i) (Fin.castSucc j) = (P' * A') i j := by
        intro i j
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [hQ_cast_cast, hQ_cast_last, hB_cast_cast]
      have hQB_cast_last : ∀ i : Fin d, (Q * B) (Fin.castSucc i) (Fin.last d) = 0 := by
        intro i
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [hQ_cast_last, hB_cast_last]
      have hQB_last_cast : ∀ j : Fin d, (Q * B) (Fin.last d) (Fin.castSucc j) = 0 := by
        intro j
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [hQ_last_cast, hB_last_cast]
      have hQB_last_last : (Q * B) (Fin.last d) (Fin.last d) = s := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [hQ_last_cast, hQ_last_last, hB_last_last]
      ext i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          simp only [Matrix.transpose_apply, hQB_last_cast, hQB_last_last, hQ_last_last,
            zero_mul, Finset.sum_const_zero, zero_add, mul_one, Matrix.diagonal_apply_eq, Fin.val_last]
          have hlead_full : leadSub A (d + 1) (le_refl (d + 1)) = A := by
            ext a b; simp [leadSub]
          rw [hlead_full, hs_eq]
        · intro j'
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          simp [Matrix.transpose_apply, hQB_last_cast, hQ_cast_last,
            Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j').symm]
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          simp [Matrix.transpose_apply, hQB_cast_last, hQ_last_cast]
        · intro j'
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          simp only [Matrix.transpose_apply, hQB_cast_cast, hQB_cast_last, hQ_cast_cast,
            hQ_cast_last, mul_zero, add_zero]
          have hprod : ∑ x : Fin d, (P' * A') i' x * P' j' x = (P' * A' * P'.transpose) i' j' := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun x _ => by simp [Matrix.transpose_apply]
          rw [hprod, hP'diag]
          by_cases hij : i' = j'
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Fin.val_castSucc]
            rw [leadSub_leadSub, leadSub_leadSub]
          · have hne : Fin.castSucc i' ≠ Fin.castSucc j' := fun h => hij (Fin.castSucc_inj.mp h)
            rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hne]

private lemma quad_form_H (S : Finset ℤ) (w : ℤ → ℤ) (d : ℕ) (t : ℝ) (v : Fin d → ℝ) :
    let H := Matrix.of (fun i j : Fin d =>
      (∑ x ∈ S, (w x : ℝ) * (x : ℝ) ^ (i.val + j.val)) - (if i = j then t else 0))
    dotProduct v (H.mulVec v) =
      (∑ x ∈ S, (w x : ℝ) * (∑ i : Fin d, v i * (x : ℝ) ^ i.val) ^ 2) -
        t * ∑ i : Fin d, (v i) ^ 2 := by
  intro H
  have h1 : dotProduct v (H.mulVec v) =
      ∑ i : Fin d, ∑ j : Fin d, v i * H i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hsplit : ∑ i : Fin d, ∑ j : Fin d, v i * H i j * v j =
      (∑ i : Fin d, ∑ j : Fin d, ∑ x ∈ S,
        (w x : ℝ) * (v i * (x : ℝ) ^ i.val) * (v j * (x : ℝ) ^ j.val)) -
      (∑ i : Fin d, ∑ j : Fin d, if i = j then t * (v i) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [H, Matrix.of_apply]
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_add]
      ring
    · split_ifs with hij
      · subst hij; ring
      · ring
  rw [hsplit]
  congr 1
  · have hswap :
        ∑ i : Fin d, ∑ j : Fin d, ∑ x ∈ S,
          (w x : ℝ) * (v i * (x : ℝ) ^ i.val) * (v j * (x : ℝ) ^ j.val) =
        ∑ x ∈ S, ∑ i : Fin d, ∑ j : Fin d,
          (w x : ℝ) * (v i * (x : ℝ) ^ i.val) * (v j * (x : ℝ) ^ j.val) := by
      have hinner :
          ∑ i : Fin d, ∑ j : Fin d, ∑ x ∈ S,
            (w x : ℝ) * (v i * (x : ℝ) ^ i.val) * (v j * (x : ℝ) ^ j.val) =
          ∑ i : Fin d, ∑ x ∈ S, ∑ j : Fin d,
            (w x : ℝ) * (v i * (x : ℝ) ^ i.val) * (v j * (x : ℝ) ^ j.val) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hinner, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp

private lemma quad_form_congruence {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ)
    (hdiag : P * A * P.transpose = Matrix.diagonal p) (y : Fin d → ℝ) :
    dotProduct (P.transpose.mulVec y) (A.mulVec (P.transpose.mulVec y)) =
      ∑ i : Fin d, p i * (y i) ^ 2 := by
  have h1 : dotProduct (P.transpose.mulVec y) (A.mulVec (P.transpose.mulVec y)) =
      dotProduct y ((P * A * P.transpose).mulVec y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma card_le_of_inj_linear {α β : Type*} [Fintype α] [Fintype β]
    (φ : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (hinj : Function.Injective φ) :
    Fintype.card α ≤ Fintype.card β := by
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using h

private lemma det_shift_poly_coeff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    ∃ c : ℕ → ℤ,
      c k = (-1 : ℤ) ^ k ∧
      (∀ t : ℝ,
        (Matrix.of (fun i j : Fin k => (M i j : ℝ) - (if i = j then t else 0))).det =
          ∑ r ∈ Finset.range (k + 1), (c r : ℝ) * t ^ r) ∧
      (∑ r ∈ Finset.range (k + 1), |(c r : ℝ)|) ≤
        ∏ i : Fin k, (1 + ∑ j : Fin k, |(M i j : ℝ)|) := by
  classical
  let c : ℕ → ℤ := fun r =>
    ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      ∑ σ : Equiv.Perm (Fin k),
        if ∀ i ∈ T, σ i = i then
          (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ r * ∏ i ∈ Finset.univ \ T, M i (σ i)
        else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · have hpc : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hcard
        exact Finset.eq_univ_of_card T (by simpa using hcard)
      · rintro rfl
        simp
    dsimp only [c]
    rw [hpc, Finset.sum_singleton]
    have hsingle : ∀ σ : Equiv.Perm (Fin k),
        (if ∀ i ∈ (Finset.univ : Finset (Fin k)), σ i = i then
          (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ k * ∏ i ∈ Finset.univ \ Finset.univ, M i (σ i)
        else 0) =
        if σ = 1 then (-1 : ℤ) ^ k else 0 := by
      intro σ
      by_cases h1 : σ = 1
      · subst h1; simp
      · have hnot : ¬ ∀ i ∈ (Finset.univ : Finset (Fin k)), σ i = i := by
          intro hall
          apply h1
          exact Equiv.ext fun i => hall i (Finset.mem_univ i)
        simp only [hnot, h1, ↓reduceIte]
    rw [Finset.sum_congr rfl fun σ _ => hsingle σ, Finset.sum_ite_eq']
    simp
  · intro t
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin k, ((M i (σ i) : ℝ) - (if i = σ i then t else 0)) =
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if ∀ i ∈ T, σ i = i then
            (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ T.card *
              (∏ i ∈ Finset.univ \ T, (M i (σ i) : ℝ)) * t ^ T.card
          else 0) := by
      intro σ
      have hprod : ∏ i : Fin k, ((M i (σ i) : ℝ) - (if i = σ i then t else 0)) =
          ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
            (∏ i ∈ T, (if i = σ i then -t else 0)) * (∏ i ∈ Finset.univ \ T, (M i (σ i) : ℝ)) := by
        have hrew : ∏ i : Fin k, ((M i (σ i) : ℝ) - (if i = σ i then t else 0)) =
            ∏ i : Fin k, ((if i = σ i then -t else 0) + (M i (σ i) : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [hrew, Finset.prod_add]
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with hfix
      · have hTprod : ∏ i ∈ T, (if i = σ i then -t else 0) = (-1 : ℝ) ^ T.card * t ^ T.card := by
          have hcongr : ∏ i ∈ T, (if i = σ i then -t else 0) = ∏ _i ∈ T, (-t) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hsym : i = σ i := (hfix i hi).symm
            split_ifs
            rfl
          rw [hcongr, Finset.prod_const, show -t = (-1 : ℝ) * t by ring, mul_pow]
        rw [hTprod]
        ring
      · have hex : ∃ i ∈ T, i ≠ σ i := by
          by_contra hall
          apply hfix
          intro i hi
          by_contra hne
          exact hall ⟨i, hi, fun h => hne h.symm⟩
        rcases hex with ⟨i0, hi0T, hi0ne⟩
        have hT0 : ∏ i ∈ T, (if i = σ i then -t else 0) = 0 :=
          Finset.prod_eq_zero hi0T (by simp [hi0ne])
        rw [hT0, zero_mul, mul_zero]
    have hstep1 :
        ∑ σ : Equiv.Perm (Fin k),
          Equiv.Perm.sign σ •
            ∏ i : Fin k, (Matrix.of (fun i j : Fin k => (M i j : ℝ) - (if i = j then t else 0))).transpose (σ i) i =
        ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ i : Fin k, ((M i (σ i) : ℝ) - (if i = σ i then t else 0)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      rfl
    rw [hstep1]
    rw [Finset.sum_congr rfl fun σ _ => hperm σ, Finset.sum_comm]
    have hpart :
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          ∑ σ : Equiv.Perm (Fin k),
            (if ∀ i ∈ T, σ i = i then
              (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ T.card *
                (∏ i ∈ Finset.univ \ T, (M i (σ i) : ℝ)) * t ^ T.card
            else 0) =
        ∑ r ∈ Finset.range (k + 1),
          ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
            ∑ σ : Equiv.Perm (Fin k),
              (if ∀ i ∈ T, σ i = i then
                (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ r *
                  (∏ i ∈ Finset.univ \ T, (M i (σ i) : ℝ)) * t ^ r
              else 0) := by
      have hbi : (Finset.univ : Finset (Fin k)).powerset =
          (Finset.range (k + 1)).biUnion (fun r => (Finset.univ : Finset (Fin k)).powersetCard r) := by
        ext T
        simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, true_and]
        refine ⟨T.card, ?_, rfl⟩
        have hle : T.card ≤ k := by simpa using Finset.card_le_univ T
        omega
      have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
          (fun r => (Finset.univ : Finset (Fin k)).powersetCard r) := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T h1 h2
        have c1 := (Finset.mem_powersetCard.mp h1).2
        have c2 := (Finset.mem_powersetCard.mp h2).2
        exact hne (c1.symm.trans c2)
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun T hT => ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [c]
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · push_cast; rfl
    · simp
  · have hbound1 :
        ∑ r ∈ Finset.range (k + 1), |(c r : ℝ)| ≤
          ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
            ∑ σ : Equiv.Perm (Fin k),
              if ∀ i ∈ T, σ i = i then ∏ i ∈ Finset.univ \ T, |(M i (σ i) : ℝ)| else 0 := by
      have hbi : (Finset.univ : Finset (Fin k)).powerset =
          (Finset.range (k + 1)).biUnion (fun r => (Finset.univ : Finset (Fin k)).powersetCard r) := by
        ext T
        simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, true_and]
        refine ⟨T.card, ?_, rfl⟩
        have hle : T.card ≤ k := by simpa using Finset.card_le_univ T
        omega
      have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
          (fun r => (Finset.univ : Finset (Fin k)).powersetCard r) := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun r _ => ?_
      dsimp only [c]
      rw [Int.cast_sum]
      calc |∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
              ((∑ σ : Equiv.Perm (Fin k),
                if ∀ i ∈ T, σ i = i then
                  (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ r * ∏ i ∈ Finset.univ \ T, M i (σ i)
                else 0 : ℤ) : ℝ)|
          ≤ ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
              |((∑ σ : Equiv.Perm (Fin k),
                if ∀ i ∈ T, σ i = i then
                  (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ r * ∏ i ∈ Finset.univ \ T, M i (σ i)
                else 0 : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
              ∑ σ : Equiv.Perm (Fin k),
                if ∀ i ∈ T, σ i = i then ∏ i ∈ Finset.univ \ T, |(M i (σ i) : ℝ)| else 0 := by
          refine Finset.sum_le_sum fun T _ => ?_
          rw [Int.cast_sum]
          calc |∑ σ : Equiv.Perm (Fin k),
                  ((if ∀ i ∈ T, σ i = i then
                    (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ r * ∏ i ∈ Finset.univ \ T, M i (σ i)
                  else 0 : ℤ) : ℝ)|
              ≤ ∑ σ : Equiv.Perm (Fin k),
                  |((if ∀ i ∈ T, σ i = i then
                    (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ r * ∏ i ∈ Finset.univ \ T, M i (σ i)
                  else 0 : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ σ : Equiv.Perm (Fin k),
                  if ∀ i ∈ T, σ i = i then ∏ i ∈ Finset.univ \ T, |(M i (σ i) : ℝ)| else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              split_ifs
              · push_cast
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
                have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                rw [hsign, one_mul, Finset.abs_prod]
              · simp
    have hbound2 : ∀ T ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∑ σ : Equiv.Perm (Fin k),
          if ∀ i ∈ T, σ i = i then ∏ i ∈ Finset.univ \ T, |(M i (σ i) : ℝ)| else 0) ≤
        ∏ i ∈ Finset.univ \ T, ∑ j : Fin k, |(M i j : ℝ)| := by
      intro T _
      set U := (Finset.univ : Finset (Fin k)) \ T
      let Sfix := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => ∀ i ∈ T, σ i = i)
      have hfilt :
          (∑ σ : Equiv.Perm (Fin k),
            if ∀ i ∈ T, σ i = i then ∏ i ∈ U, |(M i (σ i) : ℝ)| else 0) =
          ∑ σ ∈ Sfix, ∏ i ∈ U, |(M i (σ i) : ℝ)| := by
        rw [Finset.sum_filter]
      rw [hfilt]
      let emb : Equiv.Perm (Fin k) → (U → Fin k) := fun σ i => σ i.1
      have hinj : Set.InjOn emb Sfix := by
        intro σ₁ h1 σ₂ h2 heq
        refine Equiv.ext fun i => ?_
        by_cases hiT : i ∈ T
        · have h1i := (Finset.mem_filter.mp h1).2 i hiT
          have h2i := (Finset.mem_filter.mp h2).2 i hiT
          exact h1i.trans h2i.symm
        · have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩
          exact congrFun heq ⟨i, hiU⟩
      have hprod_eq : ∀ σ ∈ Sfix,
          ∏ i ∈ U, |(M i (σ i) : ℝ)| = ∏ i : U, |(M i.1 (emb σ i) : ℝ)| := by
        intro σ _
        rw [← Finset.prod_attach U (fun i => |(M i (σ i) : ℝ)|)]
        rfl
      rw [Finset.sum_congr rfl hprod_eq, ← Finset.sum_image (f := fun f : U → Fin k => ∏ i : U, |(M i.1 (f i) : ℝ)|) hinj]
      have hle_univ :
          ∑ f ∈ Sfix.image emb, ∏ i : U, |(M i.1 (f i) : ℝ)| ≤
            ∑ f : U → Fin k, ∏ i : U, |(M i.1 (f i) : ℝ)| := by
        refine Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun i _ => abs_nonneg _
      have hfintype :
          ∑ f : U → Fin k, ∏ i : U, |(M i.1 (f i) : ℝ)| =
            ∏ i ∈ U, ∑ j : Fin k, |(M i j : ℝ)| := by
        rw [(Fintype.prod_sum (fun (i : U) (j : Fin k) => |(M i.1 j : ℝ)|)).symm]
        rw [← Finset.prod_attach U (fun i => ∑ j : Fin k, |(M i j : ℝ)|)]
        rfl
      exact le_trans hle_univ (le_of_eq hfintype)
    have hbound3 :
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          ∏ i ∈ Finset.univ \ T, (∑ j : Fin k, |(M i j : ℝ)|) =
        ∏ i : Fin k, (1 + ∑ j : Fin k, |(M i j : ℝ)|) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => by simp
    exact le_trans hbound1 (le_trans (Finset.sum_le_sum hbound2) (le_of_eq hbound3))

private lemma exists_lagrange_vec (d : ℕ) (T : Finset ℤ) (hcard : T.card < d) :
    ∃ v : Fin d → ℝ,
      (∀ j : Fin d, T.card < j.val → v j = 0) ∧
      ∀ z : ℤ, ∑ j : Fin d, v j * (z : ℝ) ^ j.val = ∏ y ∈ T, ((z : ℝ) - (y : ℝ)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun j => if j.val = 0 then 1 else 0, fun j hj => by simp at hj; simp [Nat.ne_of_gt hj], fun z => ?_⟩
    have hd : 0 < d := by simpa using hcard
    have hsingle : ∀ j : Fin d,
        (if j.val = 0 then (1 : ℝ) else 0) * (z : ℝ) ^ j.val =
          if j = ⟨0, hd⟩ then 1 else 0 := by
      intro j
      by_cases h0 : j = ⟨0, hd⟩
      · subst h0; simp
      · have hne : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        simp [h0, hne]
    rw [Finset.sum_congr rfl fun j _ => hsingle j, Finset.sum_ite_eq']
    simp
  | insert y T hyT ih =>
    have hcard_ins : (insert y T).card = T.card + 1 := Finset.card_insert_of_notMem hyT
    have hTlt : T.card < d := by omega
    rcases ih hTlt with ⟨v, hv_deg, hv_eval⟩
    let v' : Fin d → ℝ := fun j =>
      (if h0 : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩) - (y : ℝ) * v j
    refine ⟨v', ?_, ?_⟩
    · intro j hj
      have hj1 : T.card + 1 < j.val := by omega
      have hne0 : j.val ≠ 0 := by omega
      have hv1 : v ⟨j.val - 1, by omega⟩ = 0 := hv_deg ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
      have hv2 : v j = 0 := hv_deg j (by omega)
      simp [v', hne0, hv1, hv2]
    · intro z
      rw [Finset.prod_insert hyT, ← hv_eval z]
      have hsplit : ∑ j : Fin d, v' j * (z : ℝ) ^ j.val =
          (∑ j : Fin d, (if h0 : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩) * (z : ℝ) ^ j.val) -
          (y : ℝ) * ∑ j : Fin d, v j * (z : ℝ) ^ j.val := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [v']; ring
      have hshift :
          (∑ j : Fin d, (if h0 : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩) * (z : ℝ) ^ j.val) =
            (z : ℝ) * ∑ j : Fin d, v j * (z : ℝ) ^ j.val := by
        cases d with
        | zero => omega
        | succ d' =>
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
            Nat.succ_ne_zero, Nat.add_sub_cancel]
          have hlast0 : v (Fin.last d') = 0 := hv_deg (Fin.last d') (by simp; omega)
          rw [hlast0, zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcast : (⟨j.val, by omega⟩ : Fin (d' + 1)) = j.castSucc := Fin.ext rfl
          simp only [hcast, Fin.val_castSucc, pow_succ]
          ring
      rw [hsplit, hshift]
      ring

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ x ∈ s, a x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (a x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (a x) ^ 2 - (∑ x ∈ s, a x) ^ 2) := by
    have h1 : ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 =
        (∑ x ∈ s, ∑ _y ∈ s, (a x) ^ 2) - 2 * (∑ x ∈ s, ∑ y ∈ s, a x * a y) +
          (∑ _x ∈ s, ∑ y ∈ s, (a y) ^ 2) := by
      have hinner : ∀ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 =
          (∑ _y ∈ s, (a x) ^ 2) - 2 * (∑ y ∈ s, a x * a y) + ∑ y ∈ s, (a y) ^ 2 := by
        intro x _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [h1, ← Finset.sum_mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

end Hpl18mIntegerShiftAux

theorem Conjectures.Goldbach.Hpl18mIntegerShift : (by
  classical
  exact
    ∀ (S : Finset ℤ) (w : ℤ → ℤ) (d : ℕ),
    let H := fun (k : ℕ) (t : ℝ) => Matrix.of (fun i j : Fin k =>
      (∑ x ∈ S, (w x : ℝ) * (x : ℝ)^(i.val+j.val)) - (if i = j then t else 0))
    let N := fun t : ℝ => ((Finset.range d).filter (fun i =>
      0 < (H i t).det * (H (i+1) t).det)).card

    let B : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |H d 0 i j|
    ∀ t : ℝ, 0 < t → t * B^d < 1 →
      (∀ k : ℕ, k ≤ d → (H k t).det ≠ 0) ∧
      (∀ u : ℝ, 0 < u → u * B^d < 1 → N t = N u) ∧
      ((S.filter (fun x => w x ≠ 0)).card ≤ d →
        N t = (S.filter (fun x => 0 < w x)).card)) := by
  classical
  intro S w d H N B t ht htB
  have hB_ge1 : 1 ≤ B := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |H d 0 i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp only [B]
    linarith
  have hBd_ge1 : 1 ≤ B ^ d := one_le_pow₀ hB_ge1
  have hsign_const : ∀ k : ℕ, k ≤ d →
      ∃ s : ℤ, s ≠ 0 ∧ ∀ u : ℝ, 0 < u → u * B ^ d < 1 → 0 < (s : ℝ) * (H k u).det := by
    intro k hk
    let M : Matrix (Fin k) (Fin k) ℤ :=
      Matrix.of fun i j => ∑ x ∈ S, w x * x ^ (i.val + j.val)
    have hHM : ∀ u : ℝ,
        H k u = Matrix.of (fun i j : Fin k => (M i j : ℝ) - (if i = j then u else 0)) := by
      intro u
      ext i j
      simp [H, M]
    rcases Hpl18mIntegerShiftAux.det_shift_poly_coeff M with ⟨c, hck, hceval, hcbound⟩
    have hsum_le_Bd : ∑ r ∈ Finset.range (k + 1), |(c r : ℝ)| ≤ B ^ d := by
      have hrow : ∀ i : Fin k, 1 + ∑ j : Fin k, |(M i j : ℝ)| ≤ B := by
        intro i
        dsimp only [B]
        have h1 : ∑ j : Fin k, |(M i j : ℝ)| ≤ ∑ j : Fin d, |H d 0 (Fin.castLE hk i) j| := by
          let emb : Fin k → Fin d := Fin.castLE hk
          have hinj : Function.Injective emb := fun a b h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
          have hcongr : ∑ j : Fin k, |(M i j : ℝ)| =
              ∑ j ∈ Finset.univ.image emb, |H d 0 (Fin.castLE hk i) j| := by
            rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [H, M, emb]
          rw [hcongr]
          exact Finset.sum_le_univ_sum_of_nonneg fun j => abs_nonneg _
        have h2 : ∑ j : Fin d, |H d 0 (Fin.castLE hk i) j| ≤
            ∑ i' : Fin d, ∑ j : Fin d, |H d 0 i' j| :=
          Finset.single_le_sum (f := fun i' => ∑ j : Fin d, |H d 0 i' j|)
            (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
            (Finset.mem_univ (Fin.castLE hk i))
        linarith
      have hprod_le : ∏ i : Fin k, (1 + ∑ j : Fin k, |(M i j : ℝ)|) ≤ B ^ k := by
        have hle_gen : ∀ (s : Finset (Fin k)),
            ∏ i ∈ s, (1 + ∑ j : Fin k, |(M i j : ℝ)|) ≤ B ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s has ih =>
            rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
            have ha_nn : 0 ≤ 1 + ∑ j : Fin k, |(M a j : ℝ)| := by
              have hnn : 0 ≤ ∑ j : Fin k, |(M a j : ℝ)| :=
                Finset.sum_nonneg fun j _ => abs_nonneg _
              linarith
            have hB_nn : 0 ≤ B := by linarith
            exact mul_le_mul (hrow a) ih (Finset.prod_nonneg fun i _ => by
              have hnn : 0 ≤ ∑ j : Fin k, |(M i j : ℝ)| :=
                Finset.sum_nonneg fun j _ => abs_nonneg _
              linarith) hB_nn
        simpa using hle_gen Finset.univ
      have hBk_le : B ^ k ≤ B ^ d := pow_le_pow_right₀ hB_ge1 hk
      exact le_trans hcbound (le_trans hprod_le hBk_le)
    let Rnz := (Finset.range (k + 1)).filter (fun r => c r ≠ 0)
    have hRne : Rnz.Nonempty := by
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩⟩
      rw [hck]
      exact pow_ne_zero k (by decide)
    set r0 := Rnz.min' hRne
    have hr0_mem : r0 ∈ Rnz := Finset.min'_mem Rnz hRne
    have hr0_lt : r0 < k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
    have hr0_ne : c r0 ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
    refine ⟨c r0, hr0_ne, ?_⟩
    intro u hu huB
    have hu_lt1 : u < 1 := by nlinarith
    rw [hHM u, hceval u]
    have hfactor :
        ∑ r ∈ Finset.range (k + 1), (c r : ℝ) * u ^ r =
          u ^ r0 * ((c r0 : ℝ) +
            ∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), (c r : ℝ) * u ^ (r - r0)) := by
      have hzero_low : ∀ r ∈ Finset.range (k + 1), r < r0 → c r = 0 := by
        intro r hr hlt
        by_contra hne
        have hmem : r ∈ Rnz := Finset.mem_filter.mpr ⟨hr, hne⟩
        have hle := Finset.min'_le Rnz r hmem
        omega
      have hsplit :
          ∑ r ∈ Finset.range (k + 1), (c r : ℝ) * u ^ r =
            (c r0 : ℝ) * u ^ r0 +
              ∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), (c r : ℝ) * u ^ r := by
        have h1 : ∑ r ∈ Finset.range (k + 1), (c r : ℝ) * u ^ r =
            ∑ r ∈ Finset.range (k + 1),
              ((if r = r0 then (c r0 : ℝ) * u ^ r0 else 0) +
                if r0 < r then (c r : ℝ) * u ^ r else 0) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          by_cases hlt : r < r0
          · have h0 := hzero_low r hr hlt
            have hne : r ≠ r0 := Nat.ne_of_lt hlt
            have hngt : ¬ r0 < r := by omega
            simp [h0, hne, hngt]
          · by_cases heq : r = r0
            · subst heq; simp
            · have hgt : r0 < r := by omega
              simp [heq, hgt]
        rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_filter]
        simp [Finset.mem_range, hr0_lt]
      rw [hsplit, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hgt : r0 < r := (Finset.mem_filter.mp hr).2
        have hexp : r0 + (r - r0) = r := by omega
        calc (c r : ℝ) * u ^ r = (c r : ℝ) * u ^ (r0 + (r - r0)) := by rw [hexp]
          _ = u ^ r0 * ((c r : ℝ) * u ^ (r - r0)) := by rw [pow_add]; ring
    rw [hfactor]
    have htail_abs :
        |∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), (c r : ℝ) * u ^ (r - r0)| < 1 := by
      calc |∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), (c r : ℝ) * u ^ (r - r0)|
          ≤ ∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), |(c r : ℝ) * u ^ (r - r0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), |(c r : ℝ)| * u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hgt : r0 < r := (Finset.mem_filter.mp hr).2
          rw [abs_mul, abs_pow, abs_of_pos hu]
          have hpow_le : u ^ (r - r0) ≤ u := by
            have hge1 : 1 ≤ r - r0 := by omega
            simpa using pow_le_pow_of_le_one (le_of_lt hu) (le_of_lt hu_lt1) hge1
          exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ = u * ∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), |(c r : ℝ)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
        _ ≤ u * ∑ r ∈ Finset.range (k + 1), |(c r : ℝ)| := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hu)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun r _ _ => abs_nonneg _
        _ ≤ u * B ^ d := mul_le_mul_of_nonneg_left hsum_le_Bd (le_of_lt hu)
        _ < 1 := huB
    have hcr0_ge1 : (1 : ℝ) ≤ |(c r0 : ℝ)| := by
      have : (1 : ℤ) ≤ |c r0| := Int.one_le_abs hr0_ne
      exact_mod_cast this
    set tail := ∑ r ∈ (Finset.range (k + 1)).filter (fun r => r0 < r), (c r : ℝ) * u ^ (r - r0)
    have hprod_pos : 0 < (c r0 : ℝ) * ((c r0 : ℝ) + tail) := by
      have habs_lt : |tail| < |(c r0 : ℝ)| := lt_of_lt_of_le htail_abs hcr0_ge1
      rcases lt_or_gt_of_ne (show (c r0 : ℝ) ≠ 0 by exact_mod_cast hr0_ne) with hneg | hpos
      · have htail_ub : tail < -(c r0 : ℝ) := by
          have := (abs_lt.mp habs_lt).2
          rwa [abs_of_neg hneg] at this
        have hsum_neg : (c r0 : ℝ) + tail < 0 := by linarith
        exact mul_pos_of_neg_of_neg hneg hsum_neg
      · have htail_lb : -(c r0 : ℝ) < tail := by
          have := (abs_lt.mp habs_lt).1
          rwa [abs_of_pos hpos] at this
        have hsum_pos : 0 < (c r0 : ℝ) + tail := by linarith
        exact mul_pos hpos hsum_pos
    have hu_pow_pos : 0 < u ^ r0 := pow_pos hu r0
    have hrew : (c r0 : ℝ) * (u ^ r0 * ((c r0 : ℝ) + tail)) =
        u ^ r0 * ((c r0 : ℝ) * ((c r0 : ℝ) + tail)) := by ring
    rw [hrew]
    exact mul_pos hu_pow_pos hprod_pos
  have hdet_ne : ∀ u : ℝ, 0 < u → u * B ^ d < 1 → ∀ k ≤ d, (H k u).det ≠ 0 := by
    intro u hu huB k hk
    rcases hsign_const k hk with ⟨s, _, hs⟩
    have hpos := hs u hu huB
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hN_const : ∀ u : ℝ, 0 < u → u * B ^ d < 1 → N t = N u := by
    intro u hu huB
    have hsame_sign : ∀ k ≤ d, (0 < (H k t).det ↔ 0 < (H k u).det) := by
      intro k hk
      rcases hsign_const k hk with ⟨s, hsne, hs⟩
      have hst := hs t ht htB
      have hsu := hs u hu huB
      rcases lt_or_gt_of_ne (show (s : ℝ) ≠ 0 by exact_mod_cast hsne) with hneg | hpos
      · have h1 : (H k t).det < 0 := by nlinarith
        have h2 : (H k u).det < 0 := by nlinarith
        constructor <;> intro h <;> linarith
      · have h1 : 0 < (H k t).det := by nlinarith
        have h2 : 0 < (H k u).det := by nlinarith
        constructor <;> intro _ <;> assumption
    dsimp only [N]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hi => ?_
    have h1 := hsame_sign i (Nat.le_of_lt hi)
    have h2 := hsame_sign (i + 1) (Nat.succ_le_of_lt hi)
    have hne1t := hdet_ne t ht htB i (Nat.le_of_lt hi)
    have hne2t := hdet_ne t ht htB (i + 1) (Nat.succ_le_of_lt hi)
    have hne1u := hdet_ne u hu huB i (Nat.le_of_lt hi)
    have hne2u := hdet_ne u hu huB (i + 1) (Nat.succ_le_of_lt hi)
    rw [mul_pos_iff, mul_pos_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · left; exact ⟨h1.mp ha, h2.mp hb⟩
      · right
        refine ⟨?_, ?_⟩
        · rcases lt_or_gt_of_ne hne1u with hlt | hgt
          · exact hlt
          · linarith [h1.mpr hgt]
        · rcases lt_or_gt_of_ne hne2u with hlt | hgt
          · exact hlt
          · linarith [h2.mpr hgt]
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · left; exact ⟨h1.mpr ha, h2.mpr hb⟩
      · right
        refine ⟨?_, ?_⟩
        · rcases lt_or_gt_of_ne hne1t with hlt | hgt
          · exact hlt
          · linarith [h1.mp hgt]
        · rcases lt_or_gt_of_ne hne2t with hlt | hgt
          · exact hlt
          · linarith [h2.mp hgt]
  refine ⟨hdet_ne t ht htB, hN_const, ?_⟩
  intro hcard_le
  set Snz := S.filter (fun x => w x ≠ 0)
  set Spos := S.filter (fun x => 0 < w x)
  have hSpos_sub_Snz : Spos ⊆ Snz := by
    intro x hx
    simp only [Finset.mem_filter, Spos, Snz] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hex_lag : ∀ x ∈ Spos, ∃ v : Fin d → ℝ,
      (∀ y ∈ Snz, ∑ j : Fin d, v j * (y : ℝ) ^ j.val = if y = x then 1 else 0) := by
    intro x hx
    have hxSnz : x ∈ Snz := hSpos_sub_Snz hx
    set T := Snz.erase x
    have hTcard : T.card < d := by
      have : T.card = Snz.card - 1 := Finset.card_erase_of_mem hxSnz
      have hpos : 0 < Snz.card := Finset.card_pos.mpr ⟨x, hxSnz⟩
      omega
    rcases Hpl18mIntegerShiftAux.exists_lagrange_vec d T hTcard with ⟨v0, _, hv0⟩
    set denom : ℝ := ∏ y ∈ T, ((x : ℝ) - (y : ℝ))
    have hdenom_ne : denom ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    refine ⟨fun j => v0 j / denom, ?_⟩
    intro y hy
    have hsum : ∑ j : Fin d, (v0 j / denom) * (y : ℝ) ^ j.val =
        (∏ z ∈ T, ((y : ℝ) - (z : ℝ))) / denom := by
      rw [← hv0 y, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      exact div_self hdenom_ne
    · simp only [hyx, ↓reduceIte]
      have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hyx, hy⟩
      have hprod0 : ∏ z ∈ T, ((y : ℝ) - (z : ℝ)) = 0 :=
        Finset.prod_eq_zero hyT (sub_self _)
      rw [hprod0, zero_div]
  let V : Spos → Fin d → ℝ := fun x => Classical.choose (hex_lag x.1 x.2)
  have hV_spec : ∀ (x : Spos) (y : ℤ), y ∈ Snz →
      ∑ j : Fin d, V x j * (y : ℝ) ^ j.val = if y = x.1 then 1 else 0 :=
    fun x y hy => Classical.choose_spec (hex_lag x.1 x.2) y hy
  set Mconst : ℝ := 1 + (Spos.card : ℝ) * ∑ x : Spos, ∑ j : Fin d, (V x j) ^ 2
  have hM_pos : 0 < Mconst := by
    have hnn : 0 ≤ (Spos.card : ℝ) * ∑ x : Spos, ∑ j : Fin d, (V x j) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    dsimp only [Mconst]
    linarith
  set u : ℝ := min (1 / (2 * B ^ d)) (1 / (2 * Mconst))
  have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
  have hu_B : u * B ^ d < 1 := by
    have hu_le : u ≤ 1 / (2 * B ^ d) := min_le_left _ _
    have hBd_pos : 0 < B ^ d := by linarith
    have hmul : u * B ^ d ≤ (1 / (2 * B ^ d)) * B ^ d :=
      mul_le_mul_of_nonneg_right hu_le (le_of_lt hBd_pos)
    have heq : (1 / (2 * B ^ d)) * B ^ d = 1 / 2 := by field_simp
    linarith
  have hu_M : u * Mconst ≤ 1 / 2 := by
    have hu_le : u ≤ 1 / (2 * Mconst) := min_le_right _ _
    have hmul : u * Mconst ≤ (1 / (2 * Mconst)) * Mconst :=
      mul_le_mul_of_nonneg_right hu_le (le_of_lt hM_pos)
    have heq : (1 / (2 * Mconst)) * Mconst = 1 / 2 := by field_simp
    linarith
  have hNu_eq_Nt : N t = N u := hN_const u hu_pos hu_B
  have hdet_u : ∀ k ≤ d, (H k u).det ≠ 0 := hdet_ne u hu_pos hu_B
  set A : Matrix (Fin d) (Fin d) ℝ := H d u
  have hAsymm : A.transpose = A := by
    ext i j
    dsimp only [A, H, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm]
    · by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := fun h => hij h.symm
        simp [hij, hji]
  have hlead_eq : ∀ k (hk : k ≤ d), Hpl18mIntegerShiftAux.leadSub A k hk = H k u := by
    intro k hk
    ext i j
    dsimp only [Hpl18mIntegerShiftAux.leadSub, A, H, Matrix.of_apply, Fin.val_castLE]
    congr 1
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Fin.castLE hk i ≠ Fin.castLE hk j := fun h => hij (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      simp [hij, hne]
  have hdet_lead : ∀ k (hk : k ≤ d), (Hpl18mIntegerShiftAux.leadSub A k hk).det ≠ 0 := by
    intro k hk
    rw [hlead_eq k hk]
    exact hdet_u k hk
  rcases Hpl18mIntegerShiftAux.jacobi_congruence d A hAsymm hdet_lead with ⟨P, hPdet, hPdiag⟩
  let piv : Fin d → ℝ := fun i =>
    (Hpl18mIntegerShiftAux.leadSub A (i.val + 1) (Nat.succ_le_of_lt i.isLt)).det /
      (Hpl18mIntegerShiftAux.leadSub A i.val (Nat.le_of_lt i.isLt)).det
  have hpiv_eq : ∀ i : Fin d, piv i = (H (i.val + 1) u).det / (H i.val u).det := by
    intro i; dsimp only [piv]; rw [hlead_eq, hlead_eq]
  have hpiv_pos_iff : ∀ i : Fin d, 0 < piv i ↔ 0 < (H i.val u).det * (H (i.val + 1) u).det := by
    intro i
    rw [hpiv_eq]
    have h0 := hdet_u i.val (Nat.le_of_lt i.isLt)
    have hsq : 0 < (H i.val u).det ^ 2 := sq_pos_of_ne_zero h0
    constructor
    · intro hpos
      have hmul : 0 < ((H (i.val + 1) u).det / (H i.val u).det) * (H i.val u).det ^ 2 :=
        mul_pos hpos hsq
      have heq : ((H (i.val + 1) u).det / (H i.val u).det) * (H i.val u).det ^ 2 =
          (H i.val u).det * (H (i.val + 1) u).det := by field_simp [h0]
      linarith
    · intro hpos
      have hdiv : 0 < ((H i.val u).det * (H (i.val + 1) u).det) / (H i.val u).det ^ 2 :=
        div_pos hpos hsq
      have heq : ((H i.val u).det * (H (i.val + 1) u).det) / (H i.val u).det ^ 2 =
          (H (i.val + 1) u).det / (H i.val u).det := by field_simp [h0]
      linarith
  set Ipos : Finset (Fin d) := Finset.univ.filter (fun i => 0 < piv i)
  have hNu_eq_Ipos : N u = Ipos.card := by
    dsimp only [N]
    have himg : Ipos.image Fin.val =
        (Finset.range d).filter (fun i => 0 < (H i u).det * (H (i + 1) u).det) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, Ipos]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.isLt, (hpiv_pos_iff i).mp hi⟩
      · rintro ⟨hm, hpos⟩
        exact ⟨⟨m, hm⟩, (hpiv_pos_iff ⟨m, hm⟩).mpr hpos, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]
  have hle_Spos : Ipos.card ≤ Spos.card := by
    let emb : (Ipos → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun z i => if hi : i ∈ Ipos then z ⟨i, hi⟩ else 0
        map_add' := fun z₁ z₂ => by funext i; by_cases hi : i ∈ Ipos <;> simp [hi]
        map_smul' := fun r z => by funext i; by_cases hi : i ∈ Ipos <;> simp [hi] }
    let evalPoly : (Fin d → ℝ) →ₗ[ℝ] (Spos → ℝ) :=
      { toFun := fun v x => ∑ j : Fin d, v j * (x.1 : ℝ) ^ j.val
        map_add' := fun v₁ v₂ => by funext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by funext x; simp [Finset.mul_sum, mul_assoc] }
    let mulP : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.mulVecLin P.transpose
    let φ : (Ipos → ℝ) →ₗ[ℝ] (Spos → ℝ) := evalPoly.comp (mulP.comp emb)
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      set y : Fin d → ℝ := emb z
      set v : Fin d → ℝ := P.transpose.mulVec y
      have hquad1 : dotProduct v (A.mulVec v) = ∑ i : Fin d, piv i * (y i) ^ 2 :=
        Hpl18mIntegerShiftAux.quad_form_congruence A P piv hPdiag y
      have hquad2 : dotProduct v (A.mulVec v) =
          (∑ x ∈ S, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2) -
            u * ∑ j : Fin d, (v j) ^ 2 :=
        Hpl18mIntegerShiftAux.quad_form_H S w d u v
      have hle0 : dotProduct v (A.mulVec v) ≤ 0 := by
        rw [hquad2]
        have hsum_le : ∑ x ∈ S, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2 ≤ 0 := by
          refine Finset.sum_nonpos fun x hx => ?_
          by_cases hwx : 0 < w x
          · have hxpos : x ∈ Spos := Finset.mem_filter.mpr ⟨hx, hwx⟩
            have hval0 : (∑ j : Fin d, v j * (x : ℝ) ^ j.val) = 0 := congrFun hz ⟨x, hxpos⟩
            rw [hval0]; norm_num
          · have hwx_le : (w x : ℝ) ≤ 0 := by exact_mod_cast (show w x ≤ 0 by omega)
            exact mul_nonpos_of_nonpos_of_nonneg hwx_le (sq_nonneg _)
        have hu_ge : 0 ≤ u * ∑ j : Fin d, (v j) ^ 2 :=
          mul_nonneg (le_of_lt hu_pos) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        linarith
      have hterm_ge : ∀ i : Fin d, 0 ≤ piv i * (y i) ^ 2 := by
        intro i
        by_cases hi : i ∈ Ipos
        · exact mul_nonneg (le_of_lt (Finset.mem_filter.mp hi).2) (sq_nonneg _)
        · have hy0 : y i = 0 := by simp [y, emb, hi]
          rw [hy0]; norm_num
      have hsum_eq0 : ∑ i : Fin d, piv i * (y i) ^ 2 = 0 := by
        have hge0 : 0 ≤ ∑ i : Fin d, piv i * (y i) ^ 2 := Finset.sum_nonneg fun i _ => hterm_ge i
        linarith
      funext ⟨i, hi⟩
      have hterm0 : piv i * (y i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_ge j).mp hsum_eq0 i (Finset.mem_univ i)
      have hp_ne : piv i ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi).2
      have hy0 : y i = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hp_ne)
      simpa [y, emb, hi] using hy0
    have hcard := Hpl18mIntegerShiftAux.card_le_of_inj_linear φ hinj
    simpa [Fintype.card_coe] using hcard
  have hSpos_le : Spos.card ≤ Ipos.card := by
    have hPT_unit : IsUnit P.transpose.det := by
      rw [Matrix.det_transpose, hPdet]
      exact isUnit_one
    let spanLag : (Spos → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun α j => ∑ x : Spos, α x * V x j
        map_add' := fun α₁ α₂ => by
          funext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r α => by
          funext j; simp [Finset.mul_sum, mul_assoc] }
    let invPT : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.mulVecLin (P.transpose)⁻¹
    let projPos : (Fin d → ℝ) →ₗ[ℝ] (Ipos → ℝ) :=
      { toFun := fun y i => y i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let θ : (Spos → ℝ) →ₗ[ℝ] (Ipos → ℝ) := projPos.comp (invPT.comp spanLag)
    have hinj : Function.Injective θ := by
      rw [injective_iff_map_eq_zero]
      intro α hα
      set v : Fin d → ℝ := spanLag α
      set y : Fin d → ℝ := (P.transpose)⁻¹.mulVec v
      have hv_eq : P.transpose.mulVec y = v := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P.transpose hPT_unit, Matrix.one_mulVec]
      have hquad1 : dotProduct v (A.mulVec v) = ∑ i : Fin d, piv i * (y i) ^ 2 := by
        rw [← hv_eq]
        exact Hpl18mIntegerShiftAux.quad_form_congruence A P piv hPdiag y
      have hle0 : dotProduct v (A.mulVec v) ≤ 0 := by
        rw [hquad1]
        refine Finset.sum_nonpos fun i _ => ?_
        by_cases hi : i ∈ Ipos
        · have hyi : y i = 0 := congrFun hα ⟨i, hi⟩
          rw [hyi]; norm_num
        · have hp_le : piv i ≤ 0 := by
            have : ¬ 0 < piv i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            linarith
          exact mul_nonpos_of_nonpos_of_nonneg hp_le (sq_nonneg _)
      have hquad2 : dotProduct v (A.mulVec v) =
          (∑ x ∈ S, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2) -
            u * ∑ j : Fin d, (v j) ^ 2 :=
        Hpl18mIntegerShiftAux.quad_form_H S w d u v
      have heval_Snz : ∀ x ∈ Snz,
          (∑ j : Fin d, v j * (x : ℝ) ^ j.val) =
            if hx : x ∈ Spos then α ⟨x, hx⟩ else 0 := by
        intro x hx
        have hswap : ∑ j : Fin d, v j * (x : ℝ) ^ j.val =
            ∑ y : Spos, α y * ∑ j : Fin d, V y j * (x : ℝ) ^ j.val := by
          dsimp only [v, spanLag, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ∑ j : Fin d, (∑ y : Spos, α y * V y j) * (x : ℝ) ^ j.val =
              ∑ j : Fin d, ∑ y : Spos, α y * (V y j * (x : ℝ) ^ j.val) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
        rw [hswap]
        have hcongr : ∑ y : Spos, α y * ∑ j : Fin d, V y j * (x : ℝ) ^ j.val =
            ∑ y : Spos, if x = y.1 then α y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hV_spec y x hx]
          split_ifs <;> simp
        rw [hcongr]
        by_cases hxpos : x ∈ Spos
        · simp only [hxpos, ↓reduceDIte]
          have hite : ∀ y : Spos, (if x = y.1 then α y else 0) =
              if y = ⟨x, hxpos⟩ then α ⟨x, hxpos⟩ else 0 := by
            intro y
            by_cases hyx : y = ⟨x, hxpos⟩
            · subst hyx; simp
            · have hne : x ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
              simp [hyx, hne]
          rw [Finset.sum_congr rfl fun y _ => hite y, Finset.sum_ite_eq']
          simp
        · simp only [hxpos, ↓reduceDIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : x ≠ y.1 := fun h => hxpos (h ▸ y.2)
          simp [hne]
      have hmain_ge : ∑ x : Spos, (α x) ^ 2 ≤
          ∑ x ∈ S, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2 := by
        have hrew : ∑ x ∈ S, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2 =
            ∑ x : Spos, (w x.1 : ℝ) * (α x) ^ 2 := by
          have hsub : ∑ x ∈ Spos, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2 =
              ∑ x ∈ S, (w x : ℝ) * (∑ j : Fin d, v j * (x : ℝ) ^ j.val) ^ 2 := by
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro x hxS hxnot
            by_cases hwx0 : w x = 0
            · simp [hwx0]
            · have hxSnz : x ∈ Snz := Finset.mem_filter.mpr ⟨hxS, hwx0⟩
              rw [heval_Snz x hxSnz]
              simp [hxnot]
          rw [← hsub, ← Finset.sum_attach Spos]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [heval_Snz x.1 (hSpos_sub_Snz x.2)]
          simp [x.2]
        rw [hrew]
        refine Finset.sum_le_sum fun x _ => ?_
        have hwx1 : (1 : ℝ) ≤ (w x.1 : ℝ) := by
          have : 0 < w x.1 := (Finset.mem_filter.mp x.2).2
          exact_mod_cast (show (1 : ℤ) ≤ w x.1 by omega)
        nlinarith [sq_nonneg (α x)]
      have hnorm_le : ∑ j : Fin d, (v j) ^ 2 ≤ Mconst * ∑ x : Spos, (α x) ^ 2 := by
        have h1 : ∀ j : Fin d, (v j) ^ 2 ≤
            (Spos.card : ℝ) * ∑ x : Spos, (α x) ^ 2 * (V x j) ^ 2 := by
          intro j
          dsimp only [v, spanLag, LinearMap.coe_mk, AddHom.coe_mk]
          have hcs := Hpl18mIntegerShiftAux.sq_sum_le_card_mul_sum_sq_real
            (Finset.univ : Finset Spos) (fun x => α x * V x j)
          have hcard_u : ((Finset.univ : Finset Spos).card : ℝ) = (Spos.card : ℝ) := by
            simp
          rw [hcard_u] at hcs
          refine le_trans hcs (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl fun x _ => mul_pow _ _ 2
        calc ∑ j : Fin d, (v j) ^ 2
            ≤ ∑ j : Fin d, (Spos.card : ℝ) * ∑ x : Spos, (α x) ^ 2 * (V x j) ^ 2 :=
              Finset.sum_le_sum fun j _ => h1 j
          _ = (Spos.card : ℝ) * ∑ x : Spos, (α x) ^ 2 * ∑ j : Fin d, (V x j) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
          _ ≤ (Spos.card : ℝ) * ∑ x : Spos,
                (α x) ^ 2 * (∑ y : Spos, ∑ j : Fin d, (V y j) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine Finset.sum_le_sum fun x _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact Finset.single_le_sum
              (f := fun y : Spos => ∑ j : Fin d, (V y j) ^ 2)
              (fun y _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
              (Finset.mem_univ x)
          _ = ((Spos.card : ℝ) * ∑ y : Spos, ∑ j : Fin d, (V y j) ^ 2) *
                ∑ x : Spos, (α x) ^ 2 := by
            rw [← Finset.sum_mul]
            ring
          _ ≤ Mconst * ∑ x : Spos, (α x) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _)
            dsimp only [Mconst]
            linarith
      have hge_half : (1 / 2 : ℝ) * ∑ x : Spos, (α x) ^ 2 ≤ dotProduct v (A.mulVec v) := by
        rw [hquad2]
        have hu_norm : u * ∑ j : Fin d, (v j) ^ 2 ≤ (1 / 2 : ℝ) * ∑ x : Spos, (α x) ^ 2 := by
          calc u * ∑ j : Fin d, (v j) ^ 2
              ≤ u * (Mconst * ∑ x : Spos, (α x) ^ 2) :=
                mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hu_pos)
            _ = (u * Mconst) * ∑ x : Spos, (α x) ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) * ∑ x : Spos, (α x) ^ 2 :=
                mul_le_mul_of_nonneg_right hu_M (Finset.sum_nonneg fun x _ => sq_nonneg _)
        linarith
      have hsq_sum0 : ∑ x : Spos, (α x) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ x : Spos, (α x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
        linarith
      funext x
      have hterm0 : (α x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (α y)).mp hsq_sum0 x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hterm0
    have hcard := Hpl18mIntegerShiftAux.card_le_of_inj_linear θ hinj
    simpa [Fintype.card_coe] using hcard
  rw [hNu_eq_Nt, hNu_eq_Ipos]
  omega
