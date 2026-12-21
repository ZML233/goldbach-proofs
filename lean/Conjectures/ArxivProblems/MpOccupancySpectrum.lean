import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

theorem Conjectures.ArxivProblems.MpOccupancySpectrum : (∀ (N : ℕ), 1 ≤ N → ∀ (S B : Matrix (Fin N) (Fin N) ℝ),
let r := fun i => ∑ j, S i j
(∀ i j, S i j = S j i ∧ B i j = B j i ∧ 0 ≤ S i j ∧ 0 ≤ B i j) →
(∀ i, r i < 1) → (∀ i j, S i j = (1 - r i) * B i j * (1 - r j)) →
∀ (v : Fin N → ℝ) (σ : ℝ), (∀ i, 0 ≤ v i) → (∑ i, v i ^ 2) = 1 →
0 < σ → (∀ i, (∑ j, S i j * v j) = σ * v i) →
let a := ∑ i, v i ^ 2 * r i
let ray := ∑ i, ∑ j, v i * B i j * v j
σ ≤ a ∧ a < 1 ∧ σ ≤ (1 - a) ^ 2 * ray ∧
  (1 - a) ^ 2 * ray ≤ (1 - a) ^ 2 * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖) := by
  intro N hN S B r hs hr he v σ hv hn hσ hV a ray
  let W := fun i j => v i * S i j * v j
  have sym (i j) : W i j = W j i := by unfold W; rw [(hs i j).1]; ring
  have row (i) : (∑ j, W i j) = σ*(v i)^2 := by
    unfold W
    simp_rw [mul_assoc (v i) (S i _), ← Finset.mul_sum, hV]
    ring
  have total : (∑ i, ∑ j, W i j) = σ := by
    simp_rw [row, ← Finset.mul_sum,hn,mul_one]
  have sqrow : (∑ i, ∑ j, v i ^ 2 * S i j) = a := by
    simp_rw [← Finset.mul_sum];rfl
  have sqcol : (∑ i, ∑ j, v j ^ 2 * S i j) = a := by
    rw [Finset.sum_comm, ← sqrow]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [(hs j i).1]
  have lower : σ ≤ a := by
    have est : (∑ i, ∑ j, (W i j + W i j)) ≤ ∑ i, ∑ j, (v i ^ 2 * S i j + v j ^ 2 * S i j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      unfold W
      linarith [mul_nonneg (sq_nonneg (v i-v j)) (hs i j).2.2.1]
    simp only [Finset.sum_add_distrib,total,sqrow,sqcol] at est
    linarith
  have upper : a < 1 := by
    have ex : ∃ i ∈ Finset.univ, 0 < v i ^ 2 := by
      by_contra! h
      have z := Finset.sum_nonpos h
      linarith
    obtain ⟨i,hi,pi⟩ := ex
    refine lt_of_lt_of_eq (Finset.sum_lt_sum (g:=fun j => v j ^ 2)
      (fun j _ => mul_le_of_le_one_right (sq_nonneg (v j)) (hr j).le)
      ⟨i,hi,mul_lt_of_lt_one_right pi (hr i)⟩) hn
  let c := 1-a
  let d := fun i => 1-r i
  have pc : 0 < c := sub_pos.mpr upper
  have pd (i) : 0 < d i := sub_pos.mpr (hr i)
  have avg : (∑ i, ∑ j, d i * W i j) = c*σ := by
    simp_rw [← Finset.mul_sum,row]
    unfold c d a
    rw [sub_mul,one_mul,Finset.sum_mul]
    conv => rhs; lhs; rw [← mul_one σ,← hn,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have avg' : (∑ i, ∑ j, d j * W i j) = c*σ := by
    rw [Finset.sum_comm, ← avg]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]
  have am (x y : ℝ) (px : 0 < x) (py : 0 < y) :
      (3*c-x-y)*x*y ≤ c^3 := by
    by_cases h : 0 ≤ 3*c-x-y
    · linarith [mul_nonneg h (sq_nonneg (x-y)),
        mul_nonneg (sq_nonneg (x+y-2*c)) (show 0 ≤ x+y+c by positivity)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge h) px.le) py.le).trans (by positivity)
  have est : (∑ i, ∑ j, (3*c * W i j - d i * W i j - d j * W i j)) ≤ c^3*ray := by
    unfold ray
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    unfold W
    rw [show S i j = d i * B i j * d j from he i j]
    have p := mul_le_mul_of_nonneg_right (am _ _ (pd i) (pd j))
      (mul_nonneg (mul_nonneg (hv i) (hs i j).2.2.2) (hv j))
    linarith
  simp only [← Finset.mul_sum] at avg
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,total,avg,avg'] at est
  refine ⟨lower,upper,?_,mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  · apply (mul_le_mul_iff_right₀ pc).mp
    change c*σ ≤ c*(c^2*ray)
    linarith
  · let V : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
    let L := (Matrix.toEuclideanLin B).toContinuousLinearMap
    have norm : ‖V‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [V, Real.norm_eq_abs, sq_abs, hn]
    have inner : inner ℝ V (L V) = ray := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (B.mulVec v) ⬝ᵥ (star v) = _
      simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e : ‖Inner.inner ℝ V (L V)‖ ≤ ‖V‖ * ‖L V‖ := norm_inner_le_norm V (L V)
    rw [inner, Real.norm_eq_abs,norm,one_mul] at e
    exact (le_abs_self ray).trans (e.trans (by simpa [norm] using L.le_opNorm V))

