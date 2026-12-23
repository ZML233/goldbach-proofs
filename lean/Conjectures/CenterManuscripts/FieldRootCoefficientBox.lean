import Mathlib

open Polynomial

theorem Conjectures.CenterManuscripts.FieldRootCoefficientBox : (by
  classical
  exact ∀ (e d L : ℕ) (a : ℂ) (z : Fin e → ℂ), e ≤ d → ‖a‖ * (∏ i, max 1 ‖z i‖) ≤ Real.exp ((e:ℝ) * L) → ∀ j : ℕ, ‖(Polynomial.C a * ∏ i, (Polynomial.X - Polynomial.C (z i))).coeff j‖ ≤ (2:ℝ)^d * 3^(d*L)) := by
  classical
  intro e d L a z hed hb j
  let f := fun i => (X - C (z i) : Polynomial ℂ)
  let p := C a * ∏ i, f i
  have hm (S : Finset (Fin e)) :
      (∏ i ∈ S, f i).mahlerMeasure = ∏ i ∈ S, max 1 ‖z i‖ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,mahlerMeasure_mul,ih]
      simp only [f,mahlerMeasure_X_sub_C]
  have hp : p.mahlerMeasure = ‖a‖ * ∏ i, max 1 ‖z i‖ := by
    unfold p
    rw [mahlerMeasure_mul,hm,mahlerMeasure_const]
  have hn : p.natDegree ≤ d := by
    unfold p
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_prod_le _ _).trans (by simpa [f] using hed)
  have hc : ((p.natDegree.choose j : ℕ):ℝ) ≤ 2^d := by
    exact_mod_cast (Nat.choose_le_two_pow p.natDegree j).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn)
  have ht : p.mahlerMeasure ≤ 3^(d*L) := by
    rw [hp]
    refine hb.trans ?_
    calc
      _ = Real.exp 1 ^ (e*L) := by rw [← Real.exp_nat_mul];simp
      _ ≤ (3:ℝ)^(e*L) := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hed)
  exact (norm_coeff_le_choose_mul_mahlerMeasure j p).trans
    (mul_le_mul hc ht p.mahlerMeasure_nonneg (by positivity))
