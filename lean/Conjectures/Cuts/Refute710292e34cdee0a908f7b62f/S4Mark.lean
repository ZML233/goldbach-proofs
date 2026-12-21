import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Stages

section
open Finset MeasureTheory
namespace SM4

private theorem abs_sub_le_sum_Ico_steps (y : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    |y b - y a| ≤ ∑ j ∈ Ico a b, |y (j+1) - y j| := by
  suffices h : ∀ n : ℕ, |y (a + n) - y a| ≤
      ∑ j ∈ Ico a (a + n), |y (j+1) - y j| by
    simpa only [show a + ((b-a).toNat : ℤ) = b by omega] using h (b-a).toNat
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Ico a (a + ((n+1 : ℕ) : ℤ)) = insert (a + n) (Ico a (a + n)) := by
      ext j
      simp only [mem_Ico, mem_insert]
      omega
    rw [hI, sum_insert (by simp), Nat.cast_succ, ← add_assoc]
    calc
      _ = |(y (a+n+1) - y (a+n)) + (y (a+n) - y a)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl ih)

/-- One common bound for every index, using each edge of the interval at most once. -/
theorem abs_le_zero_add_sum_Ico_steps (y : ℤ → ℝ) (N : ℕ) {k : ℤ}
    (hk : k ∈ Icc (-(N : ℤ)) N) :
    |y k| ≤ |y 0| + ∑ j ∈ Ico (-(N : ℤ)) N, |y (j+1) - y j| := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk
  have aux : ∀ a b : ℤ, -(N : ℤ) ≤ a → a ≤ b → b ≤ N →
      |y b - y a| ≤ ∑ j ∈ Ico (-(N : ℤ)) N, |y (j+1) - y j| := by
    intro a b ha hab hb
    refine (abs_sub_le_sum_Ico_steps y hab).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨ha.trans h1, h2.trans_le hb⟩
  calc
    |y k| = |y 0 + (y k - y 0)| := by rw [add_sub_cancel]
    _ ≤ |y 0| + |y k - y 0| := abs_add_le ..
    _ ≤ _ := by
      apply add_le_add le_rfl
      rcases le_total 0 k with h | h
      · exact aux 0 k (by omega) h hu
      · rw [abs_sub_comm]
        exact aux k 0 hl h (by omega)

/-- Maximal second-moment bound using only the steps in the specified window. -/
theorem measureReal_exists_abs_gt_Icc {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (Y : ℤ → X → ℝ)
    {N : ℕ} {B C t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (h0 : Integrable (fun x => (Y 0 x)^2) ν)
    (hB : (∫ x, (Y 0 x)^2 ∂ν) ≤ B)
    (hi : ∀ j ∈ Ico (-(N : ℤ)) N, Integrable (fun x => (Y (j+1) x - Y j x)^2) ν)
    (hC : ∀ j ∈ Ico (-(N : ℤ)) N,
      (∫ x, (Y (j+1) x - Y j x)^2 ∂ν) ≤ C / (N : ℝ)^2) :
    ν.real {x | ∃ k ∈ Icc (-(N : ℤ)) N, t < |Y k x|} ≤ (2*B + 8*C) / t^2 := by
  let J := Ico (-(N : ℤ)) (N : ℤ)
  have hcard : (J.card : ℝ) = 2*(N : ℝ) := by
    have hc : J.card = 2*N := by
      dsimp [J]
      rw [Int.card_Ico]
      omega
    rw [hc]
    push_cast
    rfl
  let D := fun (j : ℤ) (x : X) => (Y (j+1) x - Y j x)^2
  let Z := fun x => 2 * ((Y 0 x)^2 + (2*(N : ℝ)) * ∑ j ∈ J, D j x)
  have hD : Integrable (fun x => ∑ j ∈ J, D j x) ν :=
    integrable_finsetSum J (f := D) hi
  have hZ : Integrable Z ν := (h0.add (hD.const_mul (2*(N : ℝ)))).const_mul 2
  have hpos : 0 ≤ᵐ[ν] Z := by
    apply ae_of_all
    intro x
    change 0 ≤ 2 * ((Y 0 x)^2 + (2*(N : ℝ)) * ∑ j ∈ J, D j x)
    have hd : 0 ≤ ∑ j ∈ J, D j x := sum_nonneg (fun _ _ => sq_nonneg _)
    positivity
  have hsub : {x | ∃ k ∈ Icc (-(N : ℤ)) N, t < |Y k x|} ⊆ {x | t^2 ≤ Z x} := by
    rintro x ⟨k, hk, hx⟩
    let d := fun j : ℤ => |Y (j+1) x - Y j x|
    have hsum : (∑ j ∈ J, d j)^2 ≤ (2*(N : ℝ)) * ∑ j ∈ J, D j x := by
      simpa only [d, D, sq_abs, hcard] using
        (sq_sum_le_card_mul_sum_sq (s := J) (f := d))
    have hpath : t ≤ |Y 0 x| + ∑ j ∈ J, d j :=
      hx.le.trans (abs_le_zero_add_sum_Ico_steps (fun j => Y j x) N hk)
    change t^2 ≤ Z x
    calc
      t^2 ≤ (|Y 0 x| + ∑ j ∈ J, d j)^2 := pow_le_pow_left₀ ht.le hpath _
      _ ≤ 2 * (|Y 0 x|^2 + (∑ j ∈ J, d j)^2) := add_sq_le
      _ ≤ Z x := by
        rw [sq_abs]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) (by norm_num)
  have hmean : (∫ x, Z x ∂ν) ≤ 2*B + 8*C := by
    have hsum : (∫ x, ∑ j ∈ J, D j x ∂ν) ≤ 2*(N : ℝ) * (C / (N : ℝ)^2) := by
      rw [integral_finsetSum J (f := D) hi]
      calc
        _ ≤ ∑ _j ∈ J, C / (N : ℝ)^2 := sum_le_sum hC
        _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
    unfold Z
    rw [integral_const_mul, integral_add h0 (hD.const_mul (2*(N : ℝ))), integral_const_mul]
    calc
      _ ≤ 2 * (B + 2*(N : ℝ) * (2*(N : ℝ) * (C / (N : ℝ)^2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hB
          (mul_le_mul_of_nonneg_left hsum (by positivity))) (by norm_num)
      _ = _ := by
        have hn : (0 : ℝ) < N := by exact_mod_cast hN
        field_simp
        ring
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg t)).trans
    ((mul_meas_ge_le_integral_of_nonneg hpos hZ (t^2)).trans hmean)

/-- Version with global hypotheses on the family and its increments. -/
theorem measureReal_exists_abs_gt_Icc_of_forall {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (Y : ℤ → X → ℝ)
    {N : ℕ} {B C t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (hY : ∀ k, Integrable (fun x => (Y k x)^2) ν)
    (hi : ∀ j, Integrable (fun x => (Y (j+1) x - Y j x)^2) ν)
    (hB : (∫ x, (Y 0 x)^2 ∂ν) ≤ B)
    (hC : ∀ j, (∫ x, (Y (j+1) x - Y j x)^2 ∂ν) ≤ C / (N : ℝ)^2) :
    ν.real {x | ∃ k ∈ Icc (-(N : ℤ)) N, t < |Y k x|} ≤ (2*B + 8*C) / t^2 :=
  measureReal_exists_abs_gt_Icc ν Y hN ht (hY 0) hB (fun j _ => hi j) (fun j _ => hC j)

end SM4
end
