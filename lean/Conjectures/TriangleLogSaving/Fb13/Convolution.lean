import Conjectures.TriangleLogSaving.Fb13.FBArc

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log)

-- The orthogonality and Parseval arguments adapt our PF17 Transform to complex coefficients.
private def row (X T : ℕ) (f : ℕ → ℂ) (k : ZMod (4*X+1)) : ℂ :=
  ∑ j ∈ range T, f j * ZMod.stdAddChar (k * (j : ZMod (4*X+1)))

/-- Orthogonality on the full residue system, indexed by natural numbers. -/
private theorem ft_orth (X r s : ℕ) (hr : r < 4*X+1) (hs : s < 4*X+1) :
    (∑ k : ZMod (4*X+1), ZMod.stdAddChar (k * (r : ZMod (4*X+1))) *
      star (ZMod.stdAddChar (k * (s : ZMod (4*X+1))))) =
    if r = s then (4*(X:ℂ)+1) else 0 := by
  have hR : 0 < ringChar (ZMod (4*X+1)) := by rw [ringChar.eq (ZMod (4*X+1)) (4*X+1)]; omega
  have hstar (j : ZMod (4*X+1)) : star (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) :=
    AddChar.starComp_apply (φ := ZMod.stdAddChar) hR j
  simp_rw [hstar, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt hs]
  split <;> push_cast <;> rfl

private theorem row_sq (X T : ℕ) (f : ℕ → ℂ) (k : ZMod (4*X+1)) :
    (‖row X T f k‖ : ℂ)^2 =
      ∑ x ∈ range T, ∑ y ∈ range T,
        (f x * star (f y)) * (ZMod.stdAddChar (k * (x : ZMod (4*X+1))) *
          star (ZMod.stdAddChar (k * (y : ZMod (4*X+1))))) := by
  have h (z : ℂ) : (‖z‖ : ℂ)^2 = z * star z := (Complex.mul_conj' z).symm
  rw [h, row, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul]
  ring

private theorem row_parseval {X T : ℕ} (hT : T ≤ 4*X+1) (f : ℕ → ℂ) :
    (∑ k : ZMod (4*X+1), ‖row X T f k‖^2) =
    (4*(X:ℝ)+1) * ∑ x ∈ range T, ‖f x‖^2 := by
  have hlt (x : ℕ) (hx : x ∈ range T) := (mem_range.mp hx).trans_le hT
  apply Complex.ofReal_injective
  push_cast
  simp_rw [row_sq X T f]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ range T, (f x * star (f y)) * (if x = y then (4*(X:ℂ)+1) else 0) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.mul_sum, ft_orth X x y (hlt x hx) (hlt y hy)]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp only [ite_true, Complex.star_def, Complex.mul_conj']
        ring
      · intro y _ hy
        rw [ite_eq_right (Ne.symm hy), mul_zero]

private def fullConv (X : ℕ) (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (2*X), ∑ i ∈ range (2*X), if j+i = n then f j * g i else 0

private theorem row_conv (X : ℕ) (f g : ℕ → ℂ) (k : ZMod (4*X+1)) :
    row X (4*X) (fullConv X f g) k = row X (2*X) f k * row X (2*X) g k := by
  simp only [row, fullConv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hm : j+i ∈ range (4*X) := mem_range.mpr (by
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega)
  rw [sum_eq_single_of_mem (j+i) hm]
  · rw [ite_eq_left rfl, Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
    ring
  · intro n _ hn
    rw [ite_eq_right (Ne.symm hn), zero_mul]

private theorem fullConv_eq {X n : ℕ} (hn : n < 2*X) (f g : ℕ → ℂ) :
    fullConv X f g n = ∑ j ∈ range (n+1), f j * g (n-j) := by
  unfold fullConv
  have hs : range (n+1) ⊆ range (2*X) := range_mono (by omega)
  rw [← sum_subset hs]
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [sum_eq_single_of_mem (n-j) (mem_range.mpr (by omega))]
    · exact ite_eq_left (by omega)
    · intro i _ hi
      exact ite_eq_right (by omega)
  · intro j _ hj
    have hj' := mt mem_range.mpr hj
    exact sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem fullConv_l2 {X : ℕ} {V : ℝ} (f g : ℕ → ℂ)
    (hf : ∀ α : ℝ, ‖∑ j ∈ range (2*X), f j * PF.phase α j‖ ≤ V) :
    (∑ n ∈ range (4*X), ‖fullConv X f g n‖^2) ≤
      V^2 * ∑ i ∈ range (2*X), ‖g i‖^2 := by
  have hf' (k : ZMod (4*X+1)) : ‖row X (2*X) f k‖ ≤ V := by
    simp only [row, PF.arc_phase_zmod]
    exact hf _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(X:ℝ)+1)
  rw [← row_parseval (show 4*X ≤ 4*X+1 by omega)]
  calc
    _ ≤ ∑ k : ZMod (4*X+1), V^2 * ‖row X (2*X) g k‖^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [row_conv, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf' k) 2) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, row_parseval (show 2*X ≤ 4*X+1 by omega)]
      ring

theorem conv_l1 {X : ℕ} {V : ℝ} (f g : ℕ → ℂ)
    (hf : ∀ α : ℝ, ‖∑ j ∈ Finset.range (2*X), f j * PF.phase α j‖ ≤ V) :
    (∑ n ∈ ev X, ‖∑ j ∈ Finset.range (n+1), f j * g (n-j)‖)^2 ≤
      (X:ℝ) * V^2 * (∑ i ∈ Finset.range (2*X), ‖g i‖^2) := by
  have hn (n : ℕ) (hn : n ∈ ev X) : n < 2*X := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hsub : ev X ⊆ range (4*X) := by
    intro n hm
    exact mem_range.mpr ((hn n hm).trans_le (by omega))
  have hcard : ((ev X).card : ℝ) ≤ X := by
    apply Nat.cast_le.mpr
    refine (card_le_card (filter_subset Even (Ico X (2*X)))).trans ?_
    rw [Nat.card_Ico]
    omega
  have hc := sum_mul_sq_le_sq_mul_sq (ev X) (fun _ => (1:ℝ)) (fun n => ‖fullConv X f g n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have he (n : ℕ) (hm : n ∈ ev X) :
      ‖∑ j ∈ range (n+1), f j * g (n-j)‖ = ‖fullConv X f g n‖ := by
    rw [fullConv_eq (hn n hm)]
  rw [sum_congr rfl he, mul_assoc]
  refine hc.trans (mul_le_mul hcard ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (fullConv_l2 f g hf)

private def cutRem (C a b j : ℕ) : ℂ :=
  if j ∈ Ioc a b then (FB.rem C j : ℂ) else 0

private theorem cutRem_sum {C a b N : ℕ} (hN : b < N) (u : ℕ → ℂ) :
    (∑ j ∈ range N, cutRem C a b j * u j) =
      ∑ j ∈ Ioc a b, (FB.rem C j : ℂ) * u j := by
  have hs : Ioc a b ⊆ range N := fun _ hj => mem_range.mpr ((mem_Ioc.mp hj).2.trans_lt hN)
  rw [← sum_subset hs]
  · refine sum_congr rfl fun j hj => ?_
    rw [cutRem, ite_eq_left hj]
  · intro j _ hj
    rw [cutRem, ite_eq_right hj, zero_mul]

private theorem prime_energy (X : ℕ) :
    (∑ i ∈ range (2*X), ‖(primeInd i : ℂ)‖^2) ≤ 2*(X:ℝ) := by
  calc
    _ ≤ ∑ _i ∈ range (2*X), (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      unfold primeInd
      split <;> simp
    _ = _ := by simp

private theorem res_cost (x l : ℝ) (D : ℕ) (hl : 2 ≤ l) :
    x * (x/l^(D+1))^2 * (2*x) ≤ (x^2/l^D)^2 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  calc
    _ = (x^2/l^D)^2 * (2/l^2) := by rw [pow_succ l D]; field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity)).mpr
      (by nlinarith only [hl]))

theorem fixed_res (h : SmoothRough) : FixedResidue := by
  intro D
  filter_upwards [h (D+1), eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
    with X hX hx hl C a b hu hs
  have hl' : 2 ≤ log X := hl
  have hp : 0 < log X := lt_of_lt_of_le (by norm_num) hl'
  have hb := hs.2.2
  have hf (α : ℝ) :
      ‖∑ j ∈ range (2*X), cutRem C a b j * PF.phase α j‖ ≤ PF.save X (D+1) := by
    rw [cutRem_sum (show b < 2*X by omega)]
    exact hX C hu α a b hs
  have he (n : ℕ) (hn : n ∈ ev X) :
      |residual n C a b| = ‖∑ j ∈ range (n+1), cutRem C a b j * (primeInd (n-j) : ℂ)‖ := by
    have hlow := (mem_Ico.mp (mem_filter.mp hn).1).1
    rw [cutRem_sum (show b < n+1 by omega) (fun j => (primeInd (n-j) : ℂ))]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, residual]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sum_congr rfl he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (conv_l1 (cutRem C a b) (fun i => (primeInd i : ℂ)) hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (prime_energy X) (by positivity)).trans ?_
  exact res_cost X (log X) D hl'

end FB
end
