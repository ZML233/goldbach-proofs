import Conjectures.TriangleLogSaving.Bi02.Recovery

/-!
Mean square of a finite sum of waves. Distinct frequencies contribute at
most 4N to each entry of the integrated Gram matrix. Counting each square
in both the row and the column gives the aggregate error 4N².
-/

noncomputable section
namespace VariationBI

private def gramEntry (b : ℕ → ℝ) (n m : ℕ) (t : ℝ) : ℂ :=
  ((b n * b m : ℝ) : ℂ) * (wave n t * star (wave m t))

private theorem gram_expand (b : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) :
    ((‖∑ n ∈ s, (b n : ℂ) * wave n t‖^2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, gramEntry b n m t := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [gramEntry, Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

private theorem gram_le (b : ℕ → ℝ) (N : ℕ) (T : ℝ) (hT : 0 < T)
    (n m : ℕ) (hn : n ∈ Finset.Icc 1 N) (hm : m ∈ Finset.Icc 1 N) :
    (∫ t in (0 : ℝ)..T, gramEntry b n m t).re ≤
      (if n = m then T * (b n)^2 else 0) + 2 * (N : ℝ) * ((b n)^2 + (b m)^2) := by
  unfold gramEntry
  rw [intervalIntegral.integral_const_mul]
  by_cases h : n = m
  · subst m
    simp only [wave_mul_star_self, ↓reduceIte]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simp [intervalIntegral.integral_const, Complex.real_smul]
    exact le_of_eq (by ring)
  simp only [h, ↓reduceIte, zero_add]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcross := wave_cross n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1 h T hT
  have hle : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  calc
    _ ≤ |b n * b m| * (4 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hcross.trans (by gcongr)) (abs_nonneg _)
    _ = 2 * (N : ℝ) * (2 * |b n * b m|) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_mul]
      nlinarith only [sq_nonneg (|b n| - |b m|), sq_abs (b n), sq_abs (b m)]

private theorem gram_total (b : ℕ → ℝ) (N : ℕ) (T : ℝ) (hbig : 4 * (N : ℝ)^2 ≤ T) :
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      ((if n = m then T * (b n)^2 else 0) + 2 * (N : ℝ) * ((b n)^2 + (b m)^2))) ≤
      2 * T * ∑ n ∈ Finset.Icc 1 N, (b n)^2 := by
  let S := Finset.Icc 1 N
  have hcard : S.card = N := by simp [S, Nat.card_Icc]
  have hdiag (n : ℕ) (hn : n ∈ S) :
      (∑ m ∈ S, if n = m then T * (b n)^2 else 0) = T * (b n)^2 :=
    Finset.sum_ite_eq_of_mem S n (fun _ => T * (b n)^2) hn
  rw [Finset.sum_congr rfl (fun n (hn : n ∈ S) => by
    rw [Finset.sum_add_distrib, hdiag n hn, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard])]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
  have hnonneg : 0 ≤ ∑ n ∈ S, (b n)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right hbig hnonneg]

theorem gramBI (b : ℕ → ℝ) (N : ℕ) (T : ℝ) (hT : 0 < T) (hbig : 4 * (N : ℝ)^2 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * wave n t‖^2) ≤
      2 * T * ∑ n ∈ Finset.Icc 1 N, (b n)^2 := by
  let S := Finset.Icc 1 N
  have hc (n m : ℕ) : Continuous (gramEntry b n m) := by
    unfold gramEntry wave
    fun_prop
  have hs (n : ℕ) : Continuous (fun t => ∑ m ∈ S, gramEntry b n m t) :=
    continuous_finsetSum _ fun m _ => hc n m
  have hEq : ((∫ t in (0 : ℝ)..T, ‖∑ n ∈ S, (b n : ℂ) * wave n t‖^2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, ∫ t in (0 : ℝ)..T, gramEntry b n m t := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [gram_expand]
    rw [intervalIntegral.integral_finsetSum (s := S) (f := fun n t => ∑ m ∈ S, gramEntry b n m t)
      (fun n _ => (hs n).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact intervalIntegral.integral_finsetSum (s := S) (f := gramEntry b n)
      (fun m _ => (hc n m).intervalIntegrable _ _)
  have he := congrArg Complex.re hEq
  simp only [Complex.ofReal_re, Complex.re_sum] at he
  refine he.le.trans (le_trans ?_ (gram_total b N T hbig))
  exact Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => gram_le b N T hT n m hn hm

end VariationBI
end
