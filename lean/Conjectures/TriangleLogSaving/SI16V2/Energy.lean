import Conjectures.TriangleLogSaving.SI16V2.Fourier

namespace Sixteen
open Finset MeasureTheory Real
open scoped ComplexConjugate
noncomputable section

variable {w : ℝ → ℝ} {H X d : ℝ} {K : ℕ} {a : ℕ → ℂ}

def cap (w : ℝ → ℝ) (d : ℝ) := 100*mass w + 2*(16*cost w/d)*zetaTwo

lemma Window.cap_pos (hw : Window w) (hd : 0 < d) : 0 < cap w d := by
  have := hw.mp
  have := cost_nn w
  have := zetaTwo_nn
  unfold cap
  positivity

lemma entry_diag (w : ℝ → ℝ) (u : ℝ) (hH : 0 < H) (j : ℕ) :
    entry w u H j j = ((H * mass w : ℝ):ℂ) := by
  rw [entry_eq,← scaled w u hH]
  unfold T tone E mass
  simp only [sub_self,mul_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  exact integral_ofReal

lemma Window.row (hw : Window w) (u : ℝ) (hH : 0 < H) (j : ℕ) (hj : j ∈ Icc 1 K) :
    ∑ m ∈ Icc 1 K, ‖entry w u H j m‖ ≤
      H * mass w + 2*(cost w*(K:ℝ)^2/H)*zetaTwo := by
  let R := (Icc 1 K).erase j
  let f := fun m => ‖entry w u H j m‖
  let A := cost w*(K:ℝ)^2/H
  have hc := cost_nn w
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have left : ∑ m ∈ R with m < j, f m ≤ A*zetaTwo := by
    apply row_half _ (fun m => j-m) _ _ ha
    · intro m hm n hn e
      have := (mem_filter.mp hm).2
      have := (mem_filter.mp hn).2
      dsimp only at e
      omega
    · intro m hm
      obtain ⟨hm',hmj⟩ := mem_filter.mp hm
      have hl := (mem_Icc.mp (mem_erase.mp hm').2).1
      exact hw.entry_bd u hH (by omega : 0 < j-m)
        ((log_sep hl hmj hj₂).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
  have right : ∑ m ∈ R with ¬ m < j, f m ≤ A*zetaTwo := by
    apply row_half _ (fun m => m-j) _ _ ha
    · intro m hm n hn e
      have := (mem_filter.mp hm).2
      have := (mem_filter.mp hn).2
      dsimp only at e
      omega
    · intro m hm
      obtain ⟨hm',hn⟩ := mem_filter.mp hm
      obtain ⟨hne,hk⟩ := mem_erase.mp hm'
      have hh : j < m := by omega
      apply hw.entry_bd u hH (by omega : 0 < m-j)
      rw [abs_sub_comm]
      exact (log_sep hj₁ hh (mem_Icc.mp hk).2).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
        (by positivity))
  have bd := add_le_add left right
  rw [sum_filter_add_sum_filter_not] at bd
  rw [← sum_erase_add _ _ hj, entry_diag w u hH, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos hH hw.mp)]
  change (∑ m ∈ R, f m) + H*mass w ≤ H*mass w + 2*A*zetaTwo
  linarith

lemma sum_weights (K : ℕ) : (∑ n ∈ Icc 1 K, 1/(n:ℝ)) ≤ 1+log K := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log K

lemma Window.energy_bd (hw : Window w) (ha : UnitCM a) (u : ℝ) (hH : 0 < H)
    (hk : (K:ℝ) = 4*X) (hx : 0 < X) (hd : 0 < d) (hl : d*X ≤ H) (hu : H ≤ 100*X) :
    energy (W w u H) (F K a) ≤ cap w d * X * (1+log K) := by
  let p := fun n => a n / (√n:ℂ)
  let G := fun y => ∑ n ∈ Icc 1 K, conj (p n)*b n y
  have hc := hw.cont u H
  have hs := hw.compact u hH
  have hb : cost w*(K:ℝ)^2/H ≤ (16*cost w/d)*X := by
    rw [hk,div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_left (by have := cost_nn w; positivity)
      (by positivity : 0 < d*X) hl).trans_eq ?_
    field_simp
    ring
  have hrow (j) (hj : j ∈ Icc 1 K) : ∑ m ∈ Icc 1 K,
      ‖T (W w u H) (fun y => b j y * conj (b m y))‖ ≤ cap w d * X := by
    apply (hw.row u hH j hj).trans
    unfold cap
    linarith only [mul_le_mul_of_nonneg_right hu hw.mp.le,
      mul_le_mul_of_nonneg_right hb zetaTwo_nn]
  have h := gram hc hs (Icc 1 K) p _ hrow
  have hG (y) : G y = conj (F K a y) := by
    unfold G F
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold p b
    simp only [map_div₀,map_mul,ec,neg_mul,neg_neg,mul_comm (log n)]

    ring
  have heq : T (W w u H) (fun y => G y * conj (G y)) = (energy (W w u H) (F K a) : ℂ) := by
    unfold T energy
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hG,starRingEnd_self_apply,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
  have hp (n : ℕ) (hn : n ∈ Icc 1 K) : ‖p n‖^2 = 1/(n:ℝ) := by
    unfold p
    rw [norm_div,ha.unit n (mem_Icc.mp hn).1,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _)]
  change (T (W w u H) (fun y => G y * conj (G y))).re ≤ _ at h
  rw [heq,Complex.ofReal_re,sum_congr rfl hp] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_weights K) (mul_pos (hw.cap_pos hd) hx).le)

lemma Window.first_off (hw : Window w) (ha : UnitCM a) (u : ℝ) (hH : 0 < H)
    (hk : (K:ℝ) = 4*X) (hx : 0 < X) (hd : 0 < d) (hl : d*X ≤ H) :
    ‖∑ n ∈ (Icc 1 K).erase 1, a n * entry w u H 1 n / (√n:ℂ)‖ ≤ 16*cost w/d := by
  have hc := cost_nn w
  have bound (n) (hn : n ∈ (Icc 1 K).erase 1) :
      ‖a n * entry w u H 1 n / (√n:ℂ)‖ ≤ 4*cost w/H := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hn
    have hn' := (mem_Icc.mp hm).1
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hn2 : 1/2 ≤ log n := by
      refine le_trans ?_ (log_le_log (by norm_num) h2)
      have hv := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
      rw [log_inv] at hv
      linarith
    rw [norm_div,norm_mul,ha.unit _ hn',one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),entry_eq,Nat.cast_one,log_one]
    refine (div_le_self (norm_nonneg _) (one_le_sqrt.mpr (by linarith))).trans ?_
    rw [le_div_iff₀ hH]
    have hs : 1 ≤ 4*(0-log n)^2 := by nlinarith [sq_nonneg (log n - 1/2)]
    linarith only [hw.decay u (0-log n) hH,mul_le_mul_of_nonneg_right hs
      (mul_nonneg (norm_nonneg (T (W w u H) (tone (0-log n)))) hH.le)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul]
  have hcard : (((Icc 1 K).erase 1).card:ℝ) ≤ K := by
    exact_mod_cast (show ((Icc 1 K).erase 1).card ≤ K from card_erase_le.trans (by rw [Nat.card_Icc]; omega))
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4*cost w/H)).trans ?_
  rw [hk,← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < d*X) hl).trans_eq ?_
  field_simp
  ring

end
end Sixteen
