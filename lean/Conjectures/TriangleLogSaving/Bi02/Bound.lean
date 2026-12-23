import Conjectures.TriangleLogSaving.Bi02.Gram
import Conjectures.TriangleLogSaving.Bi02.Mean
import Conjectures.TriangleLogSaving.Bi02.Gap

/-! Combining the two vertical lines and the finite mean-square estimate. -/

noncomputable section
namespace VariationBI
open scoped Classical

private lemma height_power (x ε : ℝ) (hx : 1 ≤ x) (he : 0 < ε) :
    height (x^6) ≤ (2 + 6/ε) * x^ε := by
  have hp : 0 < x := by linarith
  have one : 1 ≤ x^6 := one_le_pow₀ hx
  have hlog : Real.log (1 + x^6) ≤ Real.log (2 * x^6) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hle := Real.log_le_rpow_div hp.le he
  have hxp := Real.one_le_rpow hx he.le
  unfold height
  rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
  push_cast at hlog
  linarith only [h2, hle, hxp, hlog]

private lemma absorb_height (x σ K : ℝ) (hx : 1 ≤ x) (hs : σ < 1/4) :
    6 * (x^σ)^2 * (K * height (x^6))^2 ≤
      (6 * K^2 * (2 + 6/(1/4-σ))^2) * Real.sqrt x := by
  let ε := 1/4-σ
  have hp : 0 < x := by linarith
  have he : 0 < ε := sub_pos.mpr hs
  have ht : 0 ≤ height (x^6) := zero_le_one.trans (height_ge_one (by positivity))
  have hid : (x^σ)^2 * (x^ε)^2 = Real.sqrt x := by
    rw [← mul_pow, ← Real.rpow_add hp, sq, ← Real.rpow_add hp, Real.sqrt_eq_rpow]
    congr 1
    unfold ε
    ring
  calc
    _ ≤ 6 * (x^σ)^2 * (K^2 * ((2 + 6/ε) * x^ε)^2) := by
      rw [mul_pow K]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht (height_power x ε hx he) _) (sq_nonneg K)) (by positivity)
    _ = _ := by rw [← hid]; unfold ε; ring

private lemma long_interval (x : ℝ) (hx : 2 ≤ x) : 4 * x^2 ≤ x^6 := by
  have h : 4 ≤ x^4 := by
    have h2 : 4 ≤ x^2 := by nlinarith
    exact h2.trans (pow_le_pow_right₀ (by linarith) (by decide))
  calc
    _ ≤ x^4 * x^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- A logarithmically bounded continuation below the quarter-line, together
with the separation of the coefficients from zero, suffices. -/
theorem variationBI (P : ℕ → Bool) (D : ℂ → ℂ) (σ K : ℝ)
    (hs : 0 < σ) (hs' : σ < 1/4) (hK : 0 < K)
    (hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → DifferentiableAt ℂ D s)
    (hbound : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → ‖D s‖ ≤ K * height |s.im|)
    (hsum : LSeriesSummable (fun n => (delta P n : ℂ)) 4)
    (heq : ∀ s : ℂ, s.re = 4 → D s = LSeries (fun n => (delta P n : ℂ)) s) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, |delta P n|) ≤ B * Real.sqrt N := by
  obtain ⟨R,hR,hrec⟩ := recoverBI (delta P) D hsum heq
  let A := 8*K + R
  have ha : 0 < A := by unfold A; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < 1/4-σ := sub_pos.mpr hs'
  refine ⟨(6 * A^2 * (2 + 6/(1/4-σ))^2) / Real.log 2, by positivity, ?_⟩
  intro N hN
  let T := (N:ℝ)^6
  let M := A * height T
  have ht : 0 < T := by unfold T; positivity
  have hL := height_ge_one ht.le
  have hL0 : 0 < height T := by linarith
  have hss : σ ≤ 4 := by linarith
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hg := long_interval N (by exact_mod_cast hN)
  have hc : Continuous (fun t => D (vert σ t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h := hd (vert σ t) (by simp) (by simpa)
    exact h.continuousAt.comp (f := vert σ) (by unfold vert; fun_prop)
  have hb (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) T) : ‖D (vert σ t)‖ ≤ M := by
    have hh := hbound (vert σ t) (by simp) (by simpa)
    rw [vert_im, abs_of_nonneg h.1] at hh
    exact hh.trans (mul_le_mul (by unfold A; linarith) (height_mono h.1 h.2)
      (zero_le_one.trans (height_ge_one h.1)) ha.le)
  have herr (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖moment D σ n T - (T:ℂ) * (delta P n:ℂ)‖ ≤ M * (N:ℝ)^5 := by
    obtain ⟨hn,hnN⟩ := Finset.mem_Icc.mp hn
    have hn' : (n:ℝ) ≤ N := by exact_mod_cast hnN
    have h4 : (n:ℝ)^4 ≤ (N:ℝ)^5 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 4).trans (pow_le_pow_right₀ hn1 (by decide))
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 5
    calc
      _ ≤ ‖moment D σ n T - moment D 4 n T‖ +
          ‖moment D 4 n T - (T:ℂ) * (delta P n:ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 8 * K * height T * (n:ℝ)^4 + R * (n:ℝ)^5 := by
        have hr : ‖moment D 4 n T - (T:ℂ) * (delta P n:ℂ)‖ ≤ R * (n:ℝ)^5 := hrec n hn T ht
        linarith only [shiftBI D σ K hs hss hK hd hbound n hn T ht, hr]
      _ ≤ 8 * K * height T * (N:ℝ)^5 + R * height T * (N:ℝ)^5 := by
        have h1 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8*K*height T)
        have h2 := mul_le_mul (le_mul_of_one_le_right hR.le hL) h5 (by positivity) (by positivity)
        linarith only [h1, h2]
      _ = _ := by unfold M A; ring
  have hsq := meanBI (delta P) N D σ T M (by omega) hs rfl hc hb
    (fun b => gramBI b N T ht hg) herr
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm _ (Real.log 2)]
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, Real.log 2 * |delta P n| := Finset.mul_sum ..
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (delta P n)^2 := Finset.sum_le_sum fun n _ => gapBI P n
    _ ≤ _ := hsq.trans (absorb_height N σ A hn1 hs')

end VariationBI
end
