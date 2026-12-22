import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- Correct
/-! Remove a possible principal term from a logarithmic derivative. -/
namespace ShiftFactor.Coeff
open Finset
noncomputable section

def transform (s : ℕ → ℂ) (g : ℂ) : ℕ → ℂ
  | 0 => s 0
  | n+1 => s (n+1) + g * transform s g n

def Recurrence (s a : ℕ → ℂ) :=
  ∀ n : ℕ, ∑ i ∈ Icc 1 n, a i * s (n-i) = n * s n

lemma extend (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Icc 1 (n+1), f i = f (n+1) + ∑ i ∈ Icc 1 n, f i := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i; simp only [mem_Icc,mem_insert];omega
  rw [he,sum_insert (by simp)]

lemma step (s a : ℕ → ℂ) (g : ℂ) (n : ℕ) :
    ∑ i ∈ Icc 1 (n+1), (a i + g^i) * transform s g (n+1-i) =
    (∑ i ∈ Icc 1 (n+1), a i * s (n+1-i)) +
      g * (∑ i ∈ Icc 1 n, (a i + g^i) * transform s g (n-i)) +
      ∑ i ∈ Icc 1 (n+1), g^i*s (n+1-i) := by
  rw [extend,extend (fun i => a i * s (n+1-i)),extend (fun i => g^i*s (n+1-i))]
  rw [Nat.sub_self,transform,mul_sum]
  have he : (∑ i ∈ Icc 1 n, (a i + g^i)*transform s g (n+1-i)) =
      ∑ i ∈ Icc 1 n, (a i * s (n+1-i) + g*((a i + g^i)*transform s g (n-i)) + g^i*s (n+1-i)) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_Icc.mp hi).2
    rw [show n+1-i = n-i+1 by omega,transform]
    ring
  rw [he,sum_add_distrib,sum_add_distrib]
  ring

lemma geometric (s : ℕ → ℂ) (g : ℂ) (n : ℕ) :
    ∑ i ∈ Icc 1 (n+1), g^i*s (n+1-i) = g*transform s g n := by
  induction n with
  | zero => simp [transform]
  | succ n ih =>
    have he : Icc 1 (n+1+1) = insert 1 (Icc 2 (n+1+1)) := by
      ext i; simp only [mem_Icc,mem_insert];omega
    have hshift : ∑ i ∈ Icc 2 (n+1+1), g^i*s (n+1+1-i) =
        ∑ i ∈ Icc 1 (n+1), g*(g^i*s (n+1-i)) := by
      symm
      refine sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_Icc] <;> intros
      all_goals first | omega | (rw [pow_succ,Nat.add_sub_add_right];ring)
    rw [he,sum_insert (by simp),hshift,←mul_sum,ih,transform]
    simp [mul_add]

lemma Recurrence.correct {s a : ℕ → ℂ} (h : Recurrence s a) (g : ℂ) :
    Recurrence (transform s g) (fun i => a i + g^i) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,ih,h,geometric,transform,Nat.cast_succ]
    ring

lemma trivial {s : ℕ → ℂ} {g : ℂ} {q : ℝ} (hq : 1 ≤ q) (hg : ‖g‖ ≤ q)
    (hs : ∀ n, ‖s n‖ ≤ q^n) (n : ℕ) : ‖transform s g n‖ ≤ (2*q)^n := by
  induction n with
  | zero => simpa only [transform,pow_zero] using hs 0
  | succ n ih =>
    rw [transform]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hs _) (mul_le_mul hg ih (norm_nonneg _) (by linarith))).trans ?_
    rw [pow_succ,pow_succ]
    have h1 : q^n ≤ (2*q)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
    linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ q)]

end
end ShiftFactor.Coeff

-- Majorant
namespace ShiftFactor.Coeff
open Finset Filter Topology
noncomputable section

lemma decay_sum {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∑ i ∈ Icc 1 n, ((1-r)*r^i) ≤ 1 := by
  have he : ∑ i ∈ Icc 1 n, ((1-r)*r^i) = r-r^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
        ext i; simp only [mem_Icc,mem_insert];omega
      rw [h,sum_insert (by simp),ih,pow_succ r (n+1)]
      ring
  by_cases h : r ≤ 1
  · rw [he]
    exact (sub_le_self _ (by positivity)).trans h
  exact (sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_of_not_ge h)) (by positivity)).trans zero_le_one

lemma compare {s a : ℕ → ℂ} (hs : Recurrence s a) {B D E r : ℝ}
    (hb : 1 ≤ B) (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ r)
    (hsmall : ∀ j : ℕ, j ≤ D → ‖s j‖ ≤ E)
    (ha : ∀ i : ℕ, 1 ≤ i → ‖a i‖ ≤ D * ((1-r)*r^i) * B^i) (j : ℕ) :
    ‖s j‖ ≤ E * B^j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : (j:ℝ) ≤ D
    · exact (hsmall j hj).trans (le_mul_of_one_le_right he (one_le_pow₀ hb))
    have hJ := lt_of_not_ge hj
    apply le_of_mul_le_mul_left _ (hd.trans_lt hJ)
    rw [←Complex.norm_natCast j]
    rw [←norm_mul,←hs j,Complex.norm_natCast]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Icc 1 j, D * ((1-r)*r^i) * B^i * (E * B^(j-i)) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi',hij⟩ := mem_Icc.mp hi
        rw [norm_mul]
        exact mul_le_mul (ha i hi') (ih (j-i) (by omega)) (norm_nonneg _)
          ((norm_nonneg _).trans (ha i hi'))
      _ = (D*(E*B^j)) * ∑ i ∈ Icc 1 j, (1-r)*r^i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hpow : B^i * B^(j-i) = B^j := by rw [←pow_add,Nat.add_sub_of_le (mem_Icc.mp hi).2]
        calc
          _ = (D*(E*(B^i*B^(j-i)))) * ((1-r)*r^i) := by ring
          _ = _ := by rw [hpow]
      _ ≤ D*(E*B^j) := mul_le_of_le_one_right (by positivity) (decay_sum hr j)
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ.le (by positivity)

end
end ShiftFactor.Coeff

-- Cutoff
namespace ShiftFactor.Coeff
open Filter Topology
noncomputable section

lemma cap {q U C T u : ℝ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hc : 0 < C) (ht : 1 < T) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      min (2*q^i) (C*n*(i:ℝ)^2*U^i) ≤ u*n*(U*T)^i := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 ht).eventually
      (gt_mem_nhds (div_pos hu hc)))
  have ht' := zero_lt_one.trans ht
  have hp : 1 ≤ U*T := one_le_mul_of_one_le_of_one_le hU ht.le
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*q^J/u))] with n hn i
  by_cases h : J ≤ i
  · have hh := hJ i h
    change (i:ℝ)^2/T^i < u/C at hh
    rw [div_lt_div_iff₀ (by positivity) hc] at hh
    refine (min_le_right _ _).trans ?_
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hh.le
      (by positivity : 0 ≤ (n:ℝ)*U^i)]
  · change 2*q^J/u ≤ (n:ℝ) at hn
    rw [div_le_iff₀ hu,mul_comm (n:ℝ)] at hn
    exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (le_of_not_ge h))
        (by norm_num : (0:ℝ) ≤ 2)).trans (hn.trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))))

lemma cap' {q U C T δ : ℝ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hc : 0 < C) (ht : 1 < T) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      min (2*q^i) (C*n*(i:ℝ)^2*U^i) ≤
        δ*n*((1-T⁻¹)*(T⁻¹)^i)*(U*T^2)^i := by
  have h : 0 < 1-T⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  filter_upwards [cap hq hU hc ht (mul_pos hd h)] with n hn i
  have he : T⁻¹ * (U*T^2) = U*T := by field_simp
  refine (hn i).trans_eq ?_
  rw [←he,mul_pow]
  ring

end
end ShiftFactor.Coeff

-- Coefficients
namespace ShiftFactor.Coeff
open Filter Topology
noncomputable section

lemma remove {s : ℕ → ℂ} {g : ℂ} {q E B : ℝ} (hq : 0 ≤ q)
    (hg : ‖g‖ ≤ q) (he : 0 ≤ E) (hb : 1 ≤ B)
    (h : ∀ j, ‖transform s g j‖ ≤ E * B^j) (j : ℕ) :
    ‖s j‖ ≤ (1+q)*E * B^j := by
  rw [mul_assoc,add_mul,one_mul]
  cases j with
  | zero =>
    exact (show ‖s 0‖ ≤ E * B^0 from h 0).trans (le_add_of_nonneg_right (by positivity))
  | succ j =>
    have hd : s (j+1) = transform s g (j+1) - g * transform s g j := by
      rw [transform,add_sub_cancel_right]
    rw [hd]
    refine (norm_sub_le _ _).trans (add_le_add (h _) ?_)
    rw [norm_mul]
    exact mul_le_mul hg ((h j).trans (by gcongr; omega)) (norm_nonneg _) hq

lemma seed {q T : ℝ} (hq : 1 ≤ q) (ht : 1 < T) {n j : ℕ}
    (hj : (j:ℝ) ≤ (Real.log T / Real.log (2*q))*n) : (2*q)^j ≤ T^n := by
  have hl : 0 < Real.log (2*q) := Real.log_pos (by linarith)
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm (Real.log T)] at hj
  exact hj

def Bounds (q U C : ℝ) (n : ℕ) (s a : ℕ → ℂ) (g : ℂ) :=
  Recurrence s a ∧ ‖g‖ ≤ q ∧ (∀ i, ‖s i‖ ≤ q^i) ∧
    ∀ i : ℕ, 1 ≤ i → ‖a i + g^i‖ ≤ min (2*q^i) (C*n*(i:ℝ)^2*U^i)

theorem eventual {q U C T : ℝ} (hq : 1 ≤ q) (hU : 1 ≤ U) (hc : 0 < C) (ht : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ (s a : ℕ → ℂ) (g : ℂ), Bounds q U C n s a g →
      ∀ j : ℕ, ‖s j‖ ≤ (1+q)*T^n * (U*T^2)^j := by
  have hd : 0 < Real.log T / Real.log (2*q) :=
    div_pos (Real.log_pos ht) (Real.log_pos (by linarith))
  have hB : 1 ≤ U*T^2 := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ ht.le)
  filter_upwards [cap' hq hU hc ht hd] with n hn s a g h
  obtain ⟨hs,hg,h0,h1⟩ := h
  apply remove (by positivity) hg (by positivity) hB
  refine compare (r:=T⁻¹) (D:=(Real.log T / Real.log (2*q))*n)
    (hs.correct g) hB (by positivity) (by positivity) (by positivity) ?_ ?_
  · exact fun j hj => (trivial hq hg h0 j).trans (seed hq ht hj)
  · exact fun i hi => (h1 i hi).trans (hn i)

end
end ShiftFactor.Coeff
