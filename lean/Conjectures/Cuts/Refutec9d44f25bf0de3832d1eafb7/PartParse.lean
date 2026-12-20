import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

open scoped ComplexConjugate

private lemma ph_eq_one (t : ℝ) : ph t = 1 ↔ ∃ k : ℤ, t = k := by
  have h : ph t = Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold ph
    push_cast
    congr 1
    ring
  rw [h, Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  rw [mul_left_inj' Complex.two_pi_I_ne_zero]
  norm_cast

private lemma ph_pow (t : ℝ) (r : ℕ) : ph t ^ r = ph (r * t) := by
  unfold ph
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma ph_mul_conj (x y : ℝ) : ph x * conj (ph y) = ph (x - y) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

private lemma orthogonality {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (∑ r ∈ range N, ph (a * freq N r) * conj (ph (b * freq N r))) =
      if a = b then (N : ℂ) else 0 := by
  let t := ((a : ℝ) - b) / N
  have hterm (r : ℕ) :
      ph (a * freq N r) * conj (ph (b * freq N r)) = ph t ^ r := by
    rw [ph_mul_conj, ph_pow]
    unfold freq t
    congr 1
    ring
  simp_rw [hterm]
  by_cases hab : a = b
  · subst b
    simp [t, ph]
  simp only [hab, ↓reduceIte]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hroot : ph t ^ N = 1 := by
    rw [ph_pow, ph_eq_one]
    refine ⟨(a : ℤ) - b, ?_⟩
    unfold t
    rw [mul_div_cancel₀ _ hN]
    push_cast
    rfl
  have hne : ph t ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := (ph_eq_one t).mp h
    have heq : (a : ℤ) - b = k * N := by
      exact_mod_cast (div_eq_iff hN).mp hk
    have hd : (N : ℤ) ∣ (a : ℤ) - b := ⟨k, heq.trans (mul_comm _ _)⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := Int.le_of_dvd (by omega : 0 < -((a : ℤ) - b)) (dvd_neg.mpr hd)
      omega
    · have := Int.le_of_dvd (by omega : 0 < (a : ℤ) - b) hd
      omega
  rw [geom_sum_eq hne, hroot, sub_self, zero_div]

private lemma parse_range (N : ℕ) (w : ℕ → ℝ) :
    (∑ r ∈ range N, ‖∑ a ∈ range N, (w a : ℂ) * ph (a * freq N r)‖ ^ 2) =
      (N : ℝ) * ∑ a ∈ range N, (w a) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  calc
    _ = ∑ b ∈ range N, if a = b then (w a : ℂ) * w b * N else 0 := by
      refine sum_congr rfl fun b hb => ?_
      simp only [map_mul, Complex.conj_ofReal, mul_mul_mul_comm (w a : ℂ) _ (w b : ℂ) _]
      rw [← mul_sum, orthogonality (mem_range.mp ha) (mem_range.mp hb), mul_ite, mul_zero]
    _ = _ := by
      rw [sum_ite_eq, sq, mul_comm ((w a : ℂ) * w a)]
      simp only [ha, ↓reduceIte]

theorem parse : parseGoal := by
  intro ι S n z N hn
  let w (a : ℕ) := ∑ i ∈ S.filter (fun j => n j = a), z i
  have hmap : ∀ i ∈ S, n i ∈ range N := fun i hi => mem_range.mpr (hn i hi)
  have hgroup (r : ℕ) :
      (∑ i ∈ S, (z i : ℂ) * ph (n i * freq N r)) =
        ∑ a ∈ range N, (w a : ℂ) * ph (a * freq N r) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun a _ => ?_
    unfold w
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  simp_rw [hgroup]
  exact parse_range N w

end Mx
