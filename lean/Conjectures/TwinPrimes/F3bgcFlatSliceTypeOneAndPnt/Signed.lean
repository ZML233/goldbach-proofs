import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Lines

/-
SPDX-License-Identifier: Apache-2.0
Summation of the line estimates over lattice cosets and moduli.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree
open FlatThree.Frame

variable {n k D H r : ℕ} {p : Pt} {b d : R}

def lineAvg (t : Bool) (H : ℕ) (f : FlatThree.Frame) (p : Pt) : ℝ :=
  (∑ a ∈ V H, wt t (G (move f p a))) / (3:ℝ)^H

theorem lineAvg_le (t : Bool) (H : ℕ) (f : FlatThree.Frame) (p : Pt) :
    |lineAvg t H f p| ≤ 1 := by
  rw [lineAvg,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^H),
    div_le_iff₀ (by positivity),one_mul]
  exact (abs_sum_card _ _ (fun _ _ => weight_le _ _)).trans (by rw [vCard]; push_cast; exact le_rfl)

theorem move_mem (hl : Level n D r k H) (hd : d ∈ M D) (hp : p ∈ sol n d b)
    {a : R} (ha : a ∈ V H) : move (pick d) p a ∈ sol n d b := by
  refine sol_move hp (short_of_mem hd).1 ha ?_
  change (pick d).α + H ≤ n/3
  have := ht_short hd
  have := hl.room
  omega

theorem lineAvg_sum (hl : Level n D r k H) (hd : d ∈ M D) (b : R) (t : Bool) :
    ∑ p ∈ sol n d b, lineAvg t H (pick d) p = ∑ p ∈ sol n d b, wt t (G p) := by
  let s := sol n d b
  have h (a : R) (ha : a ∈ V H) :
      ∑ p ∈ s, wt t (G (move (pick d) p a)) = ∑ p ∈ s, wt t (G p) :=
    sum_translate s (fun p => wt t (G p)) (scale a (pick d).w)
      (fun _ hp => move_mem hl hd hp ha)
  unfold lineAvg
  rw [← sum_div,sum_comm,sum_congr rfl h,sum_const,nsmul_eq_mul,vCard]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

theorem clear_line (ho : ok n) (hl : Level n D r k H) (hd : d ∈ M D) (hr : Regular D k d)
    (hp : p ∈ sol n d b) (he : ¬removed n D H k (pick d) p)
    (ht : ¬struck n D H k d p) : ClearLine n D H k (pick d) p := by
  have hh : (pick d).y p ∉ V (n/3 + D/2 - 200*k) := fun h => he (.inl h)
  have hy : (pick d).y p ≠ 0 := fun h => hh (vIff.mpr (.inl h))
  refine ⟨⟨hy,fun h => he (.inr (.inl h)),?_⟩,hr.1,?_,?_,fun h => he (.inr (.inr h)),
    fun h => ht ⟨hr.1,hy,h⟩⟩
  · exact fun a ha => (G_box ho).mpr (sol_mem.mp (move_mem hl hd hp ha)).1
  · have hh' := le_of_not_gt (fun h => hh (vIff.mpr (.inr h)))
    omega
  · refine (area_degree _ _).trans ?_
    have := box_ht (sol_mem.mp hp).1
    have := ht_short hd
    have := (pick d).ag
    omega

theorem lineAvg_point (ho : ok n) (hl : Level n D r k H) (hd : d ∈ M D) (hr : Regular D k d)
    (hp : p ∈ sol n d b) (t : Bool) :
    (3:ℝ)^(17*k) * |lineAvg t H (pick d) p| ≤ 1 +
      (if removed n D H k (pick d) p then (3:ℝ)^(17*k) else 0) +
      (if struck n D H k d p then (3:ℝ)^(17*k) else 0) := by
  have h : (3:ℝ)^(17*k) * |lineAvg t H (pick d) p| ≤ (3:ℝ)^(17*k) :=
    mul_le_of_le_one_right (by positivity) (lineAvg_le _ _ _ _)
  split_ifs with he ht ht
  · linarith [show (0:ℝ) ≤ 3^(17*k) by positivity]
  · linarith
  · linarith
  rw [add_zero,add_zero,lineAvg,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^H),
    ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have hclear := clear_line ho hl hd hr hp he ht
  refine (mul_le_mul_of_nonneg_left (hclear.weights hl.small hl.len
    (by have := hl.slack; omega) t) (by positivity)).trans ?_
  rw [← pow_add]
  exact rPow (by have := hl.len; omega)

theorem regular_sum (ho : ok n) (hl : Level n D r k H) (hd : d ∈ M D)
    (hr : Regular D k d) (b : R) (t : Bool) :
    (3:ℝ)^(17*k) * |∑ p ∈ sol n d b, wt t (G p)| ≤ 2*((sol n d b).card : ℝ) +
      ((sol n d b).filter (struck n D H k d)).card * (3:ℝ)^(17*k) := by
  rw [← lineAvg_sum hl hd b t]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => lineAvg_point ho hl hd hr hp t)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have he : (((sol n d b).filter (removed n D H k (pick d))).card : ℝ) * (3:ℝ)^(17*k) ≤
      ((sol n d b).card : ℝ) := by exact_mod_cast removed_card hl hd hr b
  linarith

theorem one_mod_sum (ho : ok n) (hl : Level n D r k H) (hd : d ∈ M D) (b : R) (t : Bool) :
    (3:ℝ)^(17*k) * |∑ G ∈ residue (flat n) d b, wt t G| ≤
      2*((sol n d b).card : ℝ) +
      ((sol n d b).filter (struck n D H k d)).card * (3:ℝ)^(17*k) +
      (if ¬Regular D k d then ((sol n d b).card : ℝ) else 0) * (3:ℝ)^(17*k) := by
  rw [residue,sol_image ho,sum_image G_inj.injOn]
  by_cases hr : Regular D k d
  · rw [ite_eq_right (not_not.mpr hr),zero_mul,add_zero]
    exact regular_sum ho hl hd hr b t
  rw [ite_eq_left hr,mul_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sum_card _ _ (fun _ _ => weight_le _ _))
    (by positivity)).trans ?_
  exact le_add_of_nonneg_left (by positivity)

theorem signed (ho : ok n) (hl : Level n D r k H) (b : R → R) (t : Bool) :
    ∑ d ∈ M D, |∑ G ∈ residue (flat n) d (b d), wt t G| ≤ (3:ℝ)^(size n-8*k) := by
  have hg := hl.slack
  have hs := hl.small
  have hc : (∑ d ∈ M D, ((sol n d (b d)).card : ℝ)) ≤ (3:ℝ)^(size n+4*k) := by
    exact_mod_cast points_all hs (D := D) (by omega) b
  have hb : (∑ d ∈ (M D).filter (fun d => ¬Regular D k d), ((sol n d (b d)).card : ℝ)) ≤
      (3:ℝ)^(size n-10*k) := by exact_mod_cast points_bad hs (D := D) (by omega) b
  have ht : (∑ d ∈ M D, (((sol n d (b d)).filter (struck n D H k d)).card : ℝ)) ≤
      (3:ℝ)^(size n-10*k) := by exact_mod_cast struck_count hl b
  apply (mul_le_mul_iff_right₀ (show 0 < (3:ℝ)^(17*k) by positivity)).mp
  rw [mul_sum,← pow_add]
  refine (sum_le_sum (fun d hd => one_mod_sum ho hl hd (b d) t)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,← sum_filter]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
    (mul_le_mul_of_nonneg_right ht (by positivity)))
    (mul_le_mul_of_nonneg_right hb (by positivity))).trans ?_
  rw [← pow_add]
  have := hs.big
  have := size_low n
  have h₁ := rPow (show size n+4*k ≤ size n-10*k+17*k by omega)
  have h₂ := rPow (show size n-10*k+17*k+2 ≤ 17*k+(size n-8*k) by omega)
  rw [pow_add _ _ 2] at h₂
  linarith [show (0:ℝ) ≤ 3^(size n+4*k) by positivity]

end FlatThree
