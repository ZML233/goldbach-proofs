import Mathlib

open Finset

namespace Hpz69sStencilAux

noncomputable def stencilPanel (M : ℕ) [NeZero M] (h : ℕ) (t : ZMod M) : ℝ :=
  (if t.val < h then (1 : ℝ) else 0) - (if M ≤ t.val + h then (1 : ℝ) else 0)

private lemma sum_indicator_pos (M h : ℕ) [NeZero M] (hh : h ≤ M) :
    (∑ t : ZMod M, if t.val < h then (1 : ℝ) else 0) = h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  change (∑ t : Fin (m+1), if t.val < h then (1 : ℝ) else 0) = h
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < h then (1 : ℝ) else 0)]
  rw [Finset.sum_boole]
  rw [show {x ∈ Finset.range (m+1) | x < h} = Finset.range h by ext x; simp; omega]
  simp

private lemma sum_indicator_neg (M h : ℕ) [NeZero M] (hh : h ≤ M) :
    (∑ t : ZMod M, if M ≤ t.val + h then (1 : ℝ) else 0) = h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  change (∑ t : Fin (m+1), if m+1 ≤ t.val + h then (1 : ℝ) else 0) = h
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if m+1 ≤ k + h then (1 : ℝ) else 0)]
  rw [Finset.sum_boole]
  rw [show {x ∈ Finset.range (m+1) | m+1 ≤ x + h} = Finset.Ico (m+1-h) (m+1) by
    ext x; simp; omega]
  simp [Nat.card_Ico, hh]

private lemma pos_mul_pos_indicator (M h j : ℕ) [NeZero M] (t : ZMod M) :
    (if t.val < h then (1 : ℝ) else 0) * (if t.val < j then (1 : ℝ) else 0) =
      (if t.val < min h j then (1 : ℝ) else 0) := by
  rcases le_total h j with hlej | hjle
  · rw [min_eq_left hlej]
    by_cases p : t.val < h
    · have pj : t.val < j := by omega
      simp [p, pj]
    · simp [p]
  · rw [min_eq_right hjle]
    by_cases pj : t.val < j
    · have ph : t.val < h := by omega
      simp [ph, pj]
    · by_cases ph : t.val < h
      · simp [ph, pj]
      · simp [ph, pj]

private lemma neg_mul_neg_indicator (M h j : ℕ) [NeZero M] (t : ZMod M) :
    (if M ≤ t.val + h then (1 : ℝ) else 0) * (if M ≤ t.val + j then (1 : ℝ) else 0) =
      (if M ≤ t.val + min h j then (1 : ℝ) else 0) := by
  rcases le_total h j with hlej | hjle
  · rw [min_eq_left hlej]
    by_cases p : M ≤ t.val + h
    · have pj : M ≤ t.val + j := by omega
      simp [p, pj]
    · simp [p]
  · rw [min_eq_right hjle]
    by_cases pj : M ≤ t.val + j
    · have ph : M ≤ t.val + h := by omega
      simp [ph, pj]
    · by_cases ph : M ≤ t.val + h
      · simp [ph, pj]
      · simp [ph, pj]

private lemma pos_mul_neg_indicator (M h j : ℕ) [NeZero M] (t : ZMod M)
    (hh : 2 * h ≤ M) (hj : 2 * j ≤ M) :
    (if t.val < h then (1 : ℝ) else 0) * (if M ≤ t.val + j then (1 : ℝ) else 0) = 0 := by
  by_cases p : t.val < h
  · by_cases q : M ≤ t.val + j
    · exfalso; omega
    · simp [p, q]
  · simp [p]

private lemma neg_mul_pos_indicator (M h j : ℕ) [NeZero M] (t : ZMod M)
    (hh : 2 * h ≤ M) (hj : 2 * j ≤ M) :
    (if M ≤ t.val + h then (1 : ℝ) else 0) * (if t.val < j then (1 : ℝ) else 0) = 0 := by
  by_cases q : M ≤ t.val + h
  · by_cases p : t.val < j
    · exfalso; omega
    · simp [p, q]
  · simp [q]

lemma stencilPanel_mul_eq_min_indicators (M h j : ℕ) [NeZero M] (t : ZMod M)
    (hh : 2 * h ≤ M) (hj : 2 * j ≤ M) :
    stencilPanel M h t * stencilPanel M j t =
      (if t.val < min h j then (1 : ℝ) else 0) +
      (if M ≤ t.val + min h j then (1 : ℝ) else 0) := by
  have hpp := pos_mul_pos_indicator M h j t
  have hqq := neg_mul_neg_indicator M h j t
  have hpq := pos_mul_neg_indicator M h j t hh hj
  have hqp := neg_mul_pos_indicator M h j t hh hj
  unfold stencilPanel
  calc
    ((if t.val < h then (1 : ℝ) else 0) - (if M ≤ t.val + h then (1 : ℝ) else 0)) *
        ((if t.val < j then (1 : ℝ) else 0) - (if M ≤ t.val + j then (1 : ℝ) else 0))
        = (if t.val < h then (1 : ℝ) else 0) * (if t.val < j then (1 : ℝ) else 0)
          - (if t.val < h then (1 : ℝ) else 0) * (if M ≤ t.val + j then (1 : ℝ) else 0)
          - (if M ≤ t.val + h then (1 : ℝ) else 0) * (if t.val < j then (1 : ℝ) else 0)
          + (if M ≤ t.val + h then (1 : ℝ) else 0) * (if M ≤ t.val + j then (1 : ℝ) else 0) := by ring
    _ = (if t.val < min h j then (1 : ℝ) else 0) +
      (if M ≤ t.val + min h j then (1 : ℝ) else 0) := by
        rw [hpp, hpq, hqp, hqq]
        ring

lemma stencilPanel_inner (M h j : ℕ) [NeZero M]
    (hh0 : 0 < h) (hj0 : 0 < j) (hh : 2 * h ≤ M) (hj : 2 * j ≤ M) :
    (∑ t : ZMod M, stencilPanel M h t * stencilPanel M j t) =
      2 * (min h j : ℕ) := by
  have hminM : min h j ≤ M := by omega
  simp_rw [stencilPanel_mul_eq_min_indicators M h j _ hh hj]
  rw [Finset.sum_add_distrib]
  rw [sum_indicator_pos M (min h j) hminM]
  rw [sum_indicator_neg M (min h j) hminM]
  norm_num
  ring

private lemma natCast_sub_eq (M h j : ℕ) [NeZero M] (hh : h ≤ M) :
    (j : ZMod M) - (h : ZMod M) = ((M - h + j : ℕ) : ZMod M) := by
  rw [Nat.cast_add, Nat.cast_sub hh]
  have hm : (M : ZMod M) = 0 := ZMod.natCast_self M
  rw [hm]
  ring

private lemma val_natCast_sub_of_lt (M h j : ℕ) [NeZero M] (hh : h ≤ M) (hj : j < h) :
    ((j : ZMod M) - (h : ZMod M)).val = M - h + j := by
  rw [natCast_sub_eq M h j hh]
  rw [ZMod.val_natCast_of_lt]
  omega

private lemma sum_pos_indicator_mul (M h : ℕ) [NeZero M] (hh : h ≤ M)
    (F : ZMod M → ℝ) :
    (∑ t : ZMod M, F t * (if t.val < h then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.range h, F (j : ZMod M) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun t : ZMod M => t.val)
    (fun j : ℕ => (j : ZMod M))
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact Finset.mem_range.mpr ht
  · intro j hj
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hh)]
    exact hj
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ZMod.natCast_zmod_val t]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hh)]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ZMod.natCast_zmod_val t]

private lemma sum_neg_indicator_mul (M h : ℕ) [NeZero M] (hh : h ≤ M)
    (F : ZMod M → ℝ) :
    (∑ t : ZMod M, F t * (if M ≤ t.val + h then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.range h, F ((j : ZMod M) - (h : ZMod M)) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun t : ZMod M => t.val - (M - h))
    (fun j : ℕ => (j : ZMod M) - (h : ZMod M))
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have htlt := ZMod.val_lt t
    rw [Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [val_natCast_sub_of_lt M h j hh hj]
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have htlt := ZMod.val_lt t
    have heq : M - h + (t.val - (M - h)) = t.val := by omega
    calc
      ((t.val - (M - h) : ℕ) : ZMod M) - (h : ZMod M)
          = ((M - h + (t.val - (M - h)) : ℕ) : ZMod M) :=
            natCast_sub_eq M h (t.val - (M - h)) hh
      _ = (t.val : ZMod M) := by rw [heq]
      _ = t := ZMod.natCast_zmod_val t
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [val_natCast_sub_of_lt M h j hh hj]
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have h1 : t.val - (M - h) < h := by
      have htlt := ZMod.val_lt t
      omega
    congr 1
    rw [natCast_sub_eq M h (t.val - (M - h)) hh]
    have heq : M - h + (t.val - (M - h)) = t.val := by omega
    rw [heq, ZMod.natCast_zmod_val t]

private lemma sum_C_stencilPanel (M h : ℕ) [NeZero M] (hh : h ≤ M)
    (C : ZMod M → ℝ) :
    (∑ t : ZMod M, C t * stencilPanel M h t) =
      ∑ j ∈ Finset.range h,
        (C (j : ZMod M) - C ((j : ZMod M) - (h : ZMod M))) := by
  simp_rw [stencilPanel, mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [sum_pos_indicator_mul M h hh C]
  rw [sum_neg_indicator_mul M h hh C]
  rw [← Finset.sum_sub_distrib]

private lemma telescoping_stencil_difference (M : ℕ) [NeZero M]
    (F : ZMod M → ℝ) (a : ZMod M) (h : ℕ) :
    (∑ r ∈ Finset.range h,
        (F (a - (r : ZMod M)) - F ((a - (r : ZMod M)) - 1))) =
      F a - F (a - (h : ZMod M)) := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((h + 1 : ℕ) : ZMod M) = (h : ZMod M) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [show a - (h : ZMod M) - 1 = a - ((h + 1 : ℕ) : ZMod M) by
        rw [hcast]
        abel]
      ring

private lemma correlation_shift (M : ℕ) [NeZero M] (z : ZMod M → ℝ)
    (j k : ZMod M) :
    (∑ t : ZMod M, z (t - j) * z (t - k)) =
      ∑ a : ZMod M, z a * z (a + (k - j)) := by
  let e : ZMod M ≃ ZMod M := Equiv.subRight k
  let g : ZMod M → ℝ := fun a => z a * z (a + (k - j))
  calc
    (∑ t : ZMod M, z (t - j) * z (t - k))
        = ∑ t : ZMod M, z (t - k) * z (t - j) := by
            simp_rw [mul_comm]
    _ = ∑ t : ZMod M, g (e t) := by
            refine Finset.sum_congr rfl ?_
            intro t ht
            dsimp [g, e, Equiv.subRight]
            have harg : t - k + (k - j) = t - j := by abel
            rw [harg]
    _ = ∑ a : ZMod M, g a := Equiv.sum_comp e g
    _ = ∑ a : ZMod M, z a * z (a + (k - j)) := rfl

private lemma energy_eq_double_sum_Cdiff (M : ℕ) [NeZero M]
    (z C : ZMod M → ℝ) (h : ℕ)
    (hC : ∀ t : ZMod M, C t - C (t - 1) = ∑ a : ZMod M, z a * z (a + t)) :
    (∑ t : ZMod M, (∑ j ∈ Finset.range h, z (t - (j : ZMod M)))^2) =
      ∑ j ∈ Finset.range h, ∑ k ∈ Finset.range h,
        (C ((k : ZMod M) - (j : ZMod M)) -
          C (((k : ZMod M) - (j : ZMod M)) - 1)) := by
  simp_rw [sq, Finset.sum_mul_sum]
  calc
    (∑ t : ZMod M, ∑ j ∈ Finset.range h, ∑ k ∈ Finset.range h,
        z (t - (j : ZMod M)) * z (t - (k : ZMod M)))
        = ∑ j ∈ Finset.range h, ∑ k ∈ Finset.range h, ∑ t : ZMod M,
            z (t - (j : ZMod M)) * z (t - (k : ZMod M)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range h, ∑ k ∈ Finset.range h, ∑ a : ZMod M,
            z a * z (a + ((k : ZMod M) - (j : ZMod M))) := by
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro k hk
          exact correlation_shift M z (j : ZMod M) (k : ZMod M)
    _ = ∑ j ∈ Finset.range h, ∑ k ∈ Finset.range h,
        (C ((k : ZMod M) - (j : ZMod M)) -
          C (((k : ZMod M) - (j : ZMod M)) - 1)) := by
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro k hk
          exact (hC ((k : ZMod M) - (j : ZMod M))).symm

private lemma energy_eq_C_stencilPanel (M : ℕ) [NeZero M]
    (z C : ZMod M → ℝ) (h : ℕ) (hh : h ≤ M)
    (hC : ∀ t : ZMod M, C t - C (t - 1) = ∑ a : ZMod M, z a * z (a + t)) :
    (∑ t : ZMod M, (∑ j ∈ Finset.range h, z (t - (j : ZMod M)))^2) =
      ∑ t : ZMod M, C t * stencilPanel M h t := by
  rw [energy_eq_double_sum_Cdiff M z C h hC]
  rw [sum_C_stencilPanel M h hh C]
  have hsymm :
      (∑ j ∈ Finset.range h, ∑ k ∈ Finset.range h,
        (C ((k : ZMod M) - (j : ZMod M)) -
          C (((k : ZMod M) - (j : ZMod M)) - 1))) =
      (∑ j ∈ Finset.range h, ∑ r ∈ Finset.range h,
        (C (((j : ZMod M) - (r : ZMod M))) -
          C ((((j : ZMod M) - (r : ZMod M))) - 1))) := by
    rw [Finset.sum_comm]
  rw [hsymm]
  apply Finset.sum_congr rfl
  intro j hj
  exact telescoping_stencil_difference M C (j : ZMod M) h

private lemma weighted_K_eq_sum_panels (M : ℕ) [NeZero M]
    (H : Finset ℕ) (w : ℕ → ℝ) (t : ZMod M) :
    (∑ h ∈ H,
        ((if t.val < h then w h else 0) -
          (if M ≤ t.val + h then w h else 0))) =
      ∑ h ∈ H, w h * stencilPanel M h t := by
  apply Finset.sum_congr rfl
  intro h hh
  unfold stencilPanel
  by_cases p : t.val < h <;> by_cases q : M ≤ t.val + h <;> simp [p, q]

private lemma weighted_K_sq (M : ℕ) [NeZero M]
    (H : Finset ℕ) (w : ℕ → ℝ)
    (hH : ∀ h ∈ H, 0 < h ∧ 2 * h ≤ M) :
    (∑ t : ZMod M,
      (∑ h ∈ H,
        ((if t.val < h then w h else 0) -
          (if M ≤ t.val + h then w h else 0)))^2) =
      2 * ∑ h ∈ H, ∑ j ∈ H, w h * w j * ((min h j : ℕ) : ℝ) := by
  simp_rw [weighted_K_eq_sum_panels M H w]
  simp_rw [sq, Finset.sum_mul_sum]
  calc
    (∑ t : ZMod M, ∑ h ∈ H, ∑ j ∈ H,
        (w h * stencilPanel M h t) * (w j * stencilPanel M j t))
        = ∑ h ∈ H, ∑ j ∈ H, ∑ t : ZMod M,
            (w h * stencilPanel M h t) * (w j * stencilPanel M j t) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro h hh
          rw [Finset.sum_comm]
    _ = ∑ h ∈ H, ∑ j ∈ H,
          w h * w j * (2 * ((min h j : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro h hh
          apply Finset.sum_congr rfl
          intro j hj
          have hhprop := hH h hh
          have hjprop := hH j hj
          have hsum : (∑ t : ZMod M,
              (w h * stencilPanel M h t) * (w j * stencilPanel M j t)) =
              w h * w j * (2 * ((min h j : ℕ) : ℝ)) := by
            calc
              (∑ t : ZMod M, (w h * stencilPanel M h t) * (w j * stencilPanel M j t))
                  = w h * w j *
                      (∑ t : ZMod M, stencilPanel M h t * stencilPanel M j t) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro t ht
                    ring
              _ = w h * w j * (2 * ((min h j : ℕ) : ℝ)) := by
                    rw [stencilPanel_inner M h j hhprop.1 hjprop.1 hhprop.2 hjprop.2]
          exact hsum
    _ = 2 * ∑ h ∈ H, ∑ j ∈ H, w h * w j * ((min h j : ℕ) : ℝ) := by
          symm
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

private lemma weighted_energy_eq_C_K (M : ℕ) [NeZero M]
    (z C : ZMod M → ℝ) (H : Finset ℕ) (w : ℕ → ℝ)
    (hC : ∀ t : ZMod M, C t - C (t - 1) = ∑ a : ZMod M, z a * z (a + t))
    (hH : ∀ h ∈ H, 0 < h ∧ 2 * h ≤ M) :
    (∑ h ∈ H, w h *
        (∑ t : ZMod M, (∑ j ∈ Finset.range h, z (t - (j : ZMod M)))^2)) =
      ∑ t : ZMod M, C t *
        (∑ h ∈ H,
          ((if t.val < h then w h else 0) -
            (if M ≤ t.val + h then w h else 0))) := by
  calc
    (∑ h ∈ H, w h *
        (∑ t : ZMod M, (∑ j ∈ Finset.range h, z (t - (j : ZMod M)))^2))
        = ∑ h ∈ H, w h * (∑ t : ZMod M, C t * stencilPanel M h t) := by
          apply Finset.sum_congr rfl
          intro h hh
          rw [energy_eq_C_stencilPanel M z C h (by have := (hH h hh).2; omega) hC]
    _ = ∑ h ∈ H, ∑ t : ZMod M, C t * (w h * stencilPanel M h t) := by
          apply Finset.sum_congr rfl
          intro h hh
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
    _ = ∑ t : ZMod M, ∑ h ∈ H, C t * (w h * stencilPanel M h t) := by
          rw [Finset.sum_comm]
    _ = ∑ t : ZMod M, C t *
          (∑ h ∈ H, w h * stencilPanel M h t) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mul_sum]
    _ = ∑ t : ZMod M, C t *
        (∑ h ∈ H,
          ((if t.val < h then w h else 0) -
            (if M ≤ t.val + h then w h else 0))) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [weighted_K_eq_sum_panels M H w t]

end Hpz69sStencilAux

open Hpz69sStencilAux

theorem Conjectures.Goldbach.Hpz69sStencil : (by
  classical
  exact
    ∀ (n : ℕ) (z C : ZMod (n+2) → ℝ) (H : Finset ℕ) (w : ℕ → ℝ),
      (∀ t, C t - C (t-1) = ∑ a, z a * z (a+t)) →
      (∀ h ∈ H, 0 < h ∧ 2*h ≤ n+2) →
      let K := fun t : ZMod (n+2) => ∑ h ∈ H,
        ((if t.val < h then w h else 0) - (if n+2 ≤ t.val+h then w h else 0))
      let E := fun h : ℕ => ∑ t : ZMod (n+2), (∑ j ∈ Finset.range h, z (t-j))^2
      (∑ h ∈ H, w h * E h) = (∑ t, C t * K t) ∧
        (∑ t, (K t)^2) = 2 * ∑ h ∈ H, ∑ j ∈ H, w h * w j * (min h j : ℕ)) := by
  intro n z C H w hC hH
  constructor
  · exact weighted_energy_eq_C_K (n + 2) z C H w hC hH
  · exact weighted_K_sq (n + 2) H w hH
