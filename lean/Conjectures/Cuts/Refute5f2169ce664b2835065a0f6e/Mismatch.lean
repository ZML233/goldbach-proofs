import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Core

namespace Winding
open Finset Real
noncomputable section

variable {X L ω r : ℝ} {N k : ℕ}

lemma mass_sum (s : Size N L ω r) (est : Estimates N L ω) :
    (N:ℝ)/64 ≤ ∑ k ∈ full N, mass N L ω k := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (core_full s) (fun i _ _ => mass_nn _ _ _ i))
  apply le_trans _ (sum_le_sum (f := fun _ => (1/16:ℝ)) (s := core N) (fun i hi => est.lower i hi))
  rw [sum_const,nsmul_eq_mul]
  linarith [core_card N]

lemma total_eq (N : ℕ) (L ω : ℝ) :
    total N L ω = (∑ k ∈ full N, mass N L ω k)/area N ω := by
  unfold total
  simp only [weight_eq,sum_div]

lemma total_pos (s : Size N L ω r) (est : Estimates N L ω) : 0 < total N L ω := by
  have xp := s.xp
  rw [total_eq]
  exact div_pos (lt_of_lt_of_le (by positivity) (mass_sum s est)) est.area_pos

lemma mismatch_eq (est : Estimates N L ω) :
    mismatch N L ω = (∑ k ∈ full N, mass N L ω k * discrepancy N L ω k ^ 2) /
      ∑ k ∈ full N, mass N L ω k := by
  unfold mismatch
  rw [total_eq]
  simp only [weight_eq,div_mul_eq_mul_div]
  rw [← sum_div,div_div_div_cancel_right₀ est.area_pos.ne']

lemma mismatch_pos (s : Size N L ω r) (hs : Slow N L ω) (est : Estimates N L ω) :
    0 < mismatch N L ω := by
  have xp := s.xp
  have hk : N ∈ core N := by rw [core_nat,mem_Icc]; omega
  rw [mismatch_eq est]
  apply div_pos _ (lt_of_lt_of_le (by positivity) (mass_sum s est))
  apply sum_pos' (fun k _ => mul_nonneg (mass_nn _ _ _ _) (sq_nonneg _))
  exact ⟨N,core_full s hk,mul_pos (lt_of_lt_of_le (by norm_num) (est.lower _ hk))
    (pow_pos (first_pos s hs est) _)⟩

lemma loss_base (X L ω : ℝ) (k : ℕ) :
    mass X L ω k * discrepancy X L ω k ^ 2 ≤ 4*mass X L ω k := by
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by
    exact (pow_le_pow_left₀ (discrepancy_nn X L ω k) (discrepancy_cap X L ω k) 2).trans (by norm_num))
    (mass_nn _ _ _ _)

lemma loss_bound (s : Size X L ω r) (hs : Slow X L ω) (est : Estimates X L ω)
    (hk : 1 ≤ k) :
    mass X L ω k * discrepancy X L ω k ^ 2 ≤
      (if k ∈ strips X ω (1/L) then 136 else 0) + 70/L := by
  have hm := est.upper k hk
  have hpos := mass_nn X L ω k
  have hl := s.lp
  have hsmall : 0 < 1/L := by positivity
  have h₀ := loss_base X L ω k
  split
  · linarith [show 0 ≤ 70/L by positivity]
  next hnot =>
    by_cases hscan : (k:ℝ) ∈ scan X
    · obtain ⟨ha,hb⟩ := scan_box s.xp hscan
      have hc := clear_of_out s (by linarith [s.margin,s.rs] : 1/L ≤ 1) ha hb hnot
      have hd := disc_bound s hs hscan hc
      have h₁ := mul_le_mul_of_nonneg_left hd hpos
      rw [mul_add] at h₁
      have h₂ := est.phase k hscan
      rw [show 1/(1000*L) = (1/L)/1000 by ring] at h₂
      have h₃ := mul_le_mul_of_nonneg_right hm hsmall.le
      have h₄ := mul_le_mul_of_nonneg_left (discrepancy_cap X L ω k)
        (mul_nonneg hpos (discrepancy_nn X L ω k))
      rw [show 70/L = 70*(1/L) by ring]
      linarith only [h₁,h₂,h₃,h₄,hsmall]
    rw [show 70/L = 70*(1/L) by ring]
    linarith [est.tail k hk hscan]

lemma loss_sum (s : Size N L ω r) (hs : Slow N L ω) (est : Estimates N L ω) :
    (∑ k ∈ full N, mass N L ω k * discrepancy N L ω k ^ 2) ≤ 2400*(N:ℝ)/L := by
  have h := sum_le_sum (s := full N) (fun k hk => loss_bound s hs est (mem_Icc.mp hk).1)
  apply h.trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  let T := strips N ω (1/L)
  have hc : (((full N).filter (fun k => k ∈ T)).card:ℝ) ≤ 15*(1/L)*N :=
    le_trans (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2 :
      (full N).filter (fun k => k ∈ T) ⊆ T))) (strips_card s le_rfl)
  have he : ((full N).card : ℝ) = 4*N := by
    rw [full,Nat.card_Icc,Nat.add_sub_cancel]
    push_cast
    rfl
  rw [he]
  have lp := s.lp
  calc
    _ ≤ 15*(1/L)*N * 136 + 4*(N:ℝ)*(70/L) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right hc (by norm_num)) _
    _ = 2320*(N:ℝ)/L := by ring
    _ ≤ _ := by gcongr; norm_num

theorem mismatch_bound (s : Size N L ω r) (hs : Slow N L ω) (est : Estimates N L ω) :
    0 < mismatch N L ω ∧ mismatch N L ω ≤ 200000/L := by
  refine ⟨mismatch_pos s hs est, ?_⟩
  have xp := s.xp
  have lp := s.lp
  rw [mismatch_eq est]
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) (mass_sum s est))]
  apply (loss_sum s hs est).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_sum s est) (by positivity))
  field_simp
  norm_num

end
end Winding
