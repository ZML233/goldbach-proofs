import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Core
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem area (Q c n a b : ℕ) :
    (∑ x ∈ Icc 0 n, ∑ y ∈ Icc a b, w Q c (x*y)) =
      rect Q c 0 n a b - (units Q 0 n:ℝ) * units Q a b / (Q.totient:ℝ) := by
  have volume : (((Icc 0 n) ×ˢ (Icc a b)).filter (fun z => (z.1*z.2).Coprime Q)) =
      ((Icc 0 n).filter (fun x => x.Coprime Q)) ×ˢ ((Icc a b).filter (fun x => x.Coprime Q)) := by
    ext p
    simp only [mem_product,mem_filter,Nat.coprime_mul_iff_left]
    tauto
  rw [← sum_product (Icc 0 n) (Icc a b) (fun z => w Q c (z.1*z.2))]
  unfold w rect units
  simp only [div_eq_mul_inv,sum_sub_distrib,← sum_mul]
  rw [← sum_filter,← sum_filter,volume]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
  simp

theorem whole (Q : ℕ) (hQ : 0 < Q) : units Q 0 (Q-1) = Q.totient := by
  have e : Icc 0 (Q-1) = range Q := by ext i; simp;omega
  unfold units
  rw [e,Nat.totient_eq_card_coprime]
  congr 1
  exact filter_congr fun _ _ => Nat.coprime_comm

theorem finite_est {ε C : ℝ} (hc : 0 < C) (est : Estimate ε C)
    (Q c : ℕ) (hq : 0 < Q) (co : c.Coprime Q) (a b : ℕ) :
    (∑ x ∈ range Q, ∑ y ∈ Icc a b, w Q c (x*y)) = 0 ∧
    ∀ k : ℕ, k < Q → |∑ x ∈ range k, ∑ y ∈ Icc a b, w Q c (x*y)| ≤
      2*C*(Q:ℝ)^((1/2:ℝ)+ε) := by
  obtain ⟨small,full⟩ := est Q c hq co
  have tp : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have er (k : ℕ) (hk : 0 < k) : range k = Icc 0 (k-1) := by ext x; simp;omega
  constructor
  · rw [er Q hq,area,full,whole _ hq,mul_div_cancel_left₀ _ tp.ne',sub_self]
  intro k kq
  by_cases z : k = 0
  · rw [z,range_zero,sum_empty,abs_zero];positivity
  rw [er k (by omega),area]
  have h := small (k-1) a b (by omega)
  have u := small (Q-1) a b (by omega)
  rw [full,whole _ hq] at u
  let r := (units Q 0 (k-1):ℝ)/Q.totient
  have hr : 0 ≤ r := by unfold r; positivity
  have rl : r ≤ 1 := by
    apply (div_le_one tp).mpr
    exact_mod_cast (show units Q 0 (k-1) ≤ Q.totient by
      rw [← whole Q hq]
      exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega))))
  have hmul := mul_le_mul_of_nonneg_left u hr
  rw [← abs_of_nonneg hr,← abs_mul] at hmul
  have rr : |r| ≤ 1 := by rwa [abs_of_nonneg hr]
  apply le_trans _ (show C*(Q:ℝ)^((1/2:ℝ)+ε) + |r| *(C*(Q:ℝ)^((1/2:ℝ)+ε)) ≤
      2*C*(Q:ℝ)^((1/2:ℝ)+ε) by
    linarith [mul_le_mul_of_nonneg_right rr (show 0 ≤ C*(Q:ℝ)^((1/2:ℝ)+ε) by positivity)])
  apply le_trans _ (add_le_add h hmul)
  apply le_trans _ (abs_sub _ _)
  apply le_of_eq
  congr 1
  unfold r
  have hqr : 0 < (Q:ℝ) := by positivity
  field_simp
  ring

end
end Rhe
