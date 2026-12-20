import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingTrials

namespace Drift.Matching

open Finset GN06.Translate GN06.Translate.Bounded
open scoped Classical
noncomputable section

variable {X S U V : Finset ℕ} {T F : ℕ → Finset ℕ} {w : ℕ → ℕ} {m : ℕ}

def chance (m : ℕ) (S U V : Finset ℕ) : ℝ :=
  (m:ℝ)⁻¹ ^ U.card * (1 - (m:ℝ)⁻¹) ^ (S ∩ V).card

theorem factor_count (hm : 0 < m) (h : Disjoint U V) (q : ℕ) :
    (((range m).filter (allowed U V q)).card : ℝ) =
      m * (if q ∈ U then (m:ℝ)⁻¹ else 1) * (if q ∈ V then 1 - (m:ℝ)⁻¹ else 1) := by
  have hz : (0:ℕ) ∈ range m := mem_range.mpr hm
  have hm' : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  by_cases hu : q ∈ U
  · have hv : q ∉ V := disjoint_left.mp h hu
    have hset : (range m).filter (allowed U V q) = (range m).filter (fun u => u = 0) :=
      filter_congr (fun u _ => by simp [allowed, hu, hv])
    rw [hset,filter_eq', ite_eq_left hz, card_singleton]
    simp only [Nat.cast_one, ite_eq_left hu, ite_eq_right hv, mul_inv_cancel₀ hm', one_mul]
  by_cases hv : q ∈ V
  · have hset : (range m).filter (allowed U V q) = (range m).filter (fun u => u ≠ 0) :=
      filter_congr (fun u _ => by simp [allowed, hu, hv])
    rw [hset,filter_ne',card_erase_of_mem hz,card_range,Nat.cast_sub hm,Nat.cast_one,
      ite_eq_right hu,ite_eq_left hv,mul_one,mul_sub,mul_one,mul_inv_cancel₀ hm']
  · have hset : (range m).filter (allowed U V q) = range m :=
      filter_true_of_mem (fun u _ => by simp [allowed,hu,hv])
    rw [hset,card_range,ite_eq_right hu,ite_eq_right hv,mul_one,mul_one]

theorem mass_factor (hm : 0 < m) (hU : U ⊆ S) (h : Disjoint U V) :
    (∏ q ∈ S, (((range m).filter (allowed U V q)).card:ℝ)) =
      (cube S (levels m)).card * chance m S U V := by
  rw [chance, cube, card_pi, Nat.cast_prod]
  simp_rw [factor_count hm h,levels,card_range]
  rw [prod_mul_distrib, prod_mul_distrib, ← prod_filter, ← prod_filter,
    prod_const, prod_const, prod_const, filter_mem_eq_of_subset hU,filter_mem_eq_inter,mul_assoc]

theorem mean_trials (hm : 0 < m) (h : ∀ p ∈ X, T p ⊆ S ∧ Disjoint (T p) (F p)) :
    (∑ θ ∈ cube S (levels m), (trials X w T F).score (fun _ => 0) θ) =
      (∑ p ∈ X, (w p:ℝ) * chance m S (T p) (F p)) * (cube S (levels m)).card := by
  rw [Sheet.score_sum, sum_mul]
  change (∑ i ∈ X.sigma (α := fun _ => ℕ) (fun p => range (w p)),
    ∏ q ∈ S, (((range m).filter (allowed (T i.1) (F i.1) q)).card:ℝ)) = _
  rw [sum_sigma]
  refine sum_congr rfl fun p hp => ?_
  change (∑ _j ∈ range (w p), ∏ q ∈ S, (((range m).filter (allowed (T p) (F p) q)).card:ℝ)) = _
  rw [sum_const, card_range, nsmul_eq_mul, mass_factor hm (h p hp).1 (h p hp).2]
  ring

theorem penalty {j : ℕ} (hm : 0 < m) (hj : 2*j ≤ m) :
    (1:ℝ)/2 ≤ (1 - (m:ℝ)⁻¹)^j := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi : (m:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hone
  have hj' : (2:ℝ)*j ≤ m := by exact_mod_cast hj
  have hrest : (j:ℝ)/m ≤ 1/2 := by
    rw [div_le_div_iff₀ hm' (by norm_num : (0:ℝ) < 2)]
    linarith
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(m:ℝ)⁻¹ by linarith) j
  rw [sub_eq_add_neg]
  apply le_trans _ h
  rw [div_eq_mul_inv] at hrest
  linarith

theorem mass_ge (hm : 0 < m) (hj : 2*V.card ≤ m) :
    (1:ℝ)/2 ≤ ↑(m ^ U.card : ℕ) * chance m S U V := by
  unfold chance
  rw [Nat.cast_pow,← mul_assoc,pow_mul_pow_eq_one _ (mul_inv_cancel₀ (Nat.cast_pos.mpr hm).ne'),
    one_mul]
  exact penalty hm ((Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)).trans hj)

theorem mass_insert (hm : 0 < m) {y : ℕ} (hy : y ∉ U) :
    ↑(m ^ U.card : ℕ) * chance m S (insert y U) ∅ = (m:ℝ)⁻¹ := by
  unfold chance
  rw [Nat.cast_pow,card_insert_of_notMem hy,pow_succ,inter_empty,card_empty,pow_zero,mul_one,
    ← mul_assoc,pow_mul_pow_eq_one _ (mul_inv_cancel₀ (Nat.cast_pos.mpr hm).ne'),one_mul]

end
end Drift.Matching
