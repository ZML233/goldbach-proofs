import Conjectures.TriangleLogSaving.Fb13.FBArc

noncomputable section
namespace FB
open scoped Classical
open Finset Filter Real

private theorem inmean_bound (u : ℕ → ℝ) (h : InMean u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in typical, |u n| * (log n)^3 ≤ ε*n := by
  apply (typical_iff _).mpr
  intro η hη
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_ge_atTop 2, hl.eventually (eventually_gt_atTop (8/(ε*η))),
    hl.eventually (eventually_ge_atTop 1)] with X hX h2 hL h1
  change 8/(ε*η) < log X at hL
  change 1 ≤ log X at h1
  have hx : 0 < (X:ℝ) := by positivity
  have hxl : 0 < log X := zero_lt_one.trans_le h1
  have hx1 : 2 ≤ (X:ℝ) := by exact_mod_cast h2
  let P := fun n : ℕ => |u n| * (log n)^3 ≤ ε*n
  let di : DecidablePred (fun n => ¬ P n) := fun n => @instDecidableNot (P n) (Classical.propDecidable _)
  let A := @Finset.filter ℕ (fun n => ¬ P n) di (ev X)
  change (A.card:ℝ) < η*X
  have sub : A ⊆ ev X := filter_subset _ _
  have hcard : A.card * (ε*X) ≤ (X:ℝ)^2/(log X)^5 * (2*log X)^3 := by
    calc
      _ = ∑ _n ∈ A, ε*X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ A, |u n| * (2*log X)^3 := by
        refine sum_le_sum fun n hn => ?_
        have hbad := (@Finset.mem_filter _ (fun n => ¬ P n) di (ev X) n).mp hn
        obtain ⟨hnx,hxn⟩ := mem_Ico.mp (mem_filter.mp hbad.1).1
        have hnn : 0 < (n:ℝ) := hx.trans_le (Nat.cast_le.mpr hnx)
        have hlog : log n ≤ 2 * log X := by
          rw [show 2 * log X = log ((X:ℝ)^2) by rw [log_pow]; norm_num]
          refine log_le_log hnn ?_
          exact_mod_cast (show n ≤ X^2 by nlinarith)
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnx) hε.le).trans
          ((le_of_not_ge hbad.2).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg n) hlog _) (abs_nonneg _)))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sub
          (fun n _ _ => abs_nonneg (u n))).trans hX) (by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ε*X by positivity)
  refine lt_of_le_of_lt hcard ?_
  have ht := (div_lt_iff₀ (show 0 < ε*η by positivity)).mp hL
  have ha : 8 < (log X)^2 * (ε*η) :=
    ht.trans_le (mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by decide)) (by positivity))
  field_simp
  nlinarith only [ha]

theorem ratio_of_inmean (hp : Many) (c : ℕ → ℕ)
    (hm : InMean (fun n => count n (c n) - model n (c n))) : Ratio c := by
  intro ε hε
  filter_upwards [hp, inmean_bound _ hm (by positivity : 0 < ε / 20),
     (eventually_ge_atTop (2:ℕ)).filter_mono typical_le] with n hn hu h2
  have hlog := log_pos (show 1 < (n:ℝ) by exact_mod_cast h2)
  rw [abs_mul, abs_of_pos hlog]
  apply le_of_mul_le_mul_right _ (show 0 < (log n)^2 by positivity)
  calc
    _ = |count n (c n) - model n (c n)| * (log n)^3 := by ring
    _ ≤ ε/20 * n := hu
    _ ≤ ε/20 * (20 * pc n * (log n)^2) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end FB
end
