import Mathlib

theorem Conjectures.Goldbach.Hpz38mBest : (by
  classical
  exact
    ∀ (T : Finset ℤ) (r : ℤ → ℕ),
      let M := ∑ t ∈ T, r t
      let E := ∑ t ∈ T, (r t)^2
      let f := fun k : ℕ => ((2*(k : ℚ)+1)*M - E) / ((k : ℚ)*(k+1))
      0 < M → 0 < E / M ∧ f (E / M) ≤ ((T.filter fun t => 0 < r t).card : ℚ) ∧
        ∀ k : ℕ, 0 < k → f k ≤ f (E / M)) := by
  classical
  intro T r M E f hm
  let q := E/M
  have hm' : (0:ℚ) < M := by exact_mod_cast hm
  have hem : M ≤ E := by
    exact Finset.sum_le_sum fun i _ => by
      by_cases hz : r i = 0
      · simp [hz]
      · nlinarith [show 1 ≤ r i by omega]
  have hq : 0 < q := Nat.div_pos hem hm
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hlo : (q:ℚ)*M ≤ E := by exact_mod_cast Nat.div_mul_le_self E M
  have hhi : (E : ℚ) ≤ ((q : ℚ)+1)*M := by
    have h : E < (q + 1)*M := (Nat.div_lt_iff_lt_mul hm).mp (show E/M < q+1 by exact Nat.lt_succ_self _)
    exact_mod_cast h.le
  refine ⟨hq,?_,?_⟩
  · change f q ≤ _
    dsimp only [f]
    rw [div_le_iff₀ (by positivity)]
    have point (i : ℤ) :
        (2*(q:ℚ)+1)*r i - (r i:ℚ)^2 ≤
        if 0 < r i then (q:ℚ)*(q+1) else 0 := by
      split
      · rcases le_or_gt (r i) q with h|h
        · have e : (r i:ℚ) ≤ q := by exact_mod_cast h
          nlinarith [sq_nonneg ((q:ℚ)-r i)]
        · have e : (q:ℚ)+1 ≤ r i := by exact_mod_cast h
          nlinarith [mul_nonneg (sub_nonneg.mpr e)
            (show 0 ≤ (r i:ℚ)-q by linarith)]
      · rename_i h
        simp [show r i = 0 by omega]
    have ht := Finset.sum_le_sum (s:=T) (fun i _ => point i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at ht
    simpa [M,E] using ht
  · intro k hk
    change f k ≤ f q
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    by_cases e : k = q
    · subst k; exact le_rfl
    have hk' : (0:ℚ) < k := by exact_mod_cast hk
    rw [← sub_nonneg]
    have hfac :
        ((2*(q:ℚ)+1)*M-E)*(k*(k+1:ℚ)) - ((2*(k:ℚ)+1)*M-E)*(q*(q+1:ℚ)) =
        ((k:ℚ)-q)*((M:ℚ)*(2*q*k+k+q+1)-E*(k+q+1:ℚ)) := by ring
    rw [hfac]
    rcases lt_or_gt_of_ne e with h|h
    · have he : (k:ℚ)+1 ≤ q := by exact_mod_cast h
      apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ (k:ℚ)+q+1 by positivity),
        mul_nonneg (show 0 ≤ (M:ℚ)*(q+1) by positivity) (sub_nonneg.mpr he)]
    · have he : (q:ℚ)+1 ≤ k := by exact_mod_cast h
      apply mul_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hhi (show 0 ≤ (k:ℚ)+q+1 by positivity),
        mul_nonneg (show 0 ≤ (M:ℚ)*q by positivity) (sub_nonneg.mpr he)]
