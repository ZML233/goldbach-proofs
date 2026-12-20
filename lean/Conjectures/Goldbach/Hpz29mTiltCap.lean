import Mathlib

theorem Conjectures.Goldbach.Hpz29mTiltCap : (by
  classical
  exact
    ∀ (E Q : Finset ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℚ) (k : ℕ),
      (∀ i ∈ Q, A i ⊆ E) →
      (∀ t ∈ E, 0 ≤ w t ∧ w t * (min k (Q.filter (fun i => t ∈ A i)).card : ℕ) ≤ 1) →
      ∀ Y ∈ Q.powersetCard k, ∀ b : ℚ,
        (((E \ Y.biUnion A).card : ℕ) : ℚ) + (k : ℚ) * b ≤
          (E.card : ℚ) + ∑ i ∈ Q, max (b - ∑ t ∈ A i, w t) 0) := by
  classical
  intro E Q A w k hA hw Y hY b
  obtain ⟨hsub,hk⟩ := Finset.mem_powersetCard.mp hY
  let U := Y.biUnion A
  have hU : U ⊆ E := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.mp ht
    exact hA i (hsub hi) ht
  have bound : (∑ i ∈ Y, ∑ t ∈ A i, w t) ≤ (U.card : ℚ) := by
    calc
      _ = ∑ i ∈ Y, ∑ t ∈ U, if t ∈ A i then w t else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [← Finset.sum_filter]
        have he : U.filter (fun t => t ∈ A i) = A i := by
          ext t
          rw [Finset.mem_filter]
          exact ⟨And.right, fun ht => ⟨Finset.mem_biUnion.mpr ⟨i,hi,ht⟩,ht⟩⟩
        rw [he]
      _ = ∑ t ∈ U, ∑ i ∈ Y, if t ∈ A i then w t else 0 := Finset.sum_comm
      _ ≤ ∑ _t ∈ U, (1 : ℚ) := by
        refine Finset.sum_le_sum ?_
        intro t ht
        obtain ⟨hp, hb⟩ := hw t (hU ht)
        have hle : (Y.filter (fun i => t ∈ A i)).card ≤
            min k (Q.filter (fun i => t ∈ A i)).card := by
          apply le_min
          · exact (Finset.card_filter_le _ _).trans hk.le
          · apply Finset.card_le_card
            intro i hi
            obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hsub hy,ha⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hp) hb
      _ = _ := by simp
  have deficit : (k : ℚ) * b - (∑ i ∈ Y, ∑ t ∈ A i, w t) ≤
      ∑ i ∈ Q, max (b - ∑ t ∈ A i, w t) 0 := by
    calc
      _ = ∑ i ∈ Y, (b - ∑ t ∈ A i, w t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hk]
      _ ≤ ∑ i ∈ Y, max (b - ∑ t ∈ A i, w t) 0 :=
        Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
  have he : ((E \ U).card : ℚ) + U.card = E.card := by
    exact_mod_cast (show (E \ U).card + U.card = E.card by
      rw [Finset.card_sdiff_of_subset hU, Nat.sub_add_cancel (Finset.card_le_card hU)])
  change ((E \ U).card : ℚ) + _ ≤ _
  linarith only [he, bound, deficit]
