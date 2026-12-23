import Mathlib

theorem Conjectures.Goldbach.ExplorepFCauchyMassCap : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let R := fun t : ℝ => ∑ m ∈ A, t / (t + x m)
    ∀ s t : ℝ, 0 < s → s < t →
    let H := (t*R s - s*R t)/(t-s)
    ((A.card:ℝ)-R s)*((A.card:ℝ)-R t) ≤
      ((A.card:ℝ)-(B.card:ℝ))*((A.card:ℝ)-R s-R t+H)) := by
  classical
  intro N _ _ A B d x R s t hs hst H
  have ht : 0 < t := hs.trans hst
  have hx (m : ℕ) : 0 ≤ x m := by
    dsimp only [x]
    positivity
  have hB : B ⊆ A := Finset.filter_subset _ _
  have hxB (m : ℕ) (hm : m ∈ B) : x m = 0 := by
    have hp : m.Prime := (Finset.mem_filter.mp hm).2
    have he : (Finset.Ico 2 m).filter (fun j => j ∣ m) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj', hd⟩ := Finset.mem_filter.mp hj
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj'
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    simp [x, d, he]
  let f := fun (u : ℝ) (m : ℕ) => 1 - u / (u + x m)
  have hfB (u : ℝ) (hu : 0 < u) (m : ℕ) (hm : m ∈ B) : f u m = 0 := by
    simp [f, hxB m hm, hu.ne']
  have trim (g : ℕ → ℝ) (hg : ∀ m ∈ B, g m = 0) :
      ∑ m ∈ A \ B, g m = ∑ m ∈ A, g m := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro m hm hn
    apply hg
    by_contra hb
    exact hn (Finset.mem_sdiff.mpr ⟨hm, hb⟩)
  have hsum (u : ℝ) (hu : 0 < u) :
      ∑ m ∈ A \ B, f u m = (A.card : ℝ) - R u := by
    rw [trim (f u) (hfB u hu)]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, R]
  have hprod : ∑ m ∈ A \ B, f s m * f t m = (A.card : ℝ) - R s - R t + H := by
    rw [trim (fun m => f s m * f t m) (fun m hm => by rw [hfB s hs m hm, zero_mul])]
    calc
      _ = ∑ m ∈ A, (1 - s / (s + x m) - t / (t + x m) +
          (t * (s / (s + x m)) - s * (t / (t + x m))) / (t - s)) := by
        refine Finset.sum_congr rfl ?_
        intro m _
        have h₁ := add_pos_of_pos_of_nonneg hs (hx m)
        have h₂ := add_pos_of_pos_of_nonneg ht (hx m)
        have h₃ := sub_pos.mpr hst
        dsimp only [f]
        field_simp
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, H, R]
  have hmono (u : ℝ) (hu : 0 < u) (i j : ℕ) (hij : x i ≤ x j) : f u i ≤ f u j := by
    exact sub_le_sub_left (div_le_div_of_nonneg_left hu.le
      (add_pos_of_pos_of_nonneg hu (hx i)) (add_le_add_right hij u)) 1
  have hfg : MonovaryOn (f s) (f t) (↑(A \ B) : Set ℕ) := by
    intro i _ j _ hij
    rcases le_total (x i) (x j) with h | h
    · exact hmono s hs i j h
    · exact (hij.not_ge (hmono t ht j i h)).elim
  have h := hfg.sum_mul_sum_le_card_mul_sum
  rw [hsum s hs, hsum t ht, hprod, Finset.card_sdiff_of_subset hB,
    Nat.cast_sub (Finset.card_le_card hB)] at h
  exact h
