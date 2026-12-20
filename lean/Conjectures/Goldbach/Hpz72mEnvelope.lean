import Mathlib

theorem Conjectures.Goldbach.Hpz72mEnvelope : (by
  classical
  exact
    ∀ (n : ℕ) (p : ℕ → ℕ) (a : ℕ → ℚ) (q : ℚ),
      0 < q → q < 1 → p 0 = 0 → (∀ i < n, p i < p (i+1)) →
      (∀ i ≤ n, 0 ≤ a i) →
      let d := fun i => p (i+1) - p i
      (∀ i < n, q^(d i)*a i ≤ a (i+1) ∧ q^(d i)*a (i+1) ≤ a i) →
      let ok := fun f : ℕ → ℚ =>
        (∀ i ≤ n, f (p i) = a i) ∧
        ∀ t < p n, q*f t ≤ f (t+1) ∧ q*f (t+1) ≤ f t
      IsLeast {s : ℚ | ∃ f, ok f ∧ s = ∑ t ∈ Finset.range (p n+1), f t}
        (a n + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (d i),
          max (q^j*a i) (q^(d i-j)*a (i+1)))) := by
  classical
  intro n p a q hq0 hq1 hp0 hpinc ha
  dsimp only
  intro hcompat
  have hq_nonneg : 0 ≤ q := le_of_lt hq0
  have hq_le1 : q ≤ 1 := le_of_lt hq1
  -- Monotonicity of p on [0, n]
  have hp_mono : ∀ i j : ℕ, i ≤ j → j ≤ n → p i ≤ p j := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have h1 : p j < p (j + 1) := hpinc j (by omega)
      have h2 : p i ≤ p j := ih (by omega)
      omega
  -- Global compatibility between any two sample sites i ≤ j ≤ n
  have hcompat_global : ∀ i j : ℕ, i ≤ j → j ≤ n →
      q ^ (p j - p i) * a i ≤ a j ∧ q ^ (p j - p i) * a j ≤ a i := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hih := ih (by omega)
      have hstep := hcompat j (by omega)
      have hpij : p i ≤ p j := hp_mono i j hij (by omega)
      have hpjj : p j < p (j + 1) := hpinc j (by omega)
      have hsub : p (j + 1) - p i = (p (j + 1) - p j) + (p j - p i) := by omega
      rw [hsub, pow_add]
      constructor
      · calc q ^ (p (j + 1) - p j) * q ^ (p j - p i) * a i
            = q ^ (p (j + 1) - p j) * (q ^ (p j - p i) * a i) := by ring
          _ ≤ q ^ (p (j + 1) - p j) * a j :=
              mul_le_mul_of_nonneg_left hih.1 (pow_nonneg hq_nonneg _)
          _ ≤ a (j + 1) := hstep.1
      · calc q ^ (p (j + 1) - p j) * q ^ (p j - p i) * a (j + 1)
            = q ^ (p j - p i) * (q ^ (p (j + 1) - p j) * a (j + 1)) := by ring
          _ ≤ q ^ (p j - p i) * a j :=
              mul_le_mul_of_nonneg_left hstep.2 (pow_nonneg hq_nonneg _)
          _ ≤ a i := hih.2
  -- Symmetric compatibility using Nat.dist
  have hcompat_dist : ∀ i k : ℕ, i ≤ n → k ≤ n →
      q ^ (Nat.dist (p i) (p k)) * a k ≤ a i := by
    intro i k hi hk
    rcases le_total i k with hik | hki
    · have hle : p i ≤ p k := hp_mono i k hik hk
      have hd : Nat.dist (p i) (p k) = p k - p i := by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right hle]
      rw [hd]
      exact (hcompat_global i k hik hk).2
    · have hle : p k ≤ p i := hp_mono k i hki hi
      have hd : Nat.dist (p i) (p k) = p i - p k := Nat.dist_eq_sub_of_le_right hle
      rw [hd]
      exact (hcompat_global k i hki hi).1
  -- Partition of ∑ t ∈ range (p m + 1), g t into g (p m) + ∑ i < m, ∑ j < d i, g (p i + j)
  have hpart_aux : ∀ m : ℕ, m ≤ n → ∀ g : ℕ → ℚ,
      (∑ t ∈ Finset.range (p m), g t) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (p (i + 1) - p i), g (p i + j) := by
    intro m hm g
    induction m with
    | zero => simp [hp0]
    | succ m ih =>
      have hpm : p m < p (m + 1) := hpinc m (by omega)
      have hadd : p (m + 1) = p m + (p (m + 1) - p m) := by omega
      rw [hadd, Finset.sum_range_add, Finset.sum_range_succ, ih (by omega)]
  have hpart : ∀ g : ℕ → ℚ,
      (∑ t ∈ Finset.range (p n + 1), g t) =
        g (p n) + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (p (i + 1) - p i), g (p i + j) := by
    intro g
    rw [Finset.sum_range_succ, hpart_aux n le_rfl g, add_comm]
  -- Define optimal envelope f*
  let S : Finset ℕ := Finset.range (n + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let fstar : ℕ → ℚ := fun t => S.sup' hS (fun k => q ^ (Nat.dist t (p k)) * a k)
  have hmul_sup : ∀ (g : ℕ → ℚ) (M : ℚ), (∀ k ∈ S, q * g k ≤ M) → q * S.sup' hS g ≤ M := by
    intro g M h
    rw [← le_div_iff₀' hq0]
    exact Finset.sup'_le hS g fun k hk => (le_div_iff₀' hq0).mpr (h k hk)
  have hfstar_at_p : ∀ i ≤ n, fstar (p i) = a i := by
    intro i hi
    apply le_antisymm
    · refine Finset.sup'_le hS _ fun k hk => ?_
      exact hcompat_dist i k hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · have hiS : i ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hle := Finset.le_sup' (fun k => q ^ (Nat.dist (p i) (p k)) * a k) hiS
      simpa [Nat.dist_self] using hle
  have hpow_anti : ∀ {u v : ℕ}, u ≤ v → q ^ v ≤ q ^ u := fun huv =>
    pow_le_pow_of_le_one hq_nonneg hq_le1 huv
  have hdist_step : ∀ t x : ℕ, Nat.dist (t + 1) x ≤ Nat.dist t x + 1 ∧
      Nat.dist t x ≤ Nat.dist (t + 1) x + 1 := by
    intro t x
    simp only [Nat.dist]
    omega
  have hfstar_step : ∀ t < p n, q * fstar t ≤ fstar (t + 1) ∧ q * fstar (t + 1) ≤ fstar t := by
    intro t _ht
    constructor
    · refine hmul_sup _ _ fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : q * (q ^ Nat.dist t (p k) * a k) = q ^ (Nat.dist t (p k) + 1) * a k := by
        rw [pow_succ]; ring
      rw [h1]
      have h2 : q ^ (Nat.dist t (p k) + 1) * a k ≤ q ^ Nat.dist (t + 1) (p k) * a k :=
        mul_le_mul_of_nonneg_right (hpow_anti (hdist_step t (p k)).1) (ha k hk_le)
      exact le_trans h2 (Finset.le_sup' (fun k => q ^ (Nat.dist (t + 1) (p k)) * a k) hk)
    · refine hmul_sup _ _ fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : q * (q ^ Nat.dist (t + 1) (p k) * a k) = q ^ (Nat.dist (t + 1) (p k) + 1) * a k := by
        rw [pow_succ]; ring
      rw [h1]
      have h2 : q ^ (Nat.dist (t + 1) (p k) + 1) * a k ≤ q ^ Nat.dist t (p k) * a k :=
        mul_le_mul_of_nonneg_right (hpow_anti (hdist_step t (p k)).2) (ha k hk_le)
      exact le_trans h2 (Finset.le_sup' (fun k => q ^ (Nat.dist t (p k)) * a k) hk)
  have hfstar_gap : ∀ i < n, ∀ j < p (i + 1) - p i,
      fstar (p i + j) = max (q ^ j * a i) (q ^ (p (i + 1) - p i - j) * a (i + 1)) := by
    intro i hi j hj
    apply le_antisymm
    · refine Finset.sup'_le hS _ fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases le_or_gt k i with hki | hik
      · have hpki : p k ≤ p i := hp_mono k i hki (by omega)
        have hdist : Nat.dist (p i + j) (p k) = (p i - p k) + j := by
          simp only [Nat.dist]; omega
        rw [hdist, pow_add]
        have hle : q ^ (p i - p k) * q ^ j * a k ≤ q ^ j * a i := by
          have hc := (hcompat_global k i hki (by omega)).1
          calc q ^ (p i - p k) * q ^ j * a k = q ^ j * (q ^ (p i - p k) * a k) := by ring
            _ ≤ q ^ j * a i := mul_le_mul_of_nonneg_left hc (pow_nonneg hq_nonneg j)
        exact le_trans hle (le_max_left _ _)
      · have hi1k : i + 1 ≤ k := by omega
        have hpi1k : p (i + 1) ≤ p k := hp_mono (i + 1) k hi1k hkn
        have hpi1 : p i < p (i + 1) := hpinc i hi
        have hdist : Nat.dist (p i + j) (p k) = (p k - p (i + 1)) + (p (i + 1) - p i - j) := by
          simp only [Nat.dist]; omega
        rw [hdist, pow_add]
        have hle : q ^ (p k - p (i + 1)) * q ^ (p (i + 1) - p i - j) * a k ≤
            q ^ (p (i + 1) - p i - j) * a (i + 1) := by
          have hc := (hcompat_global (i + 1) k hi1k hkn).2
          calc q ^ (p k - p (i + 1)) * q ^ (p (i + 1) - p i - j) * a k
              = q ^ (p (i + 1) - p i - j) * (q ^ (p k - p (i + 1)) * a k) := by ring
            _ ≤ q ^ (p (i + 1) - p i - j) * a (i + 1) :=
                mul_le_mul_of_nonneg_left hc (pow_nonneg hq_nonneg _)
        exact le_trans hle (le_max_right _ _)
    · refine max_le ?_ ?_
      · have hiS : i ∈ S := Finset.mem_range.mpr (by omega)
        have hle := Finset.le_sup' (fun k => q ^ (Nat.dist (p i + j) (p k)) * a k) hiS
        have hdist : Nat.dist (p i + j) (p i) = j := by simp only [Nat.dist]; omega
        rwa [hdist] at hle
      · have hi1S : i + 1 ∈ S := Finset.mem_range.mpr (by omega)
        have hle := Finset.le_sup' (fun k => q ^ (Nat.dist (p i + j) (p k)) * a k) hi1S
        have hpi1 : p i < p (i + 1) := hpinc i hi
        have hdist : Nat.dist (p i + j) (p (i + 1)) = p (i + 1) - p i - j := by
          simp only [Nat.dist]; omega
        rwa [hdist] at hle
  -- Prove IsLeast: membership (witness fstar) and lowerBound
  refine ⟨?_, ?_⟩
  · refine ⟨fstar, ⟨hfstar_at_p, hfstar_step⟩, ?_⟩
    rw [hpart fstar, hfstar_at_p n le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact (hfstar_gap i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).symm
  · rintro s ⟨f, ⟨hf_p, hf_step⟩, rfl⟩
    have hf_chain : ∀ (s0 k : ℕ), s0 + k ≤ p n →
        q ^ k * f s0 ≤ f (s0 + k) ∧ q ^ k * f (s0 + k) ≤ f s0 := by
      intro s0 k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hih := ih (by omega)
        have hst := hf_step (s0 + k) (by omega)
        have heq : s0 + (k + 1) = (s0 + k) + 1 := by omega
        rw [heq, pow_succ]
        constructor
        · calc q ^ k * q * f s0 = q * (q ^ k * f s0) := by ring
            _ ≤ q * f (s0 + k) := mul_le_mul_of_nonneg_left hih.1 hq_nonneg
            _ ≤ f (s0 + k + 1) := hst.1
        · calc q ^ k * q * f (s0 + k + 1) = q ^ k * (q * f (s0 + k + 1)) := by ring
            _ ≤ q ^ k * f (s0 + k) := mul_le_mul_of_nonneg_left hst.2 (pow_nonneg hq_nonneg k)
            _ ≤ f s0 := hih.2
    rw [hpart f, hf_p n le_rfl]
    refine add_le_add le_rfl ?_
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hjd : j < p (i + 1) - p i := Finset.mem_range.mp hj
    have hpi1 : p i < p (i + 1) := hpinc i hin
    have hpi1_le : p (i + 1) ≤ p n := hp_mono (i + 1) n (by omega) le_rfl
    refine max_le ?_ ?_
    · have h1 := (hf_chain (p i) j (by omega)).1
      rwa [hf_p i (by omega)] at h1
    · have h2 := (hf_chain (p i + j) (p (i + 1) - p i - j) (by omega)).2
      have hsum : p i + j + (p (i + 1) - p i - j) = p (i + 1) := by omega
      rw [hsum, hf_p (i + 1) (by omega)] at h2
      exact h2
