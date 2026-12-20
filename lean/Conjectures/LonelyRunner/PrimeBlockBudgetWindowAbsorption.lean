import Mathlib
import Conjectures.LonelyRunner.BudgetThreshold
import Conjectures.LonelyRunner.CommonSafeTime

theorem Conjectures.LonelyRunner.PrimeBlockBudgetWindowAbsorption : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    (∀ N : ℕ, 20 ≤ N →
      let c := 2 * N / 5
      let K := ⌈2 * ((c : ℝ) - 1) / ((N : ℝ) - 2 * (c : ℝ))⌉₊
      2 ≤ c ∧ 2 * c < N ∧ K ≤ 4 ∧ (c : ℝ) * (2 / (N : ℝ)) * (K : ℝ) ≤ 16 / 5) ∧
    (∀ (N p : ℕ), 20 ≤ N → p.Prime → N ^ 2 < p →
      ∀ v : Fin (N - 1) → ℕ, Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5 →
      (∀ s L : ℝ, 0 ≤ s → 0 < L →
        (∀ i, p ∣ v i → (16 : ℝ) / 5 ≤ (v i : ℝ) * L) →
        (∀ t ∈ Set.Icc s (s + L), ∀ j, ¬ p ∣ v j → 1 / (N : ℝ) ≤ ρ ((v j : ℝ) * t)) →
        ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)) ∧
      (∀ D M₀ V₁ : ℕ, 2 ≤ D → D < N → 0 < M₀ → 0 < V₁ →
        (∀ i, p ∣ v i → M₀ ≤ v i) →
        (∀ j, ¬ p ∣ v j → v j ≤ V₁ ∧ ¬ D ∣ v j) →
        8 * N * D * V₁ ≤ 5 * (N - D) * M₀ →
        ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)) ∧
      (∀ M₀ v₁ V₁ : ℕ, 0 < M₀ → 0 < v₁ → 0 < V₁ →
        (∀ i, p ∣ v i → M₀ ≤ v i) →
        (∀ j, ¬ p ∣ v j → v₁ ≤ v j ∧ v j ≤ V₁) →
        (16 : ℝ) / (5 * (M₀ : ℝ)) ≤
          ((N : ℝ) - 1) / ((N : ℝ) * (V₁ : ℝ)) - 1 / ((N : ℝ) * (v₁ : ℝ)) →
        ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)))) := by
  classical
  intro ρ
  constructor
  · intro N hN
    intro c K
    have hc_eq : c = 2 * N / 5 := rfl
    have hK_eq : K = ⌈2 * ((c : ℝ) - 1) / ((N : ℝ) - 2 * (c : ℝ))⌉₊ := rfl
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hc2 : 2 ≤ c := by rw [hc_eq]; omega
    have hc2N : 2 * c < N := by rw [hc_eq]; omega
    have h5c : 5 * c ≤ 2 * N := by
      rw [hc_eq]
      have hdm := Nat.div_mul_le_self (2 * N) 5
      omega
    have hcR : 5 * (c : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h5c
    have hden : 0 < (N : ℝ) - 2 * (c : ℝ) := by linarith
    have hK4 : K ≤ 4 := by
      rw [hK_eq, Nat.ceil_le]
      push_cast
      rw [div_le_iff₀ hden]
      nlinarith [hcR]
    have hK4R : (K : ℝ) ≤ 4 := by exact_mod_cast hK4
    have hbud : (c : ℝ) * (2 / (N : ℝ)) * (K : ℝ) ≤ 16 / 5 := by
      have h1 : (c : ℝ) * (2 / (N : ℝ)) * (K : ℝ) = 2 * (c : ℝ) * (K : ℝ) / (N : ℝ) := by
        field_simp
      rw [h1, div_le_iff₀ hNpos]
      have hcR2 : (c : ℝ) ≤ 2 * (N : ℝ) / 5 := by linarith
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have hcnn : (0 : ℝ) ≤ (c : ℝ) := by positivity
      nlinarith [hcR2, hK4R, hKnn, hcnn]
    exact ⟨hc2, hc2N, hK4, hbud⟩
  · intro N p hN hp hNp v hv hvpos hcard
    have hm2 : 2 ≤ 2 * N / 5 := by omega
    have hm2N : 2 * (2 * N / 5) < N := by omega
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN20R : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    -- 1-Lipschitz helper for rho
    have rho_le_abs : ∀ (x : ℝ) (k : ℤ), ρ x ≤ |x - (k : ℝ)| := by
      intro x k
      have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
      have hf1 : Int.fract x < 1 := Int.fract_lt_one x
      have hfrac : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
      rcases le_or_gt k ⌊x⌋ with h | h
      · have hk : (k : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h
        calc ρ x ≤ Int.fract x := min_le_left _ _
          _ = x - (⌊x⌋ : ℝ) := hfrac
          _ ≤ x - (k : ℝ) := by linarith
          _ ≤ |x - (k : ℝ)| := le_abs_self _
      · have hk : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by
          have h' : ⌊x⌋ + 1 ≤ k := by omega
          exact_mod_cast h'
        calc ρ x ≤ 1 - Int.fract x := min_le_right _ _
          _ = (⌊x⌋ : ℝ) + 1 - x := by rw [hfrac]; ring
          _ ≤ (k : ℝ) - x := by linarith
          _ ≤ |(k : ℝ) - x| := le_abs_self _
          _ = |x - (k : ℝ)| := abs_sub_comm _ _
    have rho_lip : ∀ x y : ℝ, ρ x ≤ ρ y + |x - y| := by
      intro x y
      rcases le_or_gt (Int.fract y) (1 / 2) with h | h
      · have hy : ρ y = |y - (⌊y⌋ : ℝ)| := by
          have h1 : min (Int.fract y) (1 - Int.fract y) = Int.fract y := min_eq_left (by linarith)
          have hfrac : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
          calc ρ y = min (Int.fract y) (1 - Int.fract y) := rfl
            _ = Int.fract y := h1
            _ = y - (⌊y⌋ : ℝ) := hfrac
            _ = |y - (⌊y⌋ : ℝ)| := (abs_of_nonneg (by linarith [Int.fract_nonneg y])).symm
        calc ρ x ≤ |x - (⌊y⌋ : ℝ)| := rho_le_abs x ⌊y⌋
          _ ≤ |x - y| + |y - (⌊y⌋ : ℝ)| := by
              have hsplit : x - (⌊y⌋ : ℝ) = (x - y) + (y - (⌊y⌋ : ℝ)) := by ring
              rw [hsplit]
              exact abs_add_le _ _
          _ = ρ y + |x - y| := by rw [hy]; ring
      · have hy : ρ y = |y - ((⌊y⌋ : ℝ) + 1)| := by
          have h1 : min (Int.fract y) (1 - Int.fract y) = 1 - Int.fract y := min_eq_right (by linarith)
          have hfrac : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
          have hneg : y - ((⌊y⌋ : ℝ) + 1) = -(1 - Int.fract y) := by rw [hfrac]; ring
          calc ρ y = min (Int.fract y) (1 - Int.fract y) := rfl
            _ = 1 - Int.fract y := h1
            _ = |y - ((⌊y⌋ : ℝ) + 1)| := by
                rw [hneg, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one y])]
        calc ρ x ≤ |x - ((⌊y⌋ : ℝ) + 1)| := by
              have := rho_le_abs x (⌊y⌋ + 1)
              push_cast at this
              exact this
          _ ≤ |x - y| + |y - ((⌊y⌋ : ℝ) + 1)| := by
              have hsplit : x - ((⌊y⌋ : ℝ) + 1) = (x - y) + (y - ((⌊y⌋ : ℝ) + 1)) := by ring
              rw [hsplit]
              exact abs_add_le _ _
          _ = ρ y + |x - y| := by rw [hy]; ring
    have hA : ∀ s L : ℝ, 0 ≤ s → 0 < L →
        (∀ i, p ∣ v i → (16 : ℝ) / 5 ≤ (v i : ℝ) * L) →
        (∀ t ∈ Set.Icc s (s + L), ∀ j, ¬ p ∣ v j → 1 / (N : ℝ) ≤ ρ ((v j : ℝ) * t)) →
        ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t) := by
      intro s L hs hL hbud hsafe
      let S0 : Finset (Fin (N - 1)) := Finset.univ.filter (fun i => p ∣ v i)
      let S1 : Finset (Fin (N - 1)) := Finset.univ.filter (fun i => ¬ p ∣ v i)
      have hcard0 : S0.card = 2 * N / 5 := hcard
      have hcard1 : S1.card = N - 1 - 2 * N / 5 := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (N - 1))))
          (p := fun i => p ∣ v i)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        dsimp only [S0, S1]
        omega
      let e0 : Fin (2 * N / 5) ≃ S0 := (Fintype.equivFinOfCardEq (by simp [hcard0])).symm
      let e1 : Fin (N - 1 - 2 * N / 5) ≃ S1 := (Fintype.equivFinOfCardEq (by simp [hcard1])).symm
      let w : Fin (2 * N / 5) → ℝ := fun j => (v (e0 j).val : ℝ)
      let z : Fin (2 * N / 5) → ℝ := fun _ => 0
      let v1 : Fin (N - 1 - 2 * N / 5) → ℝ := fun i => (v (e1 i).val : ℝ)
      have hposw : ∀ j, 0 < w j := fun j => by
        dsimp only [w]; exact_mod_cast hvpos (e0 j).val
      have hposv1 : ∀ i, 0 < v1 i := fun i => by
        dsimp only [v1]; exact_mod_cast hvpos (e1 i).val
      have hsafe1 : ∀ t ∈ Set.Icc s (s + L), ∀ i, 1 / (N : ℝ) ≤ ρ (v1 i * t) := by
        intro t ht i
        have hnot : ¬ p ∣ v (e1 i).val := by
          have hmem := (e1 i).property
          simpa [S1] using (Finset.mem_filter.mp hmem).2
        have := hsafe t ht (e1 i).val hnot
        simpa [v1] using this
      have hβnonneg : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
      have hβle : 2 / (N : ℝ) ≤ 1 / 10 := by
        rw [div_le_iff₀ hNposR]
        linarith
      have hUbound : ∀ y : ℝ, (16 : ℝ) / 5 ≤ y →
          (2 / (N : ℝ)) * (⌊y⌋ : ℤ) + min (Int.fract y) (2 / (N : ℝ)) ≤
            (5 / 4) * (2 / (N : ℝ)) * y := by
        intro y hy
        have hle3 : (3 : ℤ) ≤ ⌊y⌋ := by
          rw [Int.le_floor]
          push_cast
          linarith
        have hfr0 : 0 ≤ Int.fract y := Int.fract_nonneg y
        have hfr1 : Int.fract y < 1 := Int.fract_lt_one y
        have hyeq : y = (⌊y⌋ : ℝ) + Int.fract y := by rw [Int.fract]; ring
        by_cases hk3 : ⌊y⌋ = 3
        · have hz : (1 / 10 : ℝ) ≤ Int.fract y := by
            rw [hyeq, hk3] at hy
            push_cast at hy
            linarith
          have hmin : min (Int.fract y) (2 / (N : ℝ)) = 2 / (N : ℝ) :=
            min_eq_right (le_trans hβle hz)
          rw [hmin, hk3]
          push_cast
          nlinarith [hβnonneg, hy]
        · have hk4 : (4 : ℤ) ≤ ⌊y⌋ := by omega
          have hminle : min (Int.fract y) (2 / (N : ℝ)) ≤ 2 / (N : ℝ) := min_le_right _ _
          have hk4R : (4 : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hk4
          have hky : (⌊y⌋ : ℝ) ≤ y := by
            calc (⌊y⌋ : ℝ) ≤ (⌊y⌋ : ℝ) + Int.fract y := le_add_of_nonneg_right hfr0
              _ = y := hyeq.symm
          nlinarith [hminle, hβnonneg, hk4R, hky]
      have hbudget : (∑ j : Fin (2 * N / 5),
          ((2 / (N : ℝ)) * (⌊w j * L⌋ : ℤ) + min (Int.fract (w j * L)) (2 / (N : ℝ))) / w j) ≤ L := by
        have hterm : ∀ j : Fin (2 * N / 5),
            ((2 / (N : ℝ)) * (⌊w j * L⌋ : ℤ) + min (Int.fract (w j * L)) (2 / (N : ℝ))) / w j
              ≤ (5 / 4) * (2 / (N : ℝ)) * L := by
          intro j
          have hwposR : (0 : ℝ) < w j := hposw j
          have hy : (16 : ℝ) / 5 ≤ w j * L := by
            have h := hbud (e0 j).val (Finset.mem_filter.mp (e0 j).property).2
            simpa [w] using h
          have h1 := hUbound (w j * L) hy
          have h2 := div_le_div_of_nonneg_right h1 hwposR.le
          have h3 : ((5 / 4) * (2 / (N : ℝ)) * (w j * L)) / w j = (5 / 4) * (2 / (N : ℝ)) * L := by
            field_simp
          linarith
        calc (∑ j : Fin (2 * N / 5),
              ((2 / (N : ℝ)) * (⌊w j * L⌋ : ℤ) + min (Int.fract (w j * L)) (2 / (N : ℝ))) / w j)
            ≤ ∑ j : Fin (2 * N / 5), (5 / 4) * (2 / (N : ℝ)) * L :=
              Finset.sum_le_sum (fun j _ => hterm j)
          _ = ((2 * N / 5 : ℕ) : ℝ) * ((5 / 4) * (2 / (N : ℝ)) * L) := by simp
          _ ≤ L := by
              have h5m : 5 * (2 * N / 5) ≤ 2 * N := by
                have hdm := Nat.div_mul_le_self (2 * N) 5
                omega
              have h5mR : 5 * ((2 * N / 5 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h5m
              have hcoef : ((2 * N / 5 : ℕ) : ℝ) * (5 / 4) * (2 / (N : ℝ)) ≤ 1 := by
                have hEq : ((2 * N / 5 : ℕ) : ℝ) * (5 / 4) * (2 / (N : ℝ)) =
                    5 * ((2 * N / 5 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
                  field_simp
                  ring
                rw [hEq, div_le_one (by linarith)]
                linarith
              calc ((2 * N / 5 : ℕ) : ℝ) * ((5 / 4) * (2 / (N : ℝ)) * L)
                  = (((2 * N / 5 : ℕ) : ℝ) * (5 / 4) * (2 / (N : ℝ))) * L := by ring
                _ ≤ 1 * L := mul_le_mul_of_nonneg_right hcoef (le_of_lt hL)
                _ = L := one_mul L
      have hCST := Conjectures.LonelyRunner.CommonSafeTime N (2 * N / 5) hm2 hm2N s L v1 w z
        hs hL hposv1 hposw hsafe1 hbudget
      obtain ⟨t, htIcc, htpos, htsafe1, htsafew⟩ := hCST
      refine ⟨t, htpos, fun i => ?_⟩
      by_cases hi : p ∣ v i
      · have hmem : i ∈ S0 := by
          dsimp only [S0]
          simp [hi]
        let j : Fin (2 * N / 5) := e0.symm ⟨i, hmem⟩
        have hj : (e0 j).val = i := by
          dsimp only [j]
          rw [Equiv.apply_symm_apply]
        have h := htsafew j
        have hwj : w j = (v i : ℝ) := by dsimp only [w]; rw [hj]
        have hzj : z j = 0 := rfl
        rw [hwj, hzj, add_zero] at h
        exact h
      · have hmem : i ∈ S1 := by
          dsimp only [S1]
          simp [hi]
        let k : Fin (N - 1 - 2 * N / 5) := e1.symm ⟨i, hmem⟩
        have hk : (e1 k).val = i := by
          dsimp only [k]
          rw [Equiv.apply_symm_apply]
        have h := htsafe1 k
        have hvk : v1 k = (v i : ℝ) := by dsimp only [v1]; rw [hk]
        rw [hvk] at h
        exact h
    refine ⟨hA, ?_, ?_⟩
    · -- Part 3 (window centered at 1/D)
      intro D M₀ V₁ hD hDN hM0 hV1 hM hV hineq
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hV1posR : (0 : ℝ) < (V₁ : ℝ) := by exact_mod_cast hV1
      have hM0posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0
      have hV1ne : (V₁ : ℝ) ≠ 0 := ne_of_gt hV1posR
      have hNDpos : (0 : ℝ) < (N : ℝ) - (D : ℝ) := by
        have h' : (D : ℝ) < (N : ℝ) := by exact_mod_cast hDN
        linarith
      let L : ℝ := 2 * ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ))
      let s : ℝ := 1 / (D : ℝ) - ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ))
      have hLpos : 0 < L := by
        dsimp only [L]
        apply div_pos
        · linarith
        · positivity
      have hs : 0 ≤ s := by
        dsimp only [s]
        have hden : (0 : ℝ) < (D : ℝ) * (N : ℝ) * (V₁ : ℝ) := by positivity
        have hVD : (1 : ℝ) ≤ (V₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ V₁)
        have h1 : (N : ℝ) - (D : ℝ) ≤ (N : ℝ) * (V₁ : ℝ) := by nlinarith
        have h2 : ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) ≤ 1 / (D : ℝ) := by
          rw [div_le_iff₀ hden]
          have hmul : (1 / (D : ℝ)) * ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) = (N : ℝ) * (V₁ : ℝ) := by
            field_simp
          rw [hmul]
          exact h1
        linarith
      refine hA s L hs hLpos ?_ ?_
      · -- budget for divisible
        intro i hi
        have hMle : (M₀ : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hM i hi
        have hNDcast : ((N - D : ℕ) : ℝ) = (N : ℝ) - (D : ℝ) := Nat.cast_sub (le_of_lt hDN)
        have hineqR : 8 * (N : ℝ) * (D : ℝ) * (V₁ : ℝ) ≤ 5 * ((N : ℝ) - (D : ℝ)) * (M₀ : ℝ) := by
          have h2 : ((5 * (N - D) * M₀ : ℕ) : ℝ) = 5 * ((N : ℝ) - (D : ℝ)) * (M₀ : ℝ) := by
            push_cast
            rw [hNDcast]
          rw [← h2]
          exact_mod_cast hineq
        have hLdef : L = 2 * ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) := rfl
        have hML : (16 : ℝ) / 5 ≤ (M₀ : ℝ) * L := by
          rw [hLdef]
          have h2 : (M₀ : ℝ) * (2 * ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)))
              = 2 * (M₀ : ℝ) * ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) := by ring
          rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) * (N : ℝ) * (V₁ : ℝ))]
          nlinarith [hineqR]
        have hLnonneg : 0 ≤ L := le_of_lt hLpos
        have hstep : (M₀ : ℝ) * L ≤ (v i : ℝ) * L := by
          exact mul_le_mul_of_nonneg_right hMle hLnonneg
        linarith
      · -- safety in the window
        intro t ht j hnot
        have hnotp : ¬ p ∣ v j := hnot
        have hVj := hV j hnot
        have hvle : (v j : ℝ) ≤ (V₁ : ℝ) := by exact_mod_cast hVj.1
        have hndvd : ¬ D ∣ v j := hVj.2
        -- t is within (N-D)/(D N V1) of 1/D
        have hdt : |t - 1 / (D : ℝ)| ≤ ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) := by
          have hsdef : s = 1 / (D : ℝ) - ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) := rfl
          have ht1 : s ≤ t := ht.1
          have ht2 : t ≤ s + L := ht.2
          have hLdef : L = 2 * ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) := rfl
          rw [abs_le]
          constructor
          · rw [hsdef] at ht1
            linarith
          · rw [hsdef] at ht2
            rw [hLdef] at ht2
            have hL2 : 2 * ((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ)) =
                2 * (((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ))) := by ring
            linarith
        -- rho at v/D is at least 1/D
        have hrhoD : 1 / (D : ℝ) ≤ ρ ((v j : ℝ) / (D : ℝ)) := by
          set q := v j / D
          set m := v j % D
          have hvm : D * q + m = v j := Nat.div_add_mod (v j) D
          have hcast : (v j : ℝ) = (D : ℝ) * (q : ℝ) + (m : ℝ) := by
            rw [← hvm]
            push_cast
            ring
          have hdivq : (v j : ℝ) / (D : ℝ) = (q : ℝ) + (m : ℝ) / (D : ℝ) := by
            rw [hcast]
            field_simp
          have hm_ne : m ≠ 0 := by
            intro h0
            exact hndvd (Nat.dvd_of_mod_eq_zero h0)
          have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
          have hmlt : m < D := Nat.mod_lt _ (by omega)
          have hmRD : (m : ℝ) < (D : ℝ) := by exact_mod_cast hmlt
          have hfrac : Int.fract ((q : ℝ) + (m : ℝ) / (D : ℝ)) = (m : ℝ) / (D : ℝ) := by
            have hqcast : (q : ℝ) = ((q : ℤ) : ℝ) := by simp
            rw [hqcast, add_comm, Int.fract_add_intCast, Int.fract_eq_self]
            exact ⟨by positivity, by rw [div_lt_one hDposR]; exact hmRD⟩
          have hrho : ρ ((q : ℝ) + (m : ℝ) / (D : ℝ)) =
              min ((m : ℝ) / (D : ℝ)) (1 - (m : ℝ) / (D : ℝ)) := by
            dsimp only [ρ]
            rw [hfrac]
          rw [hdivq, hrho]
          apply le_min
          · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
            exact div_le_div_of_nonneg_right hm1 hDposR.le
          · rw [le_sub_iff_add_le]
            have hsum : 1 / (D : ℝ) + (m : ℝ) / (D : ℝ) = ((m : ℝ) + 1) / (D : ℝ) := by
              field_simp
              ring
            rw [hsum, div_le_one hDposR]
            have hmD : m + 1 ≤ D := hmlt
            have : (m : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hmD
            linarith
        -- lipschitz gives safety
        have hlip := rho_lip ((v j : ℝ) / (D : ℝ)) ((v j : ℝ) * t)
        have hdiff : |(v j : ℝ) / (D : ℝ) - (v j : ℝ) * t| = (v j : ℝ) * |t - 1 / (D : ℝ)| := by
          have h1 : (v j : ℝ) / (D : ℝ) - (v j : ℝ) * t = -((v j : ℝ) * (t - 1 / (D : ℝ))) := by
            field_simp
            ring
          rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v j : ℝ))]
        have hrupper : (v j : ℝ) * |t - 1 / (D : ℝ)| ≤ ((N : ℝ) - (D : ℝ)) / ((N : ℝ) * (D : ℝ)) := by
          calc (v j : ℝ) * |t - 1 / (D : ℝ)|
              ≤ (V₁ : ℝ) * (((N : ℝ) - (D : ℝ)) / ((D : ℝ) * (N : ℝ) * (V₁ : ℝ))) :=
                mul_le_mul hvle hdt (abs_nonneg _) (by positivity)
            _ = ((N : ℝ) - (D : ℝ)) / ((N : ℝ) * (D : ℝ)) := by
                field_simp
        have hsub : ((N : ℝ) - (D : ℝ)) / ((N : ℝ) * (D : ℝ)) = 1 / (D : ℝ) - 1 / (N : ℝ) := by
          field_simp
        linarith [hlip, hrhoD, hrupper, hsub, hdiff]
    · -- Part 4
      intro M₀ v₁ V₁ hM0 hv1 hV1 hM hV hineq
      have hM0posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0
      have hv1posR : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast hv1
      have hV1posR : (0 : ℝ) < (V₁ : ℝ) := by exact_mod_cast hV1
      let L : ℝ := ((N : ℝ) - 1) / ((N : ℝ) * (V₁ : ℝ)) - 1 / ((N : ℝ) * (v₁ : ℝ))
      let s : ℝ := 1 / ((N : ℝ) * (v₁ : ℝ))
      have hs : 0 ≤ s := by dsimp only [s]; positivity
      have hLpos : 0 < L := by
        have hpos : (0 : ℝ) < (16 : ℝ) / (5 * (M₀ : ℝ)) := by positivity
        have hL : L = ((N : ℝ) - 1) / ((N : ℝ) * (V₁ : ℝ)) - 1 / ((N : ℝ) * (v₁ : ℝ)) := rfl
        rw [hL]
        exact lt_of_lt_of_le hpos hineq
      refine hA s L hs hLpos ?_ ?_
      · intro i hi
        have hMle : (M₀ : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hM i hi
        have h' : (16 : ℝ) / (5 * (M₀ : ℝ)) ≤ L := hineq
        have hmul := mul_le_mul_of_nonneg_left h' (le_of_lt hM0posR)
        have hsimp : (M₀ : ℝ) * ((16 : ℝ) / (5 * (M₀ : ℝ))) = 16 / 5 := by
          field_simp
        have hML : (16 : ℝ) / 5 ≤ (M₀ : ℝ) * L := by linarith
        have hstep : (M₀ : ℝ) * L ≤ (v i : ℝ) * L :=
          mul_le_mul_of_nonneg_right hMle (le_of_lt hLpos)
        linarith
      · intro t ht j hnot
        have hVj := hV j hnot
        have hvle : (v j : ℝ) ≤ (V₁ : ℝ) := by exact_mod_cast hVj.2
        have hvge : (v₁ : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hVj.1
        have ht_lo : s ≤ t := ht.1
        have ht_hi : t ≤ ((N : ℝ) - 1) / ((N : ℝ) * (V₁ : ℝ)) := by
          have ht2 : t ≤ s + L := ht.2
          have hsum : s + L = ((N : ℝ) - 1) / ((N : ℝ) * (V₁ : ℝ)) := by
            dsimp only [s, L]
            ring
          linarith
        have hx_lo : (1 : ℝ) / (N : ℝ) ≤ (v j : ℝ) * t := by
          have h1 : (1 : ℝ) / (N : ℝ) = (v₁ : ℝ) * s := by
            dsimp only [s]
            field_simp
          rw [h1]
          exact mul_le_mul hvge ht_lo (by positivity) (le_trans (le_of_lt hv1posR) hvge)
        have htpos : 0 < t := lt_of_lt_of_le (by dsimp only [s]; positivity : (0 : ℝ) < s) ht_lo
        have hx_hi : (v j : ℝ) * t ≤ ((N : ℝ) - 1) / (N : ℝ) := by
          calc (v j : ℝ) * t ≤ (V₁ : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) * (V₁ : ℝ))) := by
                exact mul_le_mul hvle ht_hi (le_of_lt htpos) (le_of_lt hV1posR)
            _ = ((N : ℝ) - 1) / (N : ℝ) := by
                field_simp
        have hlt1 : (v j : ℝ) * t < 1 := by
          have h' : ((N : ℝ) - 1) / (N : ℝ) < 1 := by
            rw [div_lt_one hNposR]
            linarith
          linarith
        have hx0 : 0 ≤ (v j : ℝ) * t := le_trans (by positivity) hx_lo
        have hfrac : Int.fract ((v j : ℝ) * t) = (v j : ℝ) * t := by
          rw [Int.fract_eq_self]
          exact ⟨hx0, hlt1⟩
        dsimp only [ρ]
        rw [hfrac]
        apply le_min
        · exact hx_lo
        · have h1' : (1 : ℝ) - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
            field_simp
            ring
          linarith [hx_hi, h1']
