import Mathlib

theorem Conjectures.Goldbach.ZparKsKuznetsovAndRamanujanOrth : (by
  classical
  exact (
(let thetaKS : ℚ := 7 / 64;
    let addChar : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ));
    let ramanujanSum : ℕ → ℕ → ℂ := fun q m =>
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        addChar (((a * m : ℕ) : ℝ) / (q : ℝ));
    let etaPVRel : ℝ → ℝ := fun γ => max 0 (min 1 (2 - 2 * γ));
    ((1 : ℚ) / 4 - thetaKS ^ 2 = 975 / 4096) ∧
    (2 * thetaKS = 7 / 32) ∧
    (((1 : ℚ) / 2 - 1 / 2 < 2 * thetaKS) ∧
     ((4 : ℚ) / 7 - 1 / 2 < 2 * thetaKS) ∧
     ((7 : ℚ) / 12 - 1 / 2 < 2 * thetaKS) ∧
     ((66 : ℚ) / 107 - 1 / 2 < 2 * thetaKS)) ∧
    (∀ θ : ℚ, (θ - 1 / 2 - 2 * thetaKS > 0 ↔ θ > 23 / 32)) ∧
    (∀ α : ℚ, (1 / 2 - α - 2 * thetaKS > 0 ↔ α < 9 / 32)) ∧
    (∀ α θd : ℝ, α < 1 / 2 → θd ≤ 1 →
      (0 ≤ max 0 (α + (θd - 1) / 2) ∧
       2 * ((7 : ℝ) / 64) * max 0 (α + (θd - 1) / 2) < 2 * ((7 : ℝ) / 64))) ∧
    (∀ m : ℕ, ramanujanSum 1 m = 1) ∧
    (∀ q : ℕ, 2 ≤ q → ∑ m ∈ Finset.range q, ramanujanSum q m = 0) ∧
    (∀ q₁ q₂ : ℕ, 0 < q₁ → 0 < q₂ → q₁ ≠ q₂ →
      ∑ m ∈ Finset.range (q₁ * q₂), ramanujanSum q₁ m * ramanujanSum q₂ m = 0) ∧
    (∀ γ : ℝ, γ ≤ 1 / 2 → etaPVRel γ = 1) ∧
    (∀ γ ηstar : ℝ, 1 / 2 < γ → γ ≤ 1 → 0 < ηstar →
      (etaPVRel γ < ηstar ↔ γ > 1 - ηstar / 2)) ∧
    (((49 : ℝ) / 100) / ((999 : ℝ) / 1000) < 1 / 2 ∧
      etaPVRel (((49 : ℝ) / 100) / ((999 : ℝ) / 1000)) = 1) ∧
    (etaPVRel (((1 : ℝ) - 495 / 1000) / ((999 : ℝ) / 1000)) = 988 / 999 ∧
      (988 : ℝ) / 999 > 81 / 100))
)) := by
  classical
  intro thetaKS addChar ramanujanSum etaPVRel
  have hgeom : ∀ k N : ℕ, 0 < N → ¬ (N ∣ k) →
      ∑ m ∈ Finset.range N, addChar (((k * m : ℕ) : ℝ) / (N : ℝ)) = 0 := by
    intro k N hN hndvd
    let z : ℂ := addChar ((k : ℝ) / (N : ℝ))
    have hpow : ∀ m : ℕ, addChar (((k * m : ℕ) : ℝ) / (N : ℝ)) = z ^ m := by
      intro m
      dsimp only [addChar, z]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hzN : z ^ N = 1 := by
      dsimp only [z, addChar]
      rw [← Complex.exp_nat_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      rw [show (N : ℂ) * (2 * ↑Real.pi * Complex.I * ((k : ℝ) / (N : ℝ) : ℝ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hN_ne]]
      exact Complex.exp_eq_one_iff.mpr ⟨(k : ℤ), by push_cast; ring⟩
    have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp only [z, addChar] at hz1
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (k : ℂ) / (N : ℂ) = (j : ℂ) := by
        have h1 : (2 * ↑Real.pi * Complex.I : ℂ) * ((k : ℂ) / (N : ℂ)) =
            (2 * ↑Real.pi * Complex.I : ℂ) * (j : ℂ) := by
          push_cast at hj
          linear_combination hj
        exact mul_left_cancel₀ h2piI h1
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hmul : (k : ℂ) = (j : ℂ) * (N : ℂ) := by
        have := congr_arg (fun w : ℂ => w * (N : ℂ)) hdiv
        simp only [div_mul_cancel₀ _ hN_ne] at this
        exact this
      have hmul_int : (k : ℤ) = j * (N : ℤ) := by exact_mod_cast hmul
      have hj_nn : 0 ≤ j := by
        have hN_pos : (0 : ℤ) < (N : ℤ) := by omega
        have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      exact hndvd ⟨j.toNat, by zify; rw [Int.toNat_of_nonneg hj_nn]; linarith⟩
    have hsum : ∑ m ∈ Finset.range N, z ^ m = 0 := by
      rw [geom_sum_eq hz_ne N, hzN, sub_self, zero_div]
    calc
      ∑ m ∈ Finset.range N, addChar (((k * m : ℕ) : ℝ) / (N : ℝ))
          = ∑ m ∈ Finset.range N, z ^ m := Finset.sum_congr rfl fun m _ => hpow m
      _ = 0 := hsum
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [thetaKS]; norm_num
  · dsimp only [thetaKS]; norm_num
  · dsimp only [thetaKS]; norm_num
  · dsimp only [thetaKS]; norm_num
  · dsimp only [thetaKS]; norm_num
  · dsimp only [thetaKS]; norm_num
  · intro θ; dsimp only [thetaKS]; constructor <;> intro h <;> linarith
  · intro α; dsimp only [thetaKS]; constructor <;> intro h <;> linarith
  · intro α θd hα hθ
    refine ⟨le_max_left 0 _, ?_⟩
    have hlt : max 0 (α + (θd - 1) / 2) < 1 := max_lt (by norm_num) (by linarith)
    linarith
  · intro m
    dsimp only [ramanujanSum, addChar]
    simp
  · intro q hq
    dsimp only [ramanujanSum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hndvd : ¬ q ∣ a := by
      intro hd
      have h1 : q ∣ Nat.gcd a q := Nat.dvd_gcd hd (dvd_refl q)
      rw [ha.2.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1
      omega
    exact hgeom a q (by omega) hndvd
  · intro q₁ q₂ hq1 hq2 hne
    dsimp only [ramanujanSum]
    have hprod_eq : ∀ m : ℕ,
        (∑ a ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
            addChar (((a * m : ℕ) : ℝ) / (q₁ : ℝ))) *
        (∑ b ∈ (Finset.range q₂).filter (fun b => Nat.Coprime b q₂),
            addChar (((b * m : ℕ) : ℝ) / (q₂ : ℝ))) =
        ∑ a ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
          ∑ b ∈ (Finset.range q₂).filter (fun b => Nat.Coprime b q₂),
            addChar ((((a * q₂ + b * q₁) * m : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
      intro m
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [addChar]
      rw [← Complex.exp_add]
      congr 1
      have hq1_ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq1)
      have hq2_ne : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq2)
      push_cast
      field_simp [hq1_ne, hq2_ne]
    rw [Finset.sum_congr rfl fun m _ => hprod_eq m]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have hndvd : ¬ (q₁ * q₂) ∣ (a * q₂ + b * q₁) := by
      intro hd
      have h1_sum : q₁ ∣ a * q₂ + b * q₁ := dvd_trans (dvd_mul_right q₁ q₂) hd
      have h1_mul : q₁ ∣ a * q₂ := by
        have := Nat.dvd_sub h1_sum (dvd_mul_left q₁ b)
        rwa [Nat.add_sub_cancel] at this
      have h12 : q₁ ∣ q₂ := ha.2.symm.dvd_of_dvd_mul_left h1_mul
      have h2_sum : q₂ ∣ a * q₂ + b * q₁ := dvd_trans (dvd_mul_left q₂ q₁) hd
      have h2_mul : q₂ ∣ b * q₁ := by
        have := Nat.dvd_sub h2_sum (dvd_mul_left q₂ a)
        rwa [Nat.add_sub_cancel_left] at this
      have h21 : q₂ ∣ q₁ := hb.2.symm.dvd_of_dvd_mul_left h2_mul
      exact hne (Nat.dvd_antisymm h12 h21)
    exact hgeom (a * q₂ + b * q₁) (q₁ * q₂) (Nat.mul_pos hq1 hq2) hndvd
  · intro γ hγ
    dsimp only [etaPVRel]
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · intro γ ηstar hγ1 hγ2 _
    dsimp only [etaPVRel]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> intro h <;> linarith
  · norm_num
  · dsimp only [etaPVRel]; norm_num
  · dsimp only [etaPVRel]; norm_num
  · norm_num
