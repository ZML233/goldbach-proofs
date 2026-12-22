import Mathlib

private theorem liurmt_critical_layer : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    ∀ t : ℝ, 2/3 ≤ t → t ≤ 4/3 → H t = -S N * D t) := by
  intro N _ _ W _ hW S J D H t ht _
  have hJ (y : ℝ) (hy : (2:ℝ)/3 ≤ y) : J y = 0 := by
    change (∫ x : ℝ, W (x+y) * W x) = 0
    have hi : (fun x : ℝ => W (x+y) * W x) = fun _ => 0 := by
      funext x
      by_cases hx : x ≤ 1/3
      · rw [hW x (.inl hx), mul_zero]
      · rw [hW (x+y) (.inr (by linarith)), zero_mul]
    rw [hi]
    simp
  have hD (y : ℝ) (hy : (4:ℝ)/3 ≤ y) : D y = 0 := by
    change (∫ x : ℝ, W (y-x) * W x) = 0
    have hi : (fun x : ℝ => W (y-x) * W x) = fun _ => 0 := by
      funext x
      by_cases hx : (2:ℝ)/3 ≤ x
      · rw [hW x (.inr hx), mul_zero]
      · rw [hW (y-x) (.inr (by linarith)), zero_mul]
    rw [hi]
    simp
  change (∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))) =
    -S N * D t
  rw [tsum_eq_single 0]
  · simp only [Nat.cast_zero, zero_add, one_mul, hJ t ht, mul_zero, zero_sub]
    ring
  · intro j hj
    have hj' : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hyt : (4:ℝ)/3 ≤ ((j:ℝ)+1)*t := by
      calc
        (4:ℝ)/3 = 2*((2:ℝ)/3) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) ht (by norm_num) (by linarith)
    rw [hJ _ (by linarith), hD _ hyt, mul_zero, sub_self, mul_zero]

open MeasureTheory

theorem Conjectures.Goldbach.LiurmtSymmetricTranslationDeficit : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    (∀ x : ℝ, W (1-x) = W x) → (∫ x : ℝ, (W x)^2) = 1 →
    ∀ t : ℝ, 2/3 ≤ t → t ≤ 4/3 →
      H t + S N = S N / 2 * ∫ x : ℝ, (W (x+(1-t)) - W x)^2) := by
  intro N hN hne W hWC hW S J D H hsym hnrm t ht ht'
  have hH : H t = -S N * D t := liurmt_critical_layer N hN hne W hWC hW S t ht ht'
  have hvan (c x : ℝ) (hx : x ∉ Set.Icc ((1:ℝ)/3-c) ((2:ℝ)/3-c)) : W (x+c) = 0 := by
    apply hW
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hi2 (c : ℝ) : Integrable (fun x : ℝ => (W (x+c))^2) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact HasCompactSupport.intro'
      (K := Set.Icc ((1:ℝ)/3-c) ((2:ℝ)/3-c)) isCompact_Icc isClosed_Icc
      (fun x hx => by simp [hvan c x hx])
  have hi0 : Integrable (fun x : ℝ => (W x)^2) := by simpa only [add_zero] using hi2 0
  have hip : Integrable (fun x : ℝ => W (x+(1-t)) * W x) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    refine HasCompactSupport.intro' (K := Set.Icc ((1:ℝ)/3) ((2:ℝ)/3))
      isCompact_Icc isClosed_Icc (fun x hx => ?_)
    have hz : W x = 0 := by
      simpa only [add_zero] using hvan 0 x (by simpa only [sub_zero] using hx)
    simp [hz]
  have hshift : (∫ x : ℝ, (W (x+(1-t)))^2) = 1 :=
    (integral_add_right_eq_self (μ := volume) (fun x : ℝ => (W x)^2) (1-t)).trans hnrm
  have hD : (∫ x : ℝ, W (x+(1-t)) * W x) = D t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change W (x+(1-t)) * W x = W (t-x) * W x
      rw [← hsym (t-x), show 1-(t-x) = x+(1-t) by ring]
  have hf : (fun x : ℝ => (W (x+(1-t)) - W x)^2) =
      fun x => (W (x+(1-t)))^2 + (W x)^2 - 2*(W (x+(1-t))*W x) := by
    funext x
    ring
  have he : (∫ x : ℝ, (W (x+(1-t)) - W x)^2) = 2 - 2*D t := by
    have hsub := integral_sub ((hi2 (1-t)).add hi0) (hip.const_mul 2)
    simp only [Pi.add_apply] at hsub
    rw [hf, hsub,
      integral_add (hi2 (1-t)) hi0, integral_const_mul, hshift, hnrm, hD]
    ring
  rw [hH, he]
  ring
