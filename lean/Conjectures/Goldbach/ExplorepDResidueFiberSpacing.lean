import Mathlib

private lemma dvd_770_of_mod_eq {a b : ℕ} (hba : b ≤ a)
    (h2 : a % 2 = b % 2) (h5 : a % 5 = b % 5) (h7 : a % 7 = b % 7) (h11 : a % 11 = b % 11) :
    770 ∣ a - b := by
  have d2 : 2 ∣ a - b := (Nat.modEq_iff_dvd' hba).mp h2.symm
  have d5 : 5 ∣ a - b := (Nat.modEq_iff_dvd' hba).mp h5.symm
  have d7 : 7 ∣ a - b := (Nat.modEq_iff_dvd' hba).mp h7.symm
  have d11 : 11 ∣ a - b := (Nat.modEq_iff_dvd' hba).mp h11.symm
  have d10 : 10 ∣ a - b := by
    have hc : Nat.Coprime 2 5 := by norm_num
    simpa using hc.mul_dvd_of_dvd_of_dvd d2 d5
  have d70 : 70 ∣ a - b := by
    have hc : Nat.Coprime 10 7 := by norm_num
    simpa using hc.mul_dvd_of_dvd_of_dvd d10 d7
  have hc : Nat.Coprime 70 11 := by norm_num
  simpa using hc.mul_dvd_of_dvd_of_dvd d70 d11

private lemma spacing_bound {S : Finset ℕ} {N : ℕ} (x y z : ℕ)
    (hne : S.Nonempty)
    (hmem : ∀ p ∈ S, 11 < p ∧ 2 * p < N ∧ p.Prime ∧ p % 5 = x ∧ p % 7 = y ∧ p % 11 = z) :
    1540 * (S.card - 1) + 26 < N := by
  set p₀ := S.min' hne with hp₀_def
  set p₁ := S.max' hne with hp₁_def
  have hp₀_mem : p₀ ∈ S := S.min'_mem hne
  have hp₁_mem : p₁ ∈ S := S.max'_mem hne
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    have ⟨h11, _, hpr, _, _, _⟩ := hmem p hp
    rcases hpr.eq_two_or_odd with rfl | hmod
    · omega
    · exact hmod
  have hp₀_gt11 : 11 < p₀ := (hmem p₀ hp₀_mem).1
  have hp₁_lt : 2 * p₁ < N := (hmem p₁ hp₁_mem).2.1
  have hp₀_odd : p₀ % 2 = 1 := hodd p₀ hp₀_mem
  have hp₀_ge13 : 13 ≤ p₀ := by omega
  have hdvd : ∀ p ∈ S, 770 ∣ p - p₀ := by
    intro p hp
    have hp_props := hmem p hp
    have hp₀_props := hmem p₀ hp₀_mem
    exact dvd_770_of_mod_eq (S.min'_le p hp) (by rw [hodd p hp, hp₀_odd])
      (by rw [hp_props.2.2.2.1, hp₀_props.2.2.2.1])
      (by rw [hp_props.2.2.2.2.1, hp₀_props.2.2.2.2.1])
      (by rw [hp_props.2.2.2.2.2, hp₀_props.2.2.2.2.2])
  have hcard_le : S.card ≤ (Finset.range ((p₁ - p₀) / 770 + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - p₀) / 770) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_range]
      have hle : p ≤ p₁ := S.le_max' p hp
      have hdiv : (p - p₀) / 770 ≤ (p₁ - p₀) / 770 := Nat.div_le_div_right (Nat.sub_le_sub_right hle p₀)
      exact Nat.lt_succ_of_le hdiv
    · intro a ha b hb hab
      have ha_ge : p₀ ≤ a := S.min'_le a ha
      have hb_ge : p₀ ≤ b := S.min'_le b hb
      have hmul_a : 770 * ((a - p₀) / 770) = a - p₀ := Nat.mul_div_cancel' (hdvd a ha)
      have hmul_b : 770 * ((b - p₀) / 770) = b - p₀ := Nat.mul_div_cancel' (hdvd b hb)
      dsimp only at hab
      have hsub : a - p₀ = b - p₀ := by rw [← hmul_a, ← hmul_b, hab]
      exact (Nat.sub_eq_iff_eq_add ha_ge).mp hsub ▸ (Nat.sub_add_cancel hb_ge)
  rw [Finset.card_range] at hcard_le
  have hmul_le : 770 * ((p₁ - p₀) / 770) ≤ p₁ - p₀ := Nat.mul_div_le (p₁ - p₀) 770
  have hp₀_le_p₁ : p₀ ≤ p₁ := S.min'_le p₁ hp₁_mem
  have hstep : 770 * (S.card - 1) ≤ p₁ - p₀ := by
    calc 770 * (S.card - 1) ≤ 770 * ((p₁ - p₀) / 770) := Nat.mul_le_mul_left 770 (Nat.sub_le_of_le_add hcard_le)
      _ ≤ p₁ - p₀ := hmul_le
  omega

theorem Conjectures.Goldbach.ExplorepDResidueFiberSpacing : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, 0 < T x y z → 1540 * (T x y z - 1) + 26 < N) := by
  classical
  intro N _hEven _hN P R X Y Z T x _hx y _hy z _hz hpos
  refine spacing_bound x y z (Finset.card_pos.mp hpos) ?_
  intro p hp
  simp only [P, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨⟨_, h11, h2p, hpr, _⟩, h5, h7, h11'⟩
  exact ⟨h11, h2p, hpr, h5, h7, h11'⟩
