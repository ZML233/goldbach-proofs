import Mathlib

namespace ClosureRoundCupAux

private def cup (p a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, p; -p, 0]

private def Tucked (A : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) : Prop :=
  ∀ i j : Fin 2, ‖A i j‖ ≤ r

private lemma Tucked.mono {A : Matrix (Fin 2) (Fin 2) ℂ} {r s : ℝ} (h : Tucked A r) (hrs : r ≤ s) :
    Tucked A s := fun i j => (h i j).trans hrs

private lemma Tucked.add {A B : Matrix (Fin 2) (Fin 2) ℂ} {r s : ℝ}
    (hA : Tucked A r) (hB : Tucked B s) : Tucked (A + B) (r + s) := fun i j =>
  (norm_add_le (A i j) (B i j)).trans (add_le_add (hA i j) (hB i j))

private lemma Tucked.mul {A B : Matrix (Fin 2) (Fin 2) ℂ} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hA : Tucked A r) (hB : Tucked B s) :
    Tucked (A * B) (2 * (r * s)) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : ‖A i 0 * B 0 j‖ ≤ r * s := by
    rw [norm_mul]
    exact mul_le_mul (hA i 0) (hB 0 j) (norm_nonneg _) hr
  have h1 : ‖A i 1 * B 1 j‖ ≤ r * s := by
    rw [norm_mul]
    exact mul_le_mul (hA i 1) (hB 1 j) (norm_nonneg _) hr
  have hadd := norm_add_le (A i 0 * B 0 j) (A i 1 * B 1 j)
  linarith

private lemma Tucked.cup_bound {p a : ℂ} {r : ℝ} (hr : 0 ≤ r) (hp : ‖p‖ ≤ r) (ha : ‖a‖ ≤ r) :
    Tucked (cup p a) r := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cup, ha, hp, hr]

private lemma Tucked.cup_diff {p a b : ℂ} {t : ℝ} (ht : 0 ≤ t) (hab : ‖a - b‖ ≤ t) :
    Tucked (cup p a - cup p b) t := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cup, hab, ht]

private lemma cup_smul (s p a : ℂ) : s • cup p a = cup (s * p) (s * a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cup]

private lemma cup_mul_cup (x y : ℂ) : cup 1 x * cup 1 y = !![x * y - 1, x; -y, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cup, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

private lemma cup_factor (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1) (d : ℂ)
    (hb : A 1 0 - A 1 1 * d ≠ 0) :
    let b := A 1 0 - A 1 1 * d
    let c := (1 - A 1 1) / b
    let a := (1 + A 0 1 * d - A 0 0) / b
    cup 1 a * cup 1 b * cup 1 c * cup 1 d = A := by
  intro b c a
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hb_ne : b ≠ 0 := hb
  have hb_def : b = A 1 0 - A 1 1 * d := rfl
  rw [mul_assoc (cup 1 a * cup 1 b), cup_mul_cup a b, cup_mul_cup c d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp only [a, c]
    field_simp [hb_ne]
    rw [hb_def]
    linear_combination d * hdet'
  · dsimp only [a, c]
    field_simp [hb_ne]
    rw [hb_def]
    linear_combination hdet'
  · dsimp only [c]
    field_simp [hb_ne]
    rw [hb_def]
    ring
  · dsimp only [c]
    field_simp [hb_ne]
    ring

private lemma diff_four {A B C X Y Z D : Matrix (Fin 2) (Fin 2) ℂ} {M u : ℝ}
    (hM : 0 ≤ M) (hu : 0 ≤ u)
    (hA : Tucked A M) (hB : Tucked B M) (hX : Tucked X M) (hY : Tucked Y M) (hZ : Tucked Z M)
    (hD : Tucked D 1)
    (hAX : Tucked (A - X) u) (hBY : Tucked (B - Y) u) (hCZ : Tucked (C - Z) u) :
    Tucked (A * B * C * D - X * Y * Z * D) (24 * M ^ 2 * u) := by
  have heq : A * B * C * D - X * Y * Z * D =
      ((A - X) * Y * Z + A * (B - Y) * Z + A * B * (C - Z)) * D := by
    noncomm_ring
  rw [heq]
  have h1 : Tucked ((A - X) * Y * Z) (4 * M ^ 2 * u) := by
    have h1a := (Tucked.mul hu hM hAX hY).mul (by positivity) hM hZ
    convert h1a using 1; ring
  have h2 : Tucked (A * (B - Y) * Z) (4 * M ^ 2 * u) := by
    have h2a := (Tucked.mul hM hu hA hBY).mul (by positivity) hM hZ
    convert h2a using 1; ring
  have h3 : Tucked (A * B * (C - Z)) (4 * M ^ 2 * u) := by
    have h3a := (Tucked.mul hM hM hA hB).mul (by positivity) hu hCZ
    convert h3a using 1; ring
  have hsum : Tucked ((A - X) * Y * Z + A * (B - Y) * Z + A * B * (C - Z)) (12 * M ^ 2 * u) := by
    convert (h1.add h2).add h3 using 1; ring
  have hfinal := hsum.mul (by positivity) zero_le_one hD
  convert hfinal using 1; ring

end ClosureRoundCupAux

theorem Conjectures.Bsd.ClosureRoundRoundCup : (by classical exact ∀ (R : Type*) [Ring R] (f : R →+* ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (r t : ℝ), (∀ z : ℂ, ∃ x : R, ‖z - f x‖ ≤ t) → (∀ i j : Fin 2, ‖A i j‖ ≤ r) → Matrix.det A = 1 → 1 ≤ r → ∀ (p : ℕ), ∃ (a b c d : R), ∀ i j : Fin 2, ‖(((p : ℂ) ^ 3) • A - !![f a, f (p : R); -f (p : R), 0] * !![f b, f (p : R); -f (p : R), 0] * !![f c, f (p : R); -f (p : R), 0] * !![f d, 1; -1, 0]) i j‖ ≤ 24 * ((p : ℝ) * (10 * r ^ 2) + t) ^ 2 * t) := by
  classical
  intro R _ f A r t hdense hA hdet hr p
  have ht : 0 ≤ t := by
    obtain ⟨x, hx⟩ := hdense 0
    exact (norm_nonneg _).trans hx
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hpivot : ∃ d : R, (d = 0 ∨ d = 1) ∧ 1 ≤ ‖A 1 0 - A 1 1 * f d‖ * (3 * r) := by
    by_cases h10 : 1 ≤ ‖A 1 0‖ * (3 * r)
    · exact ⟨0, Or.inl rfl, by simpa using h10⟩
    · refine ⟨1, Or.inr rfl, ?_⟩
      push Not at h10
      have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hdet
      have h1 : 1 ≤ r * ‖A 1 1‖ + r * ‖A 1 0‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
          _ = ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖ := by rw [hdet']
          _ ≤ ‖A 0 0 * A 1 1‖ + ‖A 0 1 * A 1 0‖ := norm_sub_le _ _
          _ = ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ := by rw [norm_mul, norm_mul]
          _ ≤ r * ‖A 1 1‖ + r * ‖A 1 0‖ := by
              gcongr
              · exact hA 0 0
              · exact hA 0 1
      have htri : ‖A 1 1‖ - ‖A 1 0‖ ≤ ‖A 1 0 - A 1 1‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (A 1 1) (A 1 0)
      have h1' : ‖A 1 0 - A 1 1 * f 1‖ = ‖A 1 0 - A 1 1‖ := by simp
      rw [h1']
      nlinarith
  obtain ⟨d, hd_cases, hbd⟩ := hpivot
  have hfd_norm : ‖f d‖ ≤ 1 := by
    rcases hd_cases with rfl | rfl <;> simp
  let bC : ℂ := A 1 0 - A 1 1 * f d
  have hbC_ne : bC ≠ 0 := by
    intro h0
    change 1 ≤ ‖bC‖ * (3 * r) at hbd
    rw [h0, norm_zero, zero_mul] at hbd
    linarith
  let cC : ℂ := (1 - A 1 1) / bC
  let aC : ℂ := (1 + A 0 1 * f d - A 0 0) / bC
  have hfact : ClosureRoundCupAux.cup 1 aC * ClosureRoundCupAux.cup 1 bC *
      ClosureRoundCupAux.cup 1 cC * ClosureRoundCupAux.cup 1 (f d) = A :=
    ClosureRoundCupAux.cup_factor A hdet (f d) hbC_ne
  have hbC_pos : 0 < ‖bC‖ := norm_pos_iff.mpr hbC_ne
  have hbC_bound : ‖bC‖ ≤ 10 * r ^ 2 := by
    have h1 : ‖bC‖ ≤ ‖A 1 0‖ + ‖A 1 1‖ * ‖f d‖ := by
      calc ‖A 1 0 - A 1 1 * f d‖ ≤ ‖A 1 0‖ + ‖A 1 1 * f d‖ := norm_sub_le _ _
        _ = ‖A 1 0‖ + ‖A 1 1‖ * ‖f d‖ := by rw [norm_mul]
    have h2 : ‖A 1 1‖ * ‖f d‖ ≤ r * 1 := mul_le_mul (hA 1 1) hfd_norm (norm_nonneg _) hr_pos.le
    have h3 : ‖A 1 0‖ ≤ r := hA 1 0
    nlinarith
  have hcC_bound : ‖cC‖ ≤ 10 * r ^ 2 := by
    rw [norm_div, div_le_iff₀ hbC_pos]
    have h1 : ‖1 - A 1 1‖ ≤ 1 + r := by
      calc ‖1 - A 1 1‖ ≤ ‖(1 : ℂ)‖ + ‖A 1 1‖ := norm_sub_le _ _
        _ ≤ 1 + r := by simp [hA 1 1]
    nlinarith
  have haC_bound : ‖aC‖ ≤ 10 * r ^ 2 := by
    rw [norm_div, div_le_iff₀ hbC_pos]
    have h1 : ‖1 + A 0 1 * f d - A 0 0‖ ≤ 1 + r + r := by
      calc ‖1 + A 0 1 * f d - A 0 0‖
          ≤ ‖1 + A 0 1 * f d‖ + ‖A 0 0‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖A 0 1 * f d‖) + ‖A 0 0‖ := by gcongr; exact norm_add_le _ _
        _ = 1 + ‖A 0 1‖ * ‖f d‖ + ‖A 0 0‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + r * 1 + r := by
            gcongr
            · exact hA 0 1
            · exact hA 0 0
        _ = 1 + r + r := by ring
    nlinarith
  obtain ⟨a, ha⟩ := hdense ((p : ℂ) * aC)
  obtain ⟨b, hb⟩ := hdense ((p : ℂ) * bC)
  obtain ⟨c, hc⟩ := hdense ((p : ℂ) * cC)
  refine ⟨a, b, c, d, ?_⟩
  let M : ℝ := (p : ℝ) * (10 * r ^ 2) + t
  have hM : 0 ≤ M := by positivity
  have hp_norm : ‖(p : ℂ)‖ = (p : ℝ) := by simp
  have hp_le_M : ‖(p : ℂ)‖ ≤ M := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have h10 : (1 : ℝ) ≤ 10 * r ^ 2 := by nlinarith
    have hmul : (p : ℝ) * 1 ≤ (p : ℝ) * (10 * r ^ 2) := mul_le_mul_of_nonneg_left h10 hp0
    rw [hp_norm]
    dsimp [M]
    linarith
  have hpa_norm : ‖(p : ℂ) * aC‖ ≤ (p : ℝ) * (10 * r ^ 2) := by
    rw [norm_mul, hp_norm]; exact mul_le_mul_of_nonneg_left haC_bound (Nat.cast_nonneg p)
  have hpb_norm : ‖(p : ℂ) * bC‖ ≤ (p : ℝ) * (10 * r ^ 2) := by
    rw [norm_mul, hp_norm]; exact mul_le_mul_of_nonneg_left hbC_bound (Nat.cast_nonneg p)
  have hpc_norm : ‖(p : ℂ) * cC‖ ≤ (p : ℝ) * (10 * r ^ 2) := by
    rw [norm_mul, hp_norm]; exact mul_le_mul_of_nonneg_left hcC_bound (Nat.cast_nonneg p)
  have hfa_norm : ‖f a‖ ≤ M := by
    have h1 : ‖f a‖ ≤ ‖(p : ℂ) * aC‖ + ‖(p : ℂ) * aC - f a‖ := by
      have : f a = (p : ℂ) * aC - ((p : ℂ) * aC - f a) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have hfb_norm : ‖f b‖ ≤ M := by
    have h1 : ‖f b‖ ≤ ‖(p : ℂ) * bC‖ + ‖(p : ℂ) * bC - f b‖ := by
      have : f b = (p : ℂ) * bC - ((p : ℂ) * bC - f b) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have hfc_norm : ‖f c‖ ≤ M := by
    have h1 : ‖f c‖ ≤ ‖(p : ℂ) * cC‖ + ‖(p : ℂ) * cC - f c‖ := by
      have : f c = (p : ℂ) * cC - ((p : ℂ) * cC - f c) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have hp3A : ((p : ℂ) ^ 3) • A =
      ClosureRoundCupAux.cup (p : ℂ) ((p : ℂ) * aC) *
      ClosureRoundCupAux.cup (p : ℂ) ((p : ℂ) * bC) *
      ClosureRoundCupAux.cup (p : ℂ) ((p : ℂ) * cC) *
      ClosureRoundCupAux.cup 1 (f d) := by
    rw [← hfact]
    have h1 : ClosureRoundCupAux.cup (p : ℂ) ((p : ℂ) * aC) = (p : ℂ) • ClosureRoundCupAux.cup 1 aC := by
      rw [ClosureRoundCupAux.cup_smul, mul_one]
    have h2 : ClosureRoundCupAux.cup (p : ℂ) ((p : ℂ) * bC) = (p : ℂ) • ClosureRoundCupAux.cup 1 bC := by
      rw [ClosureRoundCupAux.cup_smul, mul_one]
    have h3 : ClosureRoundCupAux.cup (p : ℂ) ((p : ℂ) * cC) = (p : ℂ) • ClosureRoundCupAux.cup 1 cC := by
      rw [ClosureRoundCupAux.cup_smul, mul_one]
    rw [h1, h2, h3]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have hfp : f (p : R) = (p : ℂ) := map_natCast f p
  have hgoal := ClosureRoundCupAux.diff_four hM ht
    (ClosureRoundCupAux.Tucked.cup_bound hM hp_le_M (by linarith))
    (ClosureRoundCupAux.Tucked.cup_bound hM hp_le_M (by linarith))
    (ClosureRoundCupAux.Tucked.cup_bound hM hp_le_M hfa_norm)
    (ClosureRoundCupAux.Tucked.cup_bound hM hp_le_M hfb_norm)
    (ClosureRoundCupAux.Tucked.cup_bound hM hp_le_M hfc_norm)
    (ClosureRoundCupAux.Tucked.cup_bound zero_le_one (by rw [norm_one]) hfd_norm)
    (ClosureRoundCupAux.Tucked.cup_diff ht ha)
    (ClosureRoundCupAux.Tucked.cup_diff ht hb)
    (ClosureRoundCupAux.Tucked.cup_diff ht hc)
  have hcup_eq : ∀ x : R, ClosureRoundCupAux.cup (p : ℂ) (f x) = !![f x, f (p : R); -f (p : R), 0] :=
    fun x => by simp [ClosureRoundCupAux.cup, hfp]
  have hcup1 : ClosureRoundCupAux.cup 1 (f d) = !![f d, 1; -1, 0] := rfl
  rw [← hp3A, hcup_eq a, hcup_eq b, hcup_eq c, hcup1] at hgoal
  exact hgoal
