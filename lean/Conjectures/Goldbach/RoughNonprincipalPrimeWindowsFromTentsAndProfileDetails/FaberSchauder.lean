import Mathlib

namespace RoughNonprincipalPrimeWindows

open scoped BigOperators

/-- Dyadic grid on `[-1, 1]` at level `j`. -/
noncomputable def grid (j i : ℕ) : ℝ :=
  -1 + 2 * (i : ℝ) / (2 : ℝ) ^ j

/-- Midpoint Faber-Schauder detail of `f` at level `j`, index `i`. -/
noncomputable def detail (f : ℝ → ℂ) (j i : ℕ) : ℂ :=
  f ((grid j i + grid j (i + 1)) / 2) - (f (grid j i) + f (grid j (i + 1))) / 2

/-- Triangular tent function centered at `a` with half-width `δ`. -/
noncomputable def tent (a δ x : ℝ) : ℝ :=
  max 0 (1 - |x - a| / δ)

/-- Dyadic hat basis function at level `j`, index `i`. -/
noncomputable def hat (j i : ℕ) (x : ℝ) : ℝ :=
  tent ((grid j i + grid j (i + 1)) / 2) (1 / (2 : ℝ) ^ j) x

/-- Level-`J` Faber-Schauder truncated sum (piecewise linear dyadic interpolant). -/
noncomputable def interp (f : ℝ → ℂ) (J : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (2 ^ j), detail f j i * (hat j i x : ℂ)

lemma grid_zero (j : ℕ) : grid j 0 = -1 := by
  unfold grid
  simp

lemma grid_top (j : ℕ) : grid j (2 ^ j) = 1 := by
  unfold grid
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  field_simp [h2]
  norm_num

lemma grid_succ_even (j i : ℕ) : grid (j + 1) (2 * i) = grid j i := by
  unfold grid
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp [h2]

lemma grid_succ_odd (j i : ℕ) :
    grid (j + 1) (2 * i + 1) = (grid j i + grid j (i + 1)) / 2 := by
  unfold grid
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp [h2]
  ring

lemma grid_step (j i : ℕ) : grid j (i + 1) - grid j i = 2 / (2 : ℝ) ^ j := by
  unfold grid
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  field_simp [h2]
  ring

lemma grid_mid_sub_left (j i : ℕ) :
    (grid j i + grid j (i + 1)) / 2 - grid j i = 1 / (2 : ℝ) ^ j := by
  have h := grid_step j i
  have h2 : (2 : ℝ) / (2 : ℝ) ^ j = 2 * (1 / (2 : ℝ) ^ j) := by ring
  linarith

lemma grid_right_sub_mid (j i : ℕ) :
    grid j (i + 1) - (grid j i + grid j (i + 1)) / 2 = 1 / (2 : ℝ) ^ j := by
  have h := grid_step j i
  have h2 : (2 : ℝ) / (2 : ℝ) ^ j = 2 * (1 / (2 : ℝ) ^ j) := by ring
  linarith

lemma grid_mono (j : ℕ) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) : grid j i₁ ≤ grid j i₂ := by
  unfold grid
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hi : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast h
  have : 2 * (i₁ : ℝ) / (2 : ℝ) ^ j ≤ 2 * (i₂ : ℝ) / (2 : ℝ) ^ j :=
    div_le_div_of_nonneg_right (by linarith) h2.le
  linarith

lemma grid_mem_Icc (j i : ℕ) (hi : i ≤ 2 ^ j) : grid j i ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · rw [← grid_zero j]
    exact grid_mono j (Nat.zero_le i)
  · rw [← grid_top j]
    exact grid_mono j hi

lemma hat_eq_zero_of_le_left {j i : ℕ} {x : ℝ} (hx : x ≤ grid j i) : hat j i x = 0 := by
  unfold hat tent
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmid := grid_mid_sub_left j i
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ j := by positivity
  have hdist : 1 / (2 : ℝ) ^ j ≤ |x - (grid j i + grid j (i + 1)) / 2| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hdiv : 1 ≤ |x - (grid j i + grid j (i + 1)) / 2| / (1 / (2 : ℝ) ^ j) :=
    (one_le_div hpos).2 hdist
  exact max_eq_left (by linarith)

lemma hat_eq_zero_of_ge_right {j i : ℕ} {x : ℝ} (hx : grid j (i + 1) ≤ x) : hat j i x = 0 := by
  unfold hat tent
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmid := grid_right_sub_mid j i
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ j := by positivity
  have hdist : 1 / (2 : ℝ) ^ j ≤ |x - (grid j i + grid j (i + 1)) / 2| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hdiv : 1 ≤ |x - (grid j i + grid j (i + 1)) / 2| / (1 / (2 : ℝ) ^ j) :=
    (one_le_div hpos).2 hdist
  exact max_eq_left (by linarith)

lemma hat_left_half {j i : ℕ} {x : ℝ} (hx1 : grid j i ≤ x)
    (hx2 : x ≤ (grid j i + grid j (i + 1)) / 2) :
    hat j i x = (x - grid j i) / (1 / (2 : ℝ) ^ j) := by
  unfold hat tent
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmid := grid_mid_sub_left j i
  rw [abs_of_nonpos (by linarith)]
  have hnum : (1 / (2 : ℝ) ^ j) - ((grid j i + grid j (i + 1)) / 2 - x) = x - grid j i := by
    linarith
  have heq : 1 - -(x - (grid j i + grid j (i + 1)) / 2) / (1 / (2 : ℝ) ^ j) =
      (x - grid j i) / (1 / (2 : ℝ) ^ j) := by
    set d : ℝ := 1 / (2 : ℝ) ^ j
    have hd : d ≠ 0 := by dsimp only [d]; positivity
    rw [show -(x - (grid j i + grid j (i + 1)) / 2) = (grid j i + grid j (i + 1)) / 2 - x by ring,
      ← div_self hd, ← sub_div, hnum]
  have hnn : 0 ≤ (x - grid j i) / (1 / (2 : ℝ) ^ j) := div_nonneg (by linarith) (by positivity)
  rw [heq]
  exact max_eq_right hnn

lemma hat_right_half {j i : ℕ} {x : ℝ} (hx1 : (grid j i + grid j (i + 1)) / 2 ≤ x)
    (hx2 : x ≤ grid j (i + 1)) :
    hat j i x = (grid j (i + 1) - x) / (1 / (2 : ℝ) ^ j) := by
  unfold hat tent
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmid := grid_right_sub_mid j i
  rw [abs_of_nonneg (by linarith)]
  have hnum : (1 / (2 : ℝ) ^ j) - (x - (grid j i + grid j (i + 1)) / 2) = grid j (i + 1) - x := by
    linarith
  have heq : 1 - (x - (grid j i + grid j (i + 1)) / 2) / (1 / (2 : ℝ) ^ j) =
      (grid j (i + 1) - x) / (1 / (2 : ℝ) ^ j) := by
    set d : ℝ := 1 / (2 : ℝ) ^ j
    have hd : d ≠ 0 := by dsimp only [d]; positivity
    rw [← div_self hd, ← sub_div, hnum]
  have hnn : 0 ≤ (grid j (i + 1) - x) / (1 / (2 : ℝ) ^ j) :=
    div_nonneg (by linarith) (by positivity)
  rw [heq]
  exact max_eq_right hnn

/-- On each dyadic subinterval `[grid J k, grid J (k + 1)]`, `interp f J` equals the linear
interpolant of `f` between the two endpoints. -/
lemma interp_eq_linear (f : ℝ → ℂ) (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0) :
    ∀ (J k : ℕ), k < 2 ^ J → ∀ x : ℝ, grid J k ≤ x → x ≤ grid J (k + 1) →
      let s : ℝ := (x - grid J k) / (2 / (2 : ℝ) ^ J)
      interp f J x = ((1 - s : ℝ) : ℂ) * f (grid J k) + (s : ℂ) * f (grid J (k + 1)) := by
  intro J
  induction J with
  | zero =>
    intro k hk x _ _
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : f (grid 0 0) = 0 := hf_bd _ (by rw [grid_zero]; norm_num)
    have h2 : f (grid 0 1) = 0 := hf_bd _ (by rw [show (1 : ℕ) = 2 ^ 0 by norm_num, grid_top]; norm_num)
    simp [interp, h1, h2]
  | succ J ih =>
    intro k hk x hx1 hx2
    dsimp only
    let i : ℕ := k / 2
    have hi : i < 2 ^ J := by
      have : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
      omega
    have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have h2J1 : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by ring
    have hx_left_i : grid J i ≤ x := by
      have hle : 2 * i ≤ k := by omega
      have := grid_mono (J + 1) hle
      rw [grid_succ_even] at this
      exact this.trans hx1
    have hx_right_i : x ≤ grid J (i + 1) := by
      have hle : k + 1 ≤ 2 * (i + 1) := by omega
      have := grid_mono (J + 1) hle
      rw [grid_succ_even] at this
      exact hx2.trans this
    have hstep_sum : interp f (J + 1) x =
        interp f J x + ∑ r ∈ Finset.range (2 ^ J), detail f J r * (hat J r x : ℂ) := by
      unfold interp
      rw [Finset.sum_range_succ]
    have hsingle : (∑ r ∈ Finset.range (2 ^ J), detail f J r * (hat J r x : ℂ)) =
        detail f J i * (hat J i x : ℂ) := by
      rw [Finset.sum_eq_single i]
      · intro r _ hri
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · have : grid J (r + 1) ≤ x := (grid_mono J (by omega)).trans hx_left_i
          rw [hat_eq_zero_of_ge_right this]
          simp
        · have : x ≤ grid J r := hx_right_i.trans (grid_mono J (by omega))
          rw [hat_eq_zero_of_le_left this]
          simp
      · intro hnot
        exact absurd (Finset.mem_range.mpr hi) hnot
    have hIH := ih i hi x hx_left_i hx_right_i
    dsimp only at hIH
    rw [hstep_sum, hsingle, hIH]
    rcases Nat.even_or_odd' k with ⟨m, hkm | hkm⟩
    · -- Even case `k = 2 * m`, so `i = m`
      have him : i = m := by dsimp only [i]; omega
      have hxk1 : grid J i ≤ x := by
        rw [hkm, ← him, grid_succ_even] at hx1
        exact hx1
      have hxk2 : x ≤ (grid J i + grid J (i + 1)) / 2 := by
        rw [hkm, ← him, grid_succ_odd] at hx2
        exact hx2
      rw [hat_left_half hxk1 hxk2, hkm, ← him, grid_succ_even, grid_succ_odd]
      unfold detail
      set s' : ℝ := (x - grid J i) / (2 / (2 : ℝ) ^ (J + 1))
      have hs_eq : (x - grid J i) / (2 / (2 : ℝ) ^ J) = s' / 2 := by
        dsimp only [s']; rw [h2J1]; field_simp [h2J.ne']
      have hhat_eq : (x - grid J i) / (1 / (2 : ℝ) ^ J) = s' := by
        dsimp only [s']; rw [h2J1]; field_simp [h2J.ne']
      rw [hs_eq, hhat_eq]
      push_cast
      ring
    · -- Odd case `k = 2 * m + 1`, so `i = m`
      have him : i = m := by dsimp only [i]; omega
      have h2m2 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
      have hxk1 : (grid J i + grid J (i + 1)) / 2 ≤ x := by
        rw [hkm, ← him, grid_succ_odd] at hx1
        exact hx1
      have hxk2 : x ≤ grid J (i + 1) := by
        rw [hkm, ← him, h2m2, grid_succ_even] at hx2
        exact hx2
      rw [hat_right_half hxk1 hxk2, hkm, ← him, grid_succ_odd, h2m2, grid_succ_even]
      unfold detail
      set s' : ℝ := (x - (grid J i + grid J (i + 1)) / 2) / (2 / (2 : ℝ) ^ (J + 1))
      have hmid1 := grid_mid_sub_left J i
      have hmid2 := grid_right_sub_mid J i
      have hs_eq : (x - grid J i) / (2 / (2 : ℝ) ^ J) = (1 + s') / 2 := by
        have hx_split : x - grid J i = (1 / (2 : ℝ) ^ J) + (x - (grid J i + grid J (i + 1)) / 2) := by
          linarith
        dsimp only [s']
        rw [hx_split, h2J1]
        field_simp [h2J.ne']
      have hhat_eq : (grid J (i + 1) - x) / (1 / (2 : ℝ) ^ J) = 1 - s' := by
        have hx_split : grid J (i + 1) - x =
            (1 / (2 : ℝ) ^ J) - (x - (grid J i + grid J (i + 1)) / 2) := by
          linarith
        dsimp only [s']
        rw [hx_split, h2J1]
        field_simp [h2J.ne']
      rw [hs_eq, hhat_eq]
      push_cast
      ring

lemma interp_eq_zero_of_abs_ge_one (f : ℝ → ℂ) (J : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    interp f J x = 0 := by
  unfold interp
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i hi => ?_
  have hi_lt : i < 2 ^ j := Finset.mem_range.mp hi
  rcases le_or_gt x (-1) with hle | hgt
  · have h1 : x ≤ grid j i := hle.trans (grid_mem_Icc j i hi_lt.le).1
    rw [hat_eq_zero_of_le_left h1]
    simp
  · have hge : 1 ≤ x := by
      rcases le_or_gt 0 x with h0 | h0
      · rwa [abs_of_nonneg h0] at hx
      · rw [abs_of_neg h0] at hx; linarith
    have h2 : grid j (i + 1) ≤ x := (grid_mem_Icc j (i + 1) hi_lt).2.trans hge
    rw [hat_eq_zero_of_ge_right h2]
    simp

/-- Uniform approximation of any continuous compactly supported function on `[-1, 1]` by its
level-`J` Faber-Schauder truncated sums. -/
theorem exists_interp_uniform_approx (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_bd : ∀ x : ℝ, 1 ≤ |x| → f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ x : ℝ, ‖f x - interp f J x‖ ≤ ε := by
  have huc : UniformContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_spec⟩ := huc ε hε
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 / (2 : ℝ) ^ J < η := by
    have ht : Filter.Tendsto (fun J : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ J)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨J, hJ⟩ := ht η hη
    refine ⟨J, ?_⟩
    have h := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    simpa [div_eq_mul_inv, one_div, inv_pow] using h
  refine ⟨J, fun x => ?_⟩
  by_cases hx : 1 ≤ |x|
  · rw [hf_bd x hx, interp_eq_zero_of_abs_ge_one f J hx, sub_self, norm_zero]
    exact hε.le
  · have hx_lt : |x| < 1 := lt_of_not_ge hx
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [abs_lt] at hx_lt
      exact ⟨hx_lt.1.le, hx_lt.2.le⟩
    let t : ℝ := (x + 1) * (2 : ℝ) ^ J / 2
    have hx1_nn : 0 ≤ x + 1 := by linarith [hx_mem.1]
    have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
    have ht_lt : t < (2 : ℝ) ^ J := by
      dsimp only [t]
      have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      have hx1 : x < 1 := (abs_lt.mp hx_lt).2
      nlinarith
    let k : ℕ := ⌊t⌋₊
    have hk_lt : k < 2 ^ J := by
      have hcast : (k : ℝ) < (2 : ℝ) ^ J := (Nat.floor_le ht_nn).trans_lt ht_lt
      exact_mod_cast (by simpa [Nat.cast_pow] using hcast : (k : ℝ) < ((2 ^ J : ℕ) : ℝ))
    have hxk1 : grid J k ≤ x := by
      have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht_nn
      unfold grid
      have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      dsimp only [t] at hk_le
      have hmul : 2 * (k : ℝ) ≤ (x + 1) * (2 : ℝ) ^ J := by linarith
      have hdiv : 2 * (k : ℝ) / (2 : ℝ) ^ J ≤ x + 1 := (div_le_iff₀ h2J).2 hmul
      linarith
    have hxk2 : x ≤ grid J (k + 1) := by
      have ht_le : t ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one t).le
      unfold grid
      have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      dsimp only [t] at ht_le
      push_cast
      have hmul : (x + 1) * (2 : ℝ) ^ J ≤ 2 * ((k : ℝ) + 1) := by linarith
      have hdiv : x + 1 ≤ 2 * ((k : ℝ) + 1) / (2 : ℝ) ^ J := (le_div_iff₀ h2J).2 hmul
      linarith
    have hlin := interp_eq_linear f hf_bd J k hk_lt x hxk1 hxk2
    dsimp only at hlin
    set s : ℝ := (x - grid J k) / (2 / (2 : ℝ) ^ J)
    have hstep : grid J (k + 1) - grid J k = 2 / (2 : ℝ) ^ J := grid_step J k
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hdiff_eq : f x - interp f J x =
        ((1 - s : ℝ) : ℂ) * (f x - f (grid J k)) + (s : ℂ) * (f x - f (grid J (k + 1))) := by
      rw [hlin]
      push_cast
      ring
    have hd1 : dist x (grid J k) < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hd2 : dist x (grid J (k + 1)) < η := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hf1 : ‖f x - f (grid J k)‖ ≤ ε := by
      have := hη_spec x hx_mem (grid J k) (grid_mem_Icc J k hk_lt.le) hd1
      rw [dist_eq_norm] at this
      exact this.le
    have hf2 : ‖f x - f (grid J (k + 1))‖ ≤ ε := by
      have := hη_spec x hx_mem (grid J (k + 1)) (grid_mem_Icc J (k + 1) hk_lt) hd2
      rw [dist_eq_norm] at this
      exact this.le
    rw [hdiff_eq]
    calc
      ‖((1 - s : ℝ) : ℂ) * (f x - f (grid J k)) + (s : ℂ) * (f x - f (grid J (k + 1)))‖
          ≤ ‖((1 - s : ℝ) : ℂ) * (f x - f (grid J k))‖ +
            ‖(s : ℂ) * (f x - f (grid J (k + 1)))‖ := norm_add_le _ _
      _ = (1 - s) * ‖f x - f (grid J k)‖ + s * ‖f x - f (grid J (k + 1))‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * ε + s * ε := by
        exact add_le_add (mul_le_mul_of_nonneg_left hf1 (by linarith))
          (mul_le_mul_of_nonneg_left hf2 hs0)
      _ = ε := by ring

/-- Finite weighted geometric sum bound `∑_{j < J} (j + 1) * ρ ^ j ≤ 1 / (1 - ρ) ^ 2`. -/
lemma sum_succ_mul_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * ρ ^ j) ≤ 1 / (1 - ρ) ^ 2 := by
  have h1m : 0 < 1 - ρ := by linarith
  have hid : (1 - ρ) ^ 2 * (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * ρ ^ j) =
      1 - ((J : ℝ) + 1) * ρ ^ J + (J : ℝ) * ρ ^ (J + 1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hle1 : 1 - ((J : ℝ) + 1) * ρ ^ J + (J : ℝ) * ρ ^ (J + 1) ≤ 1 := by
    have hdiff : ((J : ℝ) + 1) * ρ ^ J - (J : ℝ) * ρ ^ (J + 1) =
        ρ ^ J * ((J : ℝ) * (1 - ρ) + 1) := by ring
    have hnn : 0 ≤ ρ ^ J * ((J : ℝ) * (1 - ρ) + 1) := by positivity
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos h1m)]
  linarith

end RoughNonprincipalPrimeWindows
