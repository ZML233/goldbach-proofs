import Mathlib

theorem Conjectures.Goldbach.Hpz63vEnvelope : (by
  classical
  exact
    ∀ a b : ℚ, 0 < a → a < b → b < 1 →
      ∀ N : ℕ, 4 ≤ N →
      let I := Finset.range (N + 1)
      let H := fun (x : ℕ → ℚ) (t : ℚ) => ∑ i ∈ I, x i * t^i
      let V := fun (x : ℕ → ℚ) => ∑ i ∈ I, x i * (i : ℚ)
      ∀ j : ℕ, 1 ≤ j → j+1 < N →
        ∃ u v c d : ℚ,
          let f := fun i : ℕ => u + v * (i : ℚ) + c * a^i + d * b^i
          0 < c ∧ d < 0 ∧ f 0 = 1 ∧
          (∀ i ∈ I, 0 < i → 0 ≤ f i ∧ (f i = 0 ↔ i = j ∨ i = j+1 ∨ i = N)) ∧
          ∀ x y : ℕ → ℚ, (∀ i ∈ I, 0 ≤ x i ∧ 0 ≤ y i) →
            (∀ i ∈ I, y i ≠ 0 → i = 0 ∨ i = j ∨ i = j+1 ∨ i = N) →
            H x 1 = H y 1 → V x = V y →
            x 0 - y 0 ≤ c * (H x a - H y a) + d * (H x b - H y b)) := by
  classical
  intro a b ha hab hb N _hN
  dsimp only
  intro j hj1 hjN
  have hb0 : 0 < b := lt_trans ha hab
  have ha1 : a < 1 := lt_trans hab hb
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  -- Basic strict monotonicity of powers
  have hpow_lt : ∀ (r : ℚ), 0 < r → r < 1 → ∀ {m n : ℕ}, m < n → r ^ n < r ^ m := by
    intro r hr0 hr1 m n hmn
    exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 hmn
  have hpow_ab : ∀ {m : ℕ}, 0 < m → a ^ m < b ^ m := by
    intro m hm
    exact pow_lt_pow_left₀ hab (le_of_lt ha) (Nat.ne_of_gt hm)
  -- Telescoping geometric difference over Finset.Ico
  have hgeo_ico : ∀ (r : ℚ) (m n : ℕ), m ≤ n →
      r ^ m - r ^ n = (1 - r) * ∑ k ∈ Finset.Ico m n, r ^ k := by
    intro r m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, mul_add, ← ih]
      ring
  have hcard_ico : ∀ (m n : ℕ), m ≤ n →
      ((n : ℚ) - (m : ℚ)) = ((Finset.Ico m n).card : ℚ) := by
    intro m n hmn
    rw [Nat.card_Ico, Nat.cast_sub hmn]
  -- Explicit 3x3 determinant
  let det3 : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ :=
    fun x1 y1 z1 x2 y2 z2 x3 y3 z3 =>
      x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2)
  -- Strict positivity of 3x3 minor M3(r; t0, t1, t2) for 0 < r < 1 and t0 < t1 < t2
  have hM3_pos : ∀ (r : ℚ), 0 < r → r < 1 → ∀ (t0 t1 t2 : ℕ), t0 < t1 → t1 < t2 →
      0 < det3 1 (t0 : ℚ) (r ^ t0) 1 (t1 : ℚ) (r ^ t1) 1 (t2 : ℚ) (r ^ t2) := by
    intro r hr0 hr1 t0 t1 t2 h01 h12
    have hdet : det3 1 (t0 : ℚ) (r ^ t0) 1 (t1 : ℚ) (r ^ t1) 1 (t2 : ℚ) (r ^ t2) =
        ((t2 : ℚ) - t1) * (r ^ t0 - r ^ t1) - ((t1 : ℚ) - t0) * (r ^ t1 - r ^ t2) := by
      dsimp only [det3]
      ring
    rw [hdet, hgeo_ico r t0 t1 (le_of_lt h01), hgeo_ico r t1 t2 (le_of_lt h12),
      hcard_ico t0 t1 (le_of_lt h01), hcard_ico t1 t2 (le_of_lt h12)]
    have hrew : ((Finset.Ico t1 t2).card : ℚ) * ((1 - r) * ∑ k ∈ Finset.Ico t0 t1, r ^ k) -
        ((Finset.Ico t0 t1).card : ℚ) * ((1 - r) * ∑ l ∈ Finset.Ico t1 t2, r ^ l) =
        (1 - r) * ∑ k ∈ Finset.Ico t0 t1, ∑ l ∈ Finset.Ico t1 t2, (r ^ k - r ^ l) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    rw [hrew]
    refine mul_pos (by linarith) ?_
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_Ico.mpr h01)
    refine Finset.sum_pos (fun l hl => ?_) (Finset.nonempty_Ico.mpr h12)
    have hkl : k < l := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hl).1
    linarith [hpow_lt r hr0 hr1 hkl]
  -- Slope S(k, l) = (b^k - b^l) / (a^k - a^l) is strictly increasing in both arguments
  let S : ℕ → ℕ → ℚ := fun k l => (b ^ k - b ^ l) / (a ^ k - a ^ l)
  have hS_step_right : ∀ k l : ℕ, k < l → S k l < S k (l + 1) := by
    intro k l hkl
    set m : ℕ := l - k
    have hm1 : 1 ≤ m := Nat.sub_pos_of_lt hkl
    have hl_eq : l = k + m := (Nat.add_sub_cancel' (le_of_lt hkl)).symm
    have hden1 : 0 < a ^ k - a ^ l := by linarith [hpow_lt a ha ha1 hkl]
    have hkl1 : k < l + 1 := by omega
    have hden2 : 0 < a ^ k - a ^ (l + 1) := by linarith [hpow_lt a ha ha1 hkl1]
    dsimp only [S]
    rw [div_lt_div_iff₀ hden1 hden2]
    suffices hpos : 0 < (b ^ k - b ^ (l + 1)) * (a ^ k - a ^ l) -
        (b ^ k - b ^ l) * (a ^ k - a ^ (l + 1)) by linarith
    rw [hl_eq]
    have hfac : (b ^ k - b ^ (k + m + 1)) * (a ^ k - a ^ (k + m)) -
        (b ^ k - b ^ (k + m)) * (a ^ k - a ^ (k + m + 1)) =
        a ^ k * b ^ k * ((1 - b) * b ^ m * (1 - a ^ m) - (1 - a) * a ^ m * (1 - b ^ m)) := by
      rw [pow_add, pow_add, pow_succ, pow_succ]
      ring
    rw [hfac]
    refine mul_pos (mul_pos (pow_pos ha k) (pow_pos hb0 k)) ?_
    have h1a : 1 - a ^ m = (1 - a) * ∑ s ∈ Finset.range m, a ^ s := by
      have := hgeo_ico a 0 m (Nat.zero_le m)
      simpa [Nat.Ico_zero_eq_range] using this
    have h1b : 1 - b ^ m = (1 - b) * ∑ s ∈ Finset.range m, b ^ s := by
      have := hgeo_ico b 0 m (Nat.zero_le m)
      simpa [Nat.Ico_zero_eq_range] using this
    rw [h1a, h1b]
    have hrew : (1 - b) * b ^ m * ((1 - a) * ∑ s ∈ Finset.range m, a ^ s) -
        (1 - a) * a ^ m * ((1 - b) * ∑ s ∈ Finset.range m, b ^ s) =
        (1 - a) * (1 - b) * ∑ s ∈ Finset.range m, (b ^ m * a ^ s - a ^ m * b ^ s) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hrew]
    refine mul_pos (mul_pos h1ma h1mb) ?_
    refine Finset.sum_pos (fun s hs => ?_) (Finset.nonempty_range_iff.mpr (by omega))
    have hsm : s < m := Finset.mem_range.mp hs
    have hms : 0 < m - s := Nat.sub_pos_of_lt hsm
    have heq_m : m = s + (m - s) := (Nat.add_sub_cancel' (le_of_lt hsm)).symm
    have hterm : b ^ m * a ^ s - a ^ m * b ^ s = a ^ s * b ^ s * (b ^ (m - s) - a ^ (m - s)) := by
      nth_rw 1 [heq_m]
      nth_rw 2 [heq_m]
      rw [pow_add, pow_add]
      ring
    rw [hterm]
    exact mul_pos (mul_pos (pow_pos ha s) (pow_pos hb0 s)) (by linarith [hpow_ab hms])
  have hS_step_left : ∀ k l : ℕ, k + 1 < l → S k l < S (k + 1) l := by
    intro k l hkl
    set m : ℕ := l - k
    have hm2 : 2 ≤ m := by omega
    have hl_eq : l = k + m := (Nat.add_sub_cancel' (by omega)).symm
    have hden1 : 0 < a ^ k - a ^ l := by linarith [hpow_lt a ha ha1 (by omega : k < l)]
    have hden2 : 0 < a ^ (k + 1) - a ^ l := by linarith [hpow_lt a ha ha1 hkl]
    dsimp only [S]
    rw [div_lt_div_iff₀ hden1 hden2]
    suffices hpos : 0 < (b ^ (k + 1) - b ^ l) * (a ^ k - a ^ l) -
        (b ^ k - b ^ l) * (a ^ (k + 1) - a ^ l) by linarith
    rw [hl_eq]
    have hfac : (b ^ (k + 1) - b ^ (k + m)) * (a ^ k - a ^ (k + m)) -
        (b ^ k - b ^ (k + m)) * (a ^ (k + 1) - a ^ (k + m)) =
        a ^ k * b ^ k * ((b - a) + a ^ m * (1 - b) - b ^ m * (1 - a)) := by
      rw [pow_add, pow_add, pow_succ, pow_succ]
      ring
    rw [hfac]
    refine mul_pos (mul_pos (pow_pos ha k) (pow_pos hb0 k)) ?_
    have hfpos : ∀ r : ℕ, 2 ≤ r → 0 < (b - a) + a ^ r * (1 - b) - b ^ r * (1 - a) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        have h2 : (b - a) + a ^ 2 * (1 - b) - b ^ 2 * (1 - a) = (b - a) * (1 - a) * (1 - b) := by
          ring
        rw [h2]
        exact mul_pos (mul_pos (by linarith) h1ma) h1mb
      | succ r hr ih =>
        have hstep : ((b - a) + a ^ (r + 1) * (1 - b) - b ^ (r + 1) * (1 - a)) -
            ((b - a) + a ^ r * (1 - b) - b ^ r * (1 - a)) =
            (1 - a) * (1 - b) * (b ^ r - a ^ r) := by
          rw [pow_succ, pow_succ]
          ring
        have hinc : 0 < (1 - a) * (1 - b) * (b ^ r - a ^ r) :=
          mul_pos (mul_pos h1ma h1mb) (by linarith [hpow_ab (by omega : 0 < r)])
        linarith
    exact hfpos m hm2
  have hS_mono_right : ∀ k l q : ℕ, k < l → l < q → S k l < S k q := by
    intro k l q hkl hlq
    induction q, hlq using Nat.le_induction with
    | base => exact hS_step_right k l hkl
    | succ q hlq ih => exact lt_trans ih (hS_step_right k q (by omega))
  have hS_mono_left : ∀ k p q : ℕ, k < p → p < q → S k q < S p q := by
    intro k p q hkp hpq
    induction p, hkp using Nat.le_induction with
    | base => exact hS_step_left k q hpq
    | succ p hkp ih =>
      exact lt_trans (ih (by omega)) (hS_step_left p q hpq)
  -- Explicit 4x4 determinant expanded along row 1
  let D4 : ℕ → ℕ → ℕ → ℕ → ℚ := fun t0 t1 t2 t3 =>
    det3 (t1 : ℚ) (a ^ t1) (b ^ t1) (t2 : ℚ) (a ^ t2) (b ^ t2) (t3 : ℚ) (a ^ t3) (b ^ t3)
    - (t0 : ℚ) * det3 1 (a ^ t1) (b ^ t1) 1 (a ^ t2) (b ^ t2) 1 (a ^ t3) (b ^ t3)
    + a ^ t0 * det3 1 (t1 : ℚ) (b ^ t1) 1 (t2 : ℚ) (b ^ t2) 1 (t3 : ℚ) (b ^ t3)
    - b ^ t0 * det3 1 (t1 : ℚ) (a ^ t1) 1 (t2 : ℚ) (a ^ t2) 1 (t3 : ℚ) (a ^ t3)
  have hD4_pos : ∀ t0 t1 t2 t3 : ℕ, t0 < t1 → t1 < t2 → t2 < t3 → 0 < D4 t0 t1 t2 t3 := by
    intro t0 t1 t2 t3 h01 h12 h23
    have hΔ2_pos : (0 : ℚ) < (t2 : ℚ) - (t1 : ℚ) := by
      have : (t1 : ℚ) < (t2 : ℚ) := by exact_mod_cast h12
      linarith
    suffices hmul : 0 < ((t2 : ℚ) - (t1 : ℚ)) * D4 t0 t1 t2 t3 by
      exact pos_of_mul_pos_right hmul (le_of_lt hΔ2_pos)
    have hident : ((t2 : ℚ) - t1) * D4 t0 t1 t2 t3 =
        (((t2 : ℚ) - t1) * (a ^ t0 - a ^ t1) - ((t1 : ℚ) - t0) * (a ^ t1 - a ^ t2)) *
          (((t3 : ℚ) - t2) * (b ^ t1 - b ^ t2) - ((t2 : ℚ) - t1) * (b ^ t2 - b ^ t3)) -
        (((t3 : ℚ) - t2) * (a ^ t1 - a ^ t2) - ((t2 : ℚ) - t1) * (a ^ t2 - a ^ t3)) *
          (((t2 : ℚ) - t1) * (b ^ t0 - b ^ t1) - ((t1 : ℚ) - t0) * (b ^ t1 - b ^ t2)) := by
      dsimp only [D4, det3]
      ring
    rw [hident]
    have hdouble : ∀ (r : ℚ) (u v w : ℕ), u < v → v < w →
        ((w : ℚ) - v) * (r ^ u - r ^ v) - ((v : ℚ) - u) * (r ^ v - r ^ w) =
          (1 - r) * ∑ x ∈ Finset.Ico u v, ∑ y ∈ Finset.Ico v w, (r ^ x - r ^ y) := by
      intro r u v w huv hvw
      rw [hgeo_ico r u v (le_of_lt huv), hgeo_ico r v w (le_of_lt hvw),
        hcard_ico u v (le_of_lt huv), hcard_ico v w (le_of_lt hvw)]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    rw [hdouble a t0 t1 t2 h01 h12, hdouble b t1 t2 t3 h12 h23,
      hdouble a t1 t2 t3 h12 h23, hdouble b t0 t1 t2 h01 h12]
    set S1 := Finset.Ico t0 t1
    set S2 := Finset.Ico t1 t2
    set S3 := Finset.Ico t2 t3
    have hquad :
        ((1 - a) * ∑ k ∈ S1, ∑ l ∈ S2, (a ^ k - a ^ l)) *
          ((1 - b) * ∑ p ∈ S2, ∑ q ∈ S3, (b ^ p - b ^ q)) -
        ((1 - a) * ∑ p ∈ S2, ∑ q ∈ S3, (a ^ p - a ^ q)) *
          ((1 - b) * ∑ k ∈ S1, ∑ l ∈ S2, (b ^ k - b ^ l)) =
        (1 - a) * (1 - b) *
          ∑ k ∈ S1, ∑ l ∈ S2, ∑ p ∈ S2, ∑ q ∈ S3,
            ((a ^ k - a ^ l) * (b ^ p - b ^ q) - (a ^ p - a ^ q) * (b ^ k - b ^ l)) := by
      have hP : ∀ (F : ℕ → ℕ → ℚ) (G : ℕ → ℕ → ℚ),
          (∑ k ∈ S1, ∑ l ∈ S2, F k l) * (∑ p ∈ S2, ∑ q ∈ S3, G p q) =
            ∑ k ∈ S1, ∑ l ∈ S2, ∑ p ∈ S2, ∑ q ∈ S3, F k l * G p q := by
        intro F G
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
      have h1 := hP (fun k l => a ^ k - a ^ l) (fun p q => b ^ p - b ^ q)
      have h2 := hP (fun k l => b ^ k - b ^ l) (fun p q => a ^ p - a ^ q)
      have hsub :
          (∑ k ∈ S1, ∑ l ∈ S2, ∑ p ∈ S2, ∑ q ∈ S3, (a ^ k - a ^ l) * (b ^ p - b ^ q)) -
            (∑ k ∈ S1, ∑ l ∈ S2, ∑ p ∈ S2, ∑ q ∈ S3, (b ^ k - b ^ l) * (a ^ p - a ^ q)) =
          ∑ k ∈ S1, ∑ l ∈ S2, ∑ p ∈ S2, ∑ q ∈ S3,
            ((a ^ k - a ^ l) * (b ^ p - b ^ q) - (a ^ p - a ^ q) * (b ^ k - b ^ l)) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [← hsub, ← h1, ← h2]
      ring
    rw [hquad]
    refine mul_pos (mul_pos h1ma h1mb) ?_
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_Ico.mpr h01)
    refine Finset.sum_pos (fun l hl => ?_) (Finset.nonempty_Ico.mpr h12)
    refine Finset.sum_pos (fun p hp => ?_) (Finset.nonempty_Ico.mpr h12)
    refine Finset.sum_pos (fun q hq => ?_) (Finset.nonempty_Ico.mpr h23)
    have hkt1 : k < t1 := (Finset.mem_Ico.mp hk).2
    have ht1l : t1 ≤ l := (Finset.mem_Ico.mp hl).1
    have hlt2 : l < t2 := (Finset.mem_Ico.mp hl).2
    have ht1p : t1 ≤ p := (Finset.mem_Ico.mp hp).1
    have hpt2 : p < t2 := (Finset.mem_Ico.mp hp).2
    have ht2q : t2 ≤ q := (Finset.mem_Ico.mp hq).1
    have hkl : k < l := lt_of_lt_of_le hkt1 ht1l
    have hlq : l < q := lt_of_lt_of_le hlt2 ht2q
    have hkp : k < p := lt_of_lt_of_le hkt1 ht1p
    have hpq : p < q := lt_of_lt_of_le hpt2 ht2q
    have hSlt : S k l < S p q :=
      lt_trans (hS_mono_right k l q hkl hlq) (hS_mono_left k p q hkp hpq)
    have hda1 : 0 < a ^ k - a ^ l := by linarith [hpow_lt a ha ha1 hkl]
    have hda2 : 0 < a ^ p - a ^ q := by linarith [hpow_lt a ha ha1 hpq]
    dsimp only [S] at hSlt
    rw [div_lt_div_iff₀ hda1 hda2] at hSlt
    linarith
  -- Construct u, v, c, d from D4(i, j, j+1, N) / D4(0, j, j+1, N)
  set D0 : ℚ := D4 0 j (j + 1) N
  have hD0_pos : 0 < D0 := hD4_pos 0 j (j + 1) N (by omega) (Nat.lt_succ_self j) hjN
  have hD0_ne : D0 ≠ 0 := ne_of_gt hD0_pos
  set U : ℚ := det3 (j : ℚ) (a ^ j) (b ^ j) ((j + 1 : ℕ) : ℚ) (a ^ (j + 1)) (b ^ (j + 1))
    (N : ℚ) (a ^ N) (b ^ N)
  set Vc : ℚ := -det3 1 (a ^ j) (b ^ j) 1 (a ^ (j + 1)) (b ^ (j + 1)) 1 (a ^ N) (b ^ N)
  set C : ℚ := det3 1 (j : ℚ) (b ^ j) 1 ((j + 1 : ℕ) : ℚ) (b ^ (j + 1)) 1 (N : ℚ) (b ^ N)
  set D : ℚ := -det3 1 (j : ℚ) (a ^ j) 1 ((j + 1 : ℕ) : ℚ) (a ^ (j + 1)) 1 (N : ℚ) (a ^ N)
  refine ⟨U / D0, Vc / D0, C / D0, D / D0, ?_⟩
  set f : ℕ → ℚ := fun i => U / D0 + Vc / D0 * (i : ℚ) + C / D0 * a ^ i + D / D0 * b ^ i
  have hf_eq : ∀ i : ℕ, f i = D4 i j (j + 1) N / D0 := by
    intro i
    dsimp only [f, D4, U, Vc, C, D]
    ring
  have hC_pos : 0 < C := hM3_pos b hb0 hb j (j + 1) N (Nat.lt_succ_self j) hjN
  have hD_neg : D < 0 := by
    have := hM3_pos a ha ha1 j (j + 1) N (Nat.lt_succ_self j) hjN
    dsimp only [D]
    linarith
  have hc_pos : 0 < C / D0 := div_pos hC_pos hD0_pos
  have hd_neg : D / D0 < 0 := div_neg_of_neg_of_pos hD_neg hD0_pos
  have hf0 : f 0 = 1 := by
    rw [hf_eq 0]
    exact div_self hD0_ne
  have hf_j : f j = 0 := by
    rw [hf_eq j]
    have h0 : D4 j j (j + 1) N = 0 := by dsimp only [D4, det3]; ring
    rw [h0, zero_div]
  have hf_j1 : f (j + 1) = 0 := by
    rw [hf_eq (j + 1)]
    have h0 : D4 (j + 1) j (j + 1) N = 0 := by dsimp only [D4, det3]; ring
    rw [h0, zero_div]
  have hf_N : f N = 0 := by
    rw [hf_eq N]
    have h0 : D4 N j (j + 1) N = 0 := by dsimp only [D4, det3]; ring
    rw [h0, zero_div]
  have hf_props : ∀ i ∈ Finset.range (N + 1), 0 < i →
      0 ≤ f i ∧ (f i = 0 ↔ i = j ∨ i = j + 1 ∨ i = N) := by
    intro i hi hi0
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i = j
    · subst h1; exact ⟨le_of_eq hf_j.symm, by simp [hf_j]⟩
    · by_cases h2 : i = j + 1
      · subst h2; exact ⟨le_of_eq hf_j1.symm, by simp [hf_j1]⟩
      · by_cases h3 : i = N
        · subst h3; exact ⟨le_of_eq hf_N.symm, by simp [hf_N]⟩
        · have hpos : 0 < f i := by
            rw [hf_eq i]
            refine div_pos ?_ hD0_pos
            by_cases hij : i < j
            · exact hD4_pos i j (j + 1) N hij (Nat.lt_succ_self j) hjN
            · have hswap : D4 i j (j + 1) N = D4 j (j + 1) i N := by
                dsimp only [D4, det3]
                ring
              rw [hswap]
              exact hD4_pos j (j + 1) i N (Nat.lt_succ_self j) (by omega) (by omega)
          exact ⟨le_of_lt hpos, ⟨fun h => (ne_of_gt hpos h).elim, by tauto⟩⟩
  refine ⟨hc_pos, hd_neg, hf0, hf_props, ?_⟩
  intro x y hxy hsupp hH1 hV
  set I := Finset.range (N + 1)
  have hsum_lin : ∑ i ∈ I, (x i - y i) * f i =
      C / D0 * ((∑ i ∈ I, x i * a ^ i) - ∑ i ∈ I, y i * a ^ i) +
      D / D0 * ((∑ i ∈ I, x i * b ^ i) - ∑ i ∈ I, y i * b ^ i) := by
    have hsplit : ∑ i ∈ I, (x i - y i) * f i =
        (U / D0) * ((∑ i ∈ I, x i * (1 : ℚ) ^ i) - ∑ i ∈ I, y i * (1 : ℚ) ^ i) +
        (Vc / D0) * ((∑ i ∈ I, x i * (i : ℚ)) - ∑ i ∈ I, y i * (i : ℚ)) +
        (C / D0) * ((∑ i ∈ I, x i * a ^ i) - ∑ i ∈ I, y i * a ^ i) +
        (D / D0) * ((∑ i ∈ I, x i * b ^ i) - ∑ i ∈ I, y i * b ^ i) := by
      simp only [one_pow, mul_one, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f]
      ring
    rw [hsplit, hH1, hV]
    ring
  have h0mem : 0 ∈ I := Finset.mem_range.mpr (Nat.succ_pos N)
  have hsum_ge : x 0 - y 0 ≤ ∑ i ∈ I, (x i - y i) * f i := by
    rw [← Finset.add_sum_erase I (fun i => (x i - y i) * f i) h0mem, hf0, mul_one]
    suffices hrest : 0 ≤ ∑ i ∈ I.erase 0, (x i - y i) * f i by linarith
    refine Finset.sum_nonneg fun i hi => ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
    have hprop := hf_props i hiI (Nat.pos_of_ne_zero hi0)
    by_cases hroot : i = j ∨ i = j + 1 ∨ i = N
    · have hfi0 : f i = 0 := hprop.2.mpr hroot
      rw [hfi0, mul_zero]
    · have hy0 : y i = 0 := by
        by_contra hne
        have := hsupp i hiI hne
        tauto
      rw [hy0, sub_zero]
      exact mul_nonneg (hxy i hiI).1 hprop.1
  linarith
