import Mathlib

theorem Conjectures.Goldbach.Hpz74mRotate : (by
  classical
  exact
    ∀ (d : ℕ) (z : Fin d → ℂ) (u : Fin d) (T : Finset ℕ) (a : ℕ → ℝ),
      (∀ l, ‖z l‖ ≤ 1) → ‖z u‖ = 1 →
      (∀ i ∈ T, ∀ j ∈ T, (∑ l, (z l)^(Nat.dist i j)).im = 0) →
      let W := ∑ i ∈ T, a i
      let H := ∑ i ∈ T, (a i)^2
      let G := ∑ l, (1-‖z l‖)/(1+‖z l‖)
      let P := fun i j : ℕ => ((z u)^(Nat.dist i j)).re
      let S := fun k : ℕ => (∑ l, (z l)^k).re
      W^2 + (∑ i ∈ T, ∑ j ∈ T, a i*a j*P i j) + 2*H*G ≤
        ∑ i ∈ T, ∑ j ∈ T, a i*a j*(1+P i j)*S (Nat.dist i j)) := by
  classical
  intro d z u T a hz hzu him
  dsimp only
  set W : ℝ := ∑ i ∈ T, a i
  set H : ℝ := ∑ i ∈ T, (a i) ^ 2
  set G : ℝ := ∑ l : Fin d, (1 - ‖z l‖) / (1 + ‖z l‖)
  set P : ℕ → ℕ → ℝ := fun i j => ((z u) ^ Nat.dist i j).re
  set S : ℕ → ℝ := fun k => (∑ l : Fin d, (z l) ^ k).re
  let K : ℂ → ℝ := fun w => ∑ i ∈ T, ∑ j ∈ T, a i * a j * (w ^ Nat.dist i j).re
  -- Core Toeplitz lower bound: for all ‖w‖ ≤ 1, H * ((1 - ‖w‖) / (1 + ‖w‖)) ≤ K w
  have hK_lower : ∀ w : ℂ, ‖w‖ ≤ 1 → H * ((1 - ‖w‖) / (1 + ‖w‖)) ≤ K w := by
    intro w hw
    set r : ℝ := ‖w‖
    have hr0 : 0 ≤ r := norm_nonneg w
    have h1pr : 0 < 1 + r := by linarith
    set N : ℕ := T.sup id
    have hTsub : T ⊆ Finset.range (N + 1) := by
      intro i hi
      have hle : i ≤ N := Finset.le_sup (f := id) hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    let c : ℕ → ℝ := fun i => if i ∈ T then a i else 0
    let y : ℕ → ℂ := fun m => ∑ i ∈ Finset.range (m + 1), (c i : ℂ) * w ^ (m - i)
    have hy0 : y 0 = (c 0 : ℂ) := by simp [y]
    have hy_succ : ∀ m : ℕ, y (m + 1) = w * y m + (c (m + 1) : ℂ) := by
      intro m
      dsimp only [y]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    -- Exact finite Toeplitz identity by induction on M
    have htoep : ∀ M : ℕ,
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          c i * c j * (w ^ Nat.dist i j).re) =
        ‖y M‖ ^ 2 + (1 - r ^ 2) * ∑ m ∈ Finset.range M, ‖y m‖ ^ 2 := by
      intro M
      induction M with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.dist_self, pow_zero,
          Complex.one_re, mul_one, hy0, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        ring
      | succ M ih =>
        have hLHS_split :
            (∑ i ∈ Finset.range (M + 2), ∑ j ∈ Finset.range (M + 2),
              c i * c j * (w ^ Nat.dist i j).re) =
            (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
              c i * c j * (w ^ Nat.dist i j).re) +
            2 * c (M + 1) * (w * y M).re + (c (M + 1)) ^ 2 := by
          rw [Finset.sum_range_succ]
          have hinner :
              (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 2),
                c i * c j * (w ^ Nat.dist i j).re) =
              (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
                c i * c j * (w ^ Nat.dist i j).re) +
              ∑ i ∈ Finset.range (M + 1), c i * c (M + 1) * (w ^ (M + 1 - i)).re := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_range_succ]
            have him : i ≤ M + 1 := by
              have := Finset.mem_range.mp hi; omega
            have hd : Nat.dist i (M + 1) = M + 1 - i := by simp only [Nat.dist]; omega
            rw [hd]
          have hlast :
              (∑ j ∈ Finset.range (M + 2), c (M + 1) * c j * (w ^ Nat.dist (M + 1) j).re) =
              (∑ j ∈ Finset.range (M + 1), c j * c (M + 1) * (w ^ (M + 1 - j)).re) +
                (c (M + 1)) ^ 2 := by
            rw [Finset.sum_range_succ, Nat.dist_self, pow_zero, Complex.one_re, mul_one, ← sq]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j ≤ M + 1 := by
              have := Finset.mem_range.mp hj; omega
            have hd : Nat.dist (M + 1) j = M + 1 - j := by simp only [Nat.dist]; omega
            rw [hd]
            ring
          have hwy_re : (w * y M).re =
              ∑ i ∈ Finset.range (M + 1), c i * (w ^ (M + 1 - i)).re := by
            dsimp only [y]
            rw [Finset.mul_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hsub : M + 1 - i = (M - i) + 1 := by omega
            have hrew : w * ((c i : ℂ) * w ^ (M - i)) = (c i : ℂ) * w ^ (M + 1 - i) := by
              rw [hsub, pow_succ]; ring
            rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
          rw [hinner, hlast, hwy_re, Finset.mul_sum]
          have hsum_eq :
              (∑ i ∈ Finset.range (M + 1), c i * c (M + 1) * (w ^ (M + 1 - i)).re) =
              c (M + 1) * ∑ i ∈ Finset.range (M + 1), c i * (w ^ (M + 1 - i)).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsum_eq, ← Finset.mul_sum]
          ring
        have hnorm_step : ‖y (M + 1)‖ ^ 2 - r ^ 2 * ‖y M‖ ^ 2 =
            2 * c (M + 1) * (w * y M).re + (c (M + 1)) ^ 2 := by
          rw [hy_succ M]
          have h1 : ‖w * y M + (c (M + 1) : ℂ)‖ ^ 2 =
              ‖w * y M‖ ^ 2 + 2 * c (M + 1) * (w * y M).re + (c (M + 1)) ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
            ring
          have h2 : ‖w * y M‖ ^ 2 = r ^ 2 * ‖y M‖ ^ 2 := by
            rw [norm_mul, mul_pow]
          linarith
        rw [hLHS_split, ih, Finset.sum_range_succ]
        linarith
    -- Upper bound on ∑ c_m^2 via triangle inequality + Cauchy-Schwarz
    have hH_le : ∀ M : ℕ,
        (∑ m ∈ Finset.range (M + 1), (c m) ^ 2) ≤
        (1 + r) * (‖y M‖ ^ 2 + (1 + r) * ∑ m ∈ Finset.range M, ‖y m‖ ^ 2) := by
      intro M
      induction M with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, hy0, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        nlinarith [sq_nonneg (c 0)]
      | succ M ih =>
        have hstep : (c (M + 1)) ^ 2 ≤ (1 + r) * (‖y (M + 1)‖ ^ 2 + r * ‖y M‖ ^ 2) := by
          have hceq : (c (M + 1) : ℂ) = y (M + 1) - w * y M := by
            rw [hy_succ M]; ring
          have htri : |c (M + 1)| ≤ ‖y (M + 1)‖ + r * ‖y M‖ := by
            have h1 : |c (M + 1)| = ‖(c (M + 1) : ℂ)‖ := by simp
            rw [h1, hceq]
            calc ‖y (M + 1) - w * y M‖ ≤ ‖y (M + 1)‖ + ‖w * y M‖ := norm_sub_le _ _
              _ = ‖y (M + 1)‖ + r * ‖y M‖ := by rw [norm_mul]
          have hsq : (c (M + 1)) ^ 2 ≤ (‖y (M + 1)‖ + r * ‖y M‖) ^ 2 := by
            have hnonneg : 0 ≤ ‖y (M + 1)‖ + r * ‖y M‖ := by positivity
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (c (M + 1))]) htri
          nlinarith [sq_nonneg (‖y (M + 1)‖ - ‖y M‖)]
        rw [Finset.sum_range_succ (fun m => (c m) ^ 2) (M + 1),
          Finset.sum_range_succ (fun m => ‖y m‖ ^ 2) M]
        nlinarith
    -- Match range (N + 1) sums back to T
    have hH_eq : (∑ m ∈ Finset.range (N + 1), (c m) ^ 2) = H := by
      rw [← Finset.sum_subset hTsub]
      · refine Finset.sum_congr rfl fun i hi => by simp [c, hi]
      · intro i _ hiT; simp [c, hiT]
    have hK_eq : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          c i * c j * (w ^ Nat.dist i j).re) = K w := by
      rw [← Finset.sum_subset hTsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset hTsub]
        · refine Finset.sum_congr rfl fun j hj => by simp [c, hi, hj]
        · intro j _ hjT; simp [c, hjT]
      · intro i _ hiT
        simp [c, hiT]
    have h1 : H ≤ (1 + r) * (‖y N‖ ^ 2 + (1 + r) * ∑ m ∈ Finset.range N, ‖y m‖ ^ 2) :=
      hH_eq ▸ hH_le N
    have h2 : K w = ‖y N‖ ^ 2 + (1 - r ^ 2) * ∑ m ∈ Finset.range N, ‖y m‖ ^ 2 :=
      hK_eq ▸ htoep N
    have hmul : H * (1 - r) ≤ K w * (1 + r) := by
      have h1mr : 0 ≤ 1 - r := by linarith
      have hmul1 : (1 - r) * H ≤
          (1 - r) * ((1 + r) * (‖y N‖ ^ 2 + (1 + r) * ∑ m ∈ Finset.range N, ‖y m‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 h1mr
      have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, ‖y m‖ ^ 2 :=
        Finset.sum_nonneg fun m _ => sq_nonneg _
      nlinarith [sq_nonneg ‖y N‖]
    rw [mul_div_assoc', div_le_iff₀ h1pr]
    linarith
  -- Decompose RHS = (∑ l, K (z l)) + (∑ l, K (conj (z u) * z l))
  have hRHS_part1 : (∑ i ∈ T, ∑ j ∈ T, a i * a j * S (Nat.dist i j)) =
      ∑ l : Fin d, K (z l) := by
    have hS : ∀ k : ℕ, S k = ∑ l : Fin d, ((z l) ^ k).re := fun k => Complex.re_sum _ _
    simp_rw [hS, Finset.mul_sum]
    calc (∑ i ∈ T, ∑ j ∈ T, ∑ l : Fin d, a i * a j * ((z l) ^ Nat.dist i j).re)
        = ∑ i ∈ T, ∑ l : Fin d, ∑ j ∈ T, a i * a j * ((z l) ^ Nat.dist i j).re :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l : Fin d, K (z l) := Finset.sum_comm
  have hRHS_part2 : (∑ i ∈ T, ∑ j ∈ T, a i * a j * P i j * S (Nat.dist i j)) =
      ∑ l : Fin d, K (starRingEnd ℂ (z u) * z l) := by
    have hPS : ∀ i ∈ T, ∀ j ∈ T,
        P i j * S (Nat.dist i j) =
          ∑ l : Fin d, ((starRingEnd ℂ (z u) * z l) ^ Nat.dist i j).re := by
      intro i hi j hj
      set k := Nat.dist i j
      have hreal : (∑ l : Fin d, (z l) ^ k) = ((S k : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [S]
        · rw [Complex.ofReal_im]
          exact him i hi j hj
      have hconj : ((starRingEnd ℂ (z u)) ^ k * ∑ l : Fin d, (z l) ^ k).re = P i j * S k := by
        rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          ← map_pow, Complex.conj_re]
      rw [← hconj, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow]
    calc (∑ i ∈ T, ∑ j ∈ T, a i * a j * P i j * S (Nat.dist i j))
        = ∑ i ∈ T, ∑ j ∈ T, a i * a j * (P i j * S (Nat.dist i j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ T, ∑ j ∈ T, a i * a j *
            ∑ l : Fin d, ((starRingEnd ℂ (z u) * z l) ^ Nat.dist i j).re := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
              rw [hPS i hi j hj]
      _ = ∑ i ∈ T, ∑ j ∈ T,
            ∑ l : Fin d, a i * a j * ((starRingEnd ℂ (z u) * z l) ^ Nat.dist i j).re := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.mul_sum _ _ _
      _ = ∑ i ∈ T, ∑ l : Fin d,
            ∑ j ∈ T, a i * a j * ((starRingEnd ℂ (z u) * z l) ^ Nat.dist i j).re :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l : Fin d, K (starRingEnd ℂ (z u) * z l) := Finset.sum_comm
  have hRHS_eq : (∑ i ∈ T, ∑ j ∈ T, a i * a j * (1 + P i j) * S (Nat.dist i j)) =
      (∑ l : Fin d, K (z l)) + ∑ l : Fin d, K (starRingEnd ℂ (z u) * z l) := by
    rw [← hRHS_part1, ← hRHS_part2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Evaluate u-term of rotated sum = W^2 and u-term of G = 0
  have hrot_u : starRingEnd ℂ (z u) * z u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzu]
    norm_num
  have hK1 : K 1 = W ^ 2 := by
    dsimp only [K, W]
    simp only [one_pow, Complex.one_re, mul_one]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hKrot_u : K (starRingEnd ℂ (z u) * z u) = W ^ 2 := by rw [hrot_u, hK1]
  have hGu : (1 - ‖z u‖) / (1 + ‖z u‖) = 0 := by rw [hzu]; norm_num
  have hG_erase : G = ∑ l ∈ Finset.univ.erase u, (1 - ‖z l‖) / (1 + ‖z l‖) := by
    dsimp only [G]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hGu, zero_add]
  have hsum1 : (∑ l : Fin d, K (z l)) = K (z u) + ∑ l ∈ Finset.univ.erase u, K (z l) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have hsum2 : (∑ l : Fin d, K (starRingEnd ℂ (z u) * z l)) =
      W ^ 2 + ∑ l ∈ Finset.univ.erase u, K (starRingEnd ℂ (z u) * z l) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hKrot_u]
  have hbound_rest :
      2 * H * ∑ l ∈ Finset.univ.erase u, (1 - ‖z l‖) / (1 + ‖z l‖) ≤
        (∑ l ∈ Finset.univ.erase u, K (z l)) +
        ∑ l ∈ Finset.univ.erase u, K (starRingEnd ℂ (z u) * z l) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have hnorm_rot : ‖starRingEnd ℂ (z u) * z l‖ = ‖z l‖ := by
      rw [norm_mul, Complex.norm_conj, hzu, one_mul]
    have hb1 : H * ((1 - ‖z l‖) / (1 + ‖z l‖)) ≤ K (z l) := hK_lower (z l) (hz l)
    have hb2 : H * ((1 - ‖z l‖) / (1 + ‖z l‖)) ≤ K (starRingEnd ℂ (z u) * z l) := by
      have := hK_lower (starRingEnd ℂ (z u) * z l) (by rw [hnorm_rot]; exact hz l)
      rwa [hnorm_rot] at this
    linarith
  have hKu_eq : (∑ i ∈ T, ∑ j ∈ T, a i * a j * P i j) = K (z u) := rfl
  rw [hRHS_eq, hsum1, hsum2, hG_erase, hKu_eq]
  linarith
