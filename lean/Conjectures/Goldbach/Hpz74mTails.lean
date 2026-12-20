import Mathlib.Tactic
import Mathlib.Data.Nat.Dist

theorem Conjectures.Goldbach.Hpz74mTails : (by
  classical
  exact
    ∀ (n : ℕ) (T : Finset ℕ) (a : ℕ → ℝ) (z : ℂ),
      (∀ i ∈ T, i ≤ n) → ‖z‖ ≤ 1 →
      let Y := fun k : ℕ => ∑ i ∈ T.filter (fun i => k ≤ i), (a i : ℂ)*z^(i-k)
      let F := ∑ i ∈ T, ∑ j ∈ T, a i*a j*(z^(Nat.dist i j)).re
      F = ‖Y 0‖^2 + (1-‖z‖^2)*(∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2) ∧
        ((1-‖z‖)/(1+‖z‖))*(∑ i ∈ T, (a i)^2) ≤ F) := by
  classical
  intro n T a z hT hz
  let Y : ℕ → ℂ := fun k => ∑ i ∈ T.filter (fun i => k ≤ i), (a i : ℂ)*z^(i-k)
  let F : ℝ := ∑ i ∈ T, ∑ j ∈ T, a i*a j*(z^(Nat.dist i j)).re
  change F = ‖Y 0‖^2 + (1-‖z‖^2)*(∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2) ∧
    ((1-‖z‖)/(1+‖z‖))*(∑ i ∈ T, (a i)^2) ≤ F
  let r : ℝ := ‖z‖^2
  let c : ℕ → ℕ → ℂ := fun i k => if k ≤ i then (a i : ℂ)*z^(i-k) else 0
  have hYc : ∀ k, Y k = ∑ i ∈ T, c i k := by
    intro k
    dsimp only [Y, c]
    rw [Finset.sum_filter]
  have hstar_real : ∀ u : ℝ, star (u : ℂ) = (u : ℂ) := by
    intro u
    rw [Complex.star_def, Complex.conj_ofReal]
  have hprod_expand : ∀ k, Y k * star (Y k) =
      ∑ i ∈ T, ∑ j ∈ T, c i k * star (c j k) := by
    intro k
    rw [hYc k, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  have hksum : ∀ i ∈ T, ∀ j ∈ T,
      (∑ k ∈ Finset.Icc 1 n, c i k * star (c j k)) =
        ((a i * a j : ℝ) : ℂ) *
          (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k))) := by
    intro i hi j hj
    have hile : i ≤ n := hT i hi
    have hmin_le : min i j ≤ n := le_trans (min_le_left i j) hile
    have hsub : Finset.Icc 1 (min i j) ⊆ Finset.Icc 1 n := by
      intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, le_trans hk.2 hmin_le⟩
    have hzero : ∀ k ∈ Finset.Icc 1 n, k ∉ Finset.Icc 1 (min i j) →
        c i k * star (c j k) = 0 := by
      intro k hk hnot
      have h1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hle_min : ¬ k ≤ min i j := by
        intro hle
        exact hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
      have hnotboth : ¬ (k ≤ i ∧ k ≤ j) := by
        intro hboth
        exact hle_min (le_min hboth.1 hboth.2)
      by_cases hki : k ≤ i
      · have hkj : ¬ k ≤ j := by
          intro hkj
          exact hnotboth ⟨hki, hkj⟩
        have hcj : c j k = 0 := by
          dsimp only [c]
          simp [hkj]
        simp [hcj]
      · have hci : c i k = 0 := by
          dsimp only [c]
          simp [hki]
        simp [hci]
    have hterm : ∀ k ∈ Finset.Icc 1 (min i j),
        c i k * star (c j k) =
          ((a i * a j : ℝ) : ℂ) * (z^(i-k) * star (z^(j-k))) := by
      intro k hk
      have hk_le_min : k ≤ min i j := (Finset.mem_Icc.mp hk).2
      have hki : k ≤ i := le_trans hk_le_min (min_le_left i j)
      have hkj : k ≤ j := le_trans hk_le_min (min_le_right i j)
      dsimp only [c]
      simp only [hki, hkj, ite_true]
      rw [star_mul, hstar_real (a j), Complex.ofReal_mul]
      ring
    calc
      (∑ k ∈ Finset.Icc 1 n, c i k * star (c j k))
          = ∑ k ∈ Finset.Icc 1 (min i j), c i k * star (c j k) := by
              exact (Finset.sum_subset hsub hzero).symm
      _ = ∑ k ∈ Finset.Icc 1 (min i j),
            ((a i * a j : ℝ) : ℂ) * (z^(i-k) * star (z^(j-k))) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hterm k hk
      _ = ((a i * a j : ℝ) : ℂ) *
            (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k))) := by
              rw [Finset.mul_sum]
  have hnorm_re : ∀ y : ℂ, ‖y‖^2 = (y * star y).re := by
    intro y
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnormSq_pow : ∀ t : ℕ, Complex.normSq (z^t) = r^t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [pow_succ, Complex.normSq_mul, ih]
        rw [pow_succ]
        rw [Complex.normSq_eq_norm_sq]
  have hzpow_mul_star : ∀ t : ℕ, z^t * star (z^t) = ((r^t : ℝ) : ℂ) := by
    intro t
    rw [Complex.star_def, Complex.mul_conj, hnormSq_pow]
  have hgeom : ∀ m : ℕ, r^m + (1-r) * (∑ k ∈ Finset.Icc 1 m, r^(m-k)) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_Icc_succ_top (f := fun k => r^((m+1)-k)) (by omega)]
        have hfactor : (∑ k ∈ Finset.Icc 1 m, r^((m+1)-k)) =
            r * (∑ k ∈ Finset.Icc 1 m, r^(m-k)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hfactor]
        have hsubzero : m + 1 - (m + 1) = 0 := by omega
        rw [hsubzero, pow_zero]
        rw [pow_succ]
        have hmul : r * (r^m + (1-r) * (∑ k ∈ Finset.Icc 1 m, r^(m-k))) = r := by
          rw [ih, mul_one]
        nlinarith [hmul]
  have hpairs_le : ∀ i j : ℕ, i ≤ j →
      (z^i * star (z^j) +
        (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(j-k)))).re =
        (z^(j-i)).re := by
    intro i j hij
    have hfac1 : z^i * star (z^j) = star (z^(j-i)) * (z^i * star (z^i)) := by
      have hpow : z^j = z^(j-i) * z^i := by
        rw [← pow_add, Nat.sub_add_cancel hij]
      rw [hpow, star_mul, star_pow]
      ring
    have hsumfac : (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(j-k))) =
        star (z^(j-i)) * (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(i-k))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ i := (Finset.mem_Icc.mp hk).2
      have hpow : z^(j-k) = z^(j-i) * z^(i-k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, star_mul, star_pow]
      ring
    have hsumcast : (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(i-k))) =
        ((∑ k ∈ Finset.Icc 1 i, r^(i-k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact hzpow_mul_star (i-k)
    calc
      (z^i * star (z^j) +
          (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(j-k)))).re
          = (star (z^(j-i)) * (z^i * star (z^i)) +
              (1 - (r:ℂ)) * (star (z^(j-i)) *
                (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(i-k))))).re := by
                rw [hfac1, hsumfac]
      _ = (star (z^(j-i)) * (z^i * star (z^i) +
              (1 - (r:ℂ)) *
                (∑ k ∈ Finset.Icc 1 i, z^(i-k) * star (z^(i-k))))).re := by
              congr 1
              ring
      _ = (star (z^(j-i)) * (((r^i : ℝ) : ℂ) +
              (1 - (r:ℂ)) * (((∑ k ∈ Finset.Icc 1 i, r^(i-k) : ℝ) : ℂ)))).re := by
              rw [hzpow_mul_star i, hsumcast]
      _ = (star (z^(j-i)) * (↑(r^i + (1-r) * (∑ k ∈ Finset.Icc 1 i, r^(i-k))) : ℂ)).re := by
              congr 2
              push_cast
              ring
      _ = (star (z^(j-i)) * 1).re := by
              rw [hgeom i]
              simp
      _ = (star (z^(j-i))).re := by rw [mul_one]
      _ = (z^(j-i)).re := Complex.conj_re _
  have hpairs_ge : ∀ i j : ℕ, j ≤ i →
      (z^i * star (z^j) +
        (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 j, z^(i-k) * star (z^(j-k)))).re =
        (z^(i-j)).re := by
    intro i j hji
    have hfac1 : z^i * star (z^j) = z^(i-j) * (z^j * star (z^j)) := by
      have hpow : z^i = z^(i-j) * z^j := by
        rw [← pow_add, Nat.sub_add_cancel hji]
      rw [hpow]
      ring
    have hsumfac : (∑ k ∈ Finset.Icc 1 j, z^(i-k) * star (z^(j-k))) =
        z^(i-j) * (∑ k ∈ Finset.Icc 1 j, z^(j-k) * star (z^(j-k))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ j := (Finset.mem_Icc.mp hk).2
      have hpow : z^(i-k) = z^(i-j) * z^(j-k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    have hsumcast : (∑ k ∈ Finset.Icc 1 j, z^(j-k) * star (z^(j-k))) =
        ((∑ k ∈ Finset.Icc 1 j, r^(j-k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact hzpow_mul_star (j-k)
    calc
      (z^i * star (z^j) +
          (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 j, z^(i-k) * star (z^(j-k)))).re
          = (z^(i-j) * (z^j * star (z^j)) +
              (1 - (r:ℂ)) * (z^(i-j) *
                (∑ k ∈ Finset.Icc 1 j, z^(j-k) * star (z^(j-k))))).re := by
                rw [hfac1, hsumfac]
      _ = (z^(i-j) * (z^j * star (z^j) +
              (1 - (r:ℂ)) *
                (∑ k ∈ Finset.Icc 1 j, z^(j-k) * star (z^(j-k))))).re := by
              congr 1
              ring
      _ = (z^(i-j) * (((r^j : ℝ) : ℂ) +
              (1 - (r:ℂ)) * (((∑ k ∈ Finset.Icc 1 j, r^(j-k) : ℝ) : ℂ)))).re := by
              rw [hzpow_mul_star j, hsumcast]
      _ = (z^(i-j) * (↑(r^j + (1-r) * (∑ k ∈ Finset.Icc 1 j, r^(j-k))) : ℂ)).re := by
              congr 2
              push_cast
              ring
      _ = (z^(i-j) * 1).re := by
              rw [hgeom j]
              simp
      _ = (z^(i-j)).re := by rw [mul_one]
  have hpairs : ∀ i j : ℕ,
      (z^i * star (z^j) +
        (1 - (r:ℂ)) *
          (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k)))).re =
        (z^(Nat.dist i j)).re := by
    intro i j
    rcases le_total i j with hij | hij
    · have hmin : min i j = i := min_eq_left hij
      rw [hmin]
      have hdist : Nat.dist i j = j - i := by
        rw [Nat.dist_eq_sub_of_le hij]
      rw [hdist]
      exact hpairs_le i j hij
    · have hmin : min i j = j := min_eq_right hij
      rw [hmin]
      have hdist : Nat.dist i j = i - j := by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hij]
      rw [hdist]
      exact hpairs_ge i j hij
  let E : ℂ := Y 0 * star (Y 0) +
    (1 - (r:ℂ)) * ∑ k ∈ Finset.Icc 1 n, Y k * star (Y k)
  have hE_expand : E = ∑ i ∈ T, ∑ j ∈ T,
      (c i 0 * star (c j 0) +
        (1 - (r:ℂ)) * ∑ k ∈ Finset.Icc 1 n, c i k * star (c j k)) := by
    dsimp only [E]
    rw [hprod_expand 0]
    have hinside : (∑ k ∈ Finset.Icc 1 n, Y k * star (Y k)) =
        ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ T, ∑ j ∈ T, c i k * star (c j k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hprod_expand k
    rw [hinside]
    have hBsum : (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ T, ∑ j ∈ T,
          c i k * star (c j k)) =
        ∑ i ∈ T, ∑ j ∈ T,
          (1 - (r:ℂ)) * ∑ k ∈ Finset.Icc 1 n, c i k * star (c j k) := by
      calc
        (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ T, ∑ j ∈ T,
              c i k * star (c j k))
            = ∑ k ∈ Finset.Icc 1 n, (1 - (r:ℂ)) *
                (∑ i ∈ T, ∑ j ∈ T, c i k * star (c j k)) := by
                conv_lhs => rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ T, ∑ j ∈ T,
                (1 - (r:ℂ)) * (c i k * star (c j k)) := by
                apply Finset.sum_congr rfl
                intro k hk
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.mul_sum]
        _ = ∑ i ∈ T, ∑ j ∈ T, ∑ k ∈ Finset.Icc 1 n,
                (1 - (r:ℂ)) * (c i k * star (c j k)) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.sum_comm]
        _ = ∑ i ∈ T, ∑ j ∈ T,
                (1 - (r:ℂ)) * ∑ k ∈ Finset.Icc 1 n, c i k * star (c j k) := by
                apply Finset.sum_congr rfl
                intro i hi
                apply Finset.sum_congr rfl
                intro j hj
                rw [Finset.mul_sum]
    rw [hBsum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
  have hX_re : ∀ i ∈ T, ∀ j ∈ T,
      (c i 0 * star (c j 0) +
        (1 - (r:ℂ)) * ∑ k ∈ Finset.Icc 1 n, c i k * star (c j k)).re =
        a i * a j * (z^(Nat.dist i j)).re := by
    intro i hi j hj
    have hc0i : c i 0 = (a i : ℂ) * z^i := by
      dsimp only [c]
      simp
    have hc0j : c j 0 = (a j : ℂ) * z^j := by
      dsimp only [c]
      simp
    have hterm0 : c i 0 * star (c j 0) =
        ((a i * a j : ℝ) : ℂ) * (z^i * star (z^j)) := by
      rw [hc0i, hc0j, star_mul, hstar_real (a j), Complex.ofReal_mul]
      ring
    have htermk : (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 n, c i k * star (c j k)) =
        (1 - (r:ℂ)) * (((a i * a j : ℝ) : ℂ) *
          (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k)))) := by
      rw [hksum i hi j hj]
    have hXeq : c i 0 * star (c j 0) +
          (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 n, c i k * star (c j k)) =
        ((a i * a j : ℝ) : ℂ) *
          (z^i * star (z^j) +
            (1 - (r:ℂ)) *
              (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k)))) := by
      rw [hterm0, htermk]
      ring
    calc
      (c i 0 * star (c j 0) +
          (1 - (r:ℂ)) * (∑ k ∈ Finset.Icc 1 n, c i k * star (c j k))).re
          = (((a i * a j : ℝ) : ℂ) *
              (z^i * star (z^j) +
                (1 - (r:ℂ)) *
                  (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k))))).re := by
                rw [hXeq]
      _ = a i * a j *
            ((z^i * star (z^j) +
              (1 - (r:ℂ)) *
                (∑ k ∈ Finset.Icc 1 (min i j), z^(i-k) * star (z^(j-k)))).re) := by
                rw [Complex.re_ofReal_mul]
      _ = a i * a j * (z^(Nat.dist i j)).re := by
                rw [hpairs i j]
  have hE_F : E.re = F := by
    rw [hE_expand]
    rw [Complex.re_sum]
    dsimp only [F]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact hX_re i hi j hj
  have hE_re : E.re = ‖Y 0‖^2 +
      (1 - r) * (∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2) := by
    dsimp only [E]
    rw [Complex.add_re]
    have h1 : (Y 0 * star (Y 0)).re = ‖Y 0‖^2 := (hnorm_re (Y 0)).symm
    have hreal : (1 - (r:ℂ)) = ((1 - r : ℝ) : ℂ) := by
      push_cast
      ring
    have hSre : ((∑ k ∈ Finset.Icc 1 n, Y k * star (Y k))).re =
        ∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2 := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact (hnorm_re (Y k)).symm
    rw [h1, hreal, Complex.re_ofReal_mul, hSre]
  have hExact_r : F = ‖Y 0‖^2 +
      (1 - r) * (∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2) := hE_F.symm.trans hE_re
  have hExact : F = ‖Y 0‖^2 +
      (1 - ‖z‖^2) * (∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2) := by
    simpa only [r] using hExact_r
  have hY_succ_zero : Y (n+1) = 0 := by
    dsimp only [Y]
    apply Finset.sum_eq_zero
    intro i hi
    have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
    have hge : n+1 ≤ i := (Finset.mem_filter.mp hi).2
    have hle : i ≤ n := hT i hiT
    omega
  let b : ℕ → ℝ := fun k => if k ∈ T then a k else 0
  have hb_eq : ∀ k : ℕ, ((b k : ℝ) : ℂ) = Y k - z * Y (k+1) := by
    intro k
    have hYk : Y k = ∑ i ∈ T,
        (if k ≤ i then (a i : ℂ)*z^(i-k) else 0) := by
      simpa only [c] using hYc k
    have hzY : z * Y (k+1) = ∑ i ∈ T,
        (if k+1 ≤ i then (a i : ℂ)*z^(i-k) else 0) := by
      rw [hYc (k+1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [c]
      by_cases h : k+1 ≤ i
      · simp only [h, ite_true]
        have hpow : z^(i-(k+1)) * z = z^(i-k) := by
          rw [← pow_succ, show i - (k+1) + 1 = i - k by omega]
        calc
          z * ((a i : ℂ) * z^(i-(k+1)))
              = (a i : ℂ) * (z^(i-(k+1)) * z) := by ring
          _ = (a i : ℂ) * z^(i-k) := by rw [hpow]
      · simp [h]
    rw [hYk, hzY, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ T,
        (if k ≤ i then (a i : ℂ)*z^(i-k) else 0) -
        (if k+1 ≤ i then (a i : ℂ)*z^(i-k) else 0) =
        (if i = k then (a k : ℂ) else 0) := by
      intro i hi
      by_cases hik : i = k
      · subst i
        have hk1 : ¬ k + 1 ≤ k := by omega
        simp [hk1]
      · by_cases hki : k ≤ i
        · have hk1 : k+1 ≤ i := by omega
          simp [hki, hk1, hik]
        · have hk1 : ¬ k+1 ≤ i := by omega
          simp [hki, hk1, hik]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    dsimp only [b]
    by_cases hkT : k ∈ T <;> simp [hkT]
  let S0 : ℝ := ∑ k ∈ Finset.range (n+1), ‖Y k‖^2
  let S1 : ℝ := ∑ k ∈ Finset.range (n+1), ‖Y (k+1)‖^2
  let X : ℝ := ∑ k ∈ Finset.range (n+1), ‖Y k‖ * ‖Y (k+1)‖
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    positivity
  have hc_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
  have hS1_eq : S1 = S0 - ‖Y 0‖^2 := by
    dsimp only [S1, S0]
    have h1 := Finset.sum_range_succ' (fun j => ‖Y j‖^2) (n+1)
    have h2 := Finset.sum_range_succ (fun j => ‖Y j‖^2) (n+1)
    have hz0 : ‖Y (n+1)‖^2 = 0 := by
      rw [hY_succ_zero]
      simp
    linarith
  have hS1_le : S1 ≤ S0 := by
    rw [hS1_eq]
    have h0 : 0 ≤ ‖Y 0‖^2 := sq_nonneg _
    linarith
  have hA_sum : (∑ k ∈ Finset.range (n+1), (b k)^2) = ∑ i ∈ T, (a i)^2 := by
    have hfilter : (Finset.range (n+1)).filter (fun k => k ∈ T) = T := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hkT⟩
        exact hkT
      · intro hkT
        exact ⟨Nat.lt_succ_of_le (hT k hkT), hkT⟩
    calc
      (∑ k ∈ Finset.range (n+1), (b k)^2)
          = ∑ k ∈ Finset.range (n+1), (if k ∈ T then (a k)^2 else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              dsimp only [b]
              by_cases hkT : k ∈ T <;> simp [hkT]
      _ = ∑ k ∈ (Finset.range (n+1)).filter (fun k => k ∈ T), (a k)^2 := by
              rw [Finset.sum_filter]
      _ = ∑ k ∈ T, (a k)^2 := by rw [hfilter]
  have hA_norm : (∑ k ∈ Finset.range (n+1), (b k)^2) =
      ∑ k ∈ Finset.range (n+1), ‖Y k - z * Y (k+1)‖^2 := by
    apply Finset.sum_congr rfl
    intro k hk
    have h1 : ‖((b k : ℝ) : ℂ)‖^2 = (b k)^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
      ring
    rw [← h1, hb_eq k]
  have hterm_bound : ∀ k ∈ Finset.range (n+1),
      ‖Y k - z * Y (k+1)‖^2 ≤ (‖Y k‖ + ‖z‖ * ‖Y (k+1)‖)^2 := by
    intro k hk
    have htri : ‖Y k - z * Y (k+1)‖ ≤ ‖Y k‖ + ‖z * Y (k+1)‖ :=
      norm_sub_le _ _
    have hmul : ‖z * Y (k+1)‖ = ‖z‖ * ‖Y (k+1)‖ := norm_mul _ _
    rw [hmul] at htri
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsum_bound : (∑ k ∈ Finset.range (n+1), ‖Y k - z * Y (k+1)‖^2) ≤
      ∑ k ∈ Finset.range (n+1), (‖Y k‖ + ‖z‖ * ‖Y (k+1)‖)^2 := by
    apply Finset.sum_le_sum
    intro k hk
    exact hterm_bound k hk
  have hRsum : (∑ k ∈ Finset.range (n+1),
      (‖Y k‖ + ‖z‖ * ‖Y (k+1)‖)^2) = S0 + r * S1 + 2 * ‖z‖ * X := by
    dsimp only [S0, S1, X]
    calc
      (∑ k ∈ Finset.range (n+1), (‖Y k‖ + ‖z‖ * ‖Y (k+1)‖)^2)
          = ∑ k ∈ Finset.range (n+1), (‖Y k‖^2 + r * ‖Y (k+1)‖^2 +
              2 * ‖z‖ * (‖Y k‖ * ‖Y (k+1)‖)) := by
              apply Finset.sum_congr rfl
              intro k hk
              dsimp only [r]
              ring
      _ = (∑ k ∈ Finset.range (n+1), ‖Y k‖^2) +
            (∑ k ∈ Finset.range (n+1), r * ‖Y (k+1)‖^2) +
            ∑ k ∈ Finset.range (n+1), 2 * ‖z‖ * (‖Y k‖ * ‖Y (k+1)‖) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (n+1), ‖Y k‖^2) +
            r * (∑ k ∈ Finset.range (n+1), ‖Y (k+1)‖^2) +
            2 * ‖z‖ * (∑ k ∈ Finset.range (n+1), ‖Y k‖ * ‖Y (k+1)‖) := by
              rw [Finset.mul_sum, Finset.mul_sum]
  have hAM : 2 * X ≤ S0 + S1 := by
    dsimp only [X, S0, S1]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    nlinarith [sq_nonneg (‖Y k‖ - ‖Y (k+1)‖)]
  have hA_bound : (∑ k ∈ Finset.range (n+1), (b k)^2) ≤
      (1 + ‖z‖)^2 * S0 := by
    have h1 : (∑ k ∈ Finset.range (n+1), (b k)^2) ≤
        S0 + r * S1 + 2 * ‖z‖ * X := by
      calc
        (∑ k ∈ Finset.range (n+1), (b k)^2)
            = ∑ k ∈ Finset.range (n+1), ‖Y k - z * Y (k+1)‖^2 := hA_norm
        _ ≤ ∑ k ∈ Finset.range (n+1),
              (‖Y k‖ + ‖z‖ * ‖Y (k+1)‖)^2 := hsum_bound
        _ = S0 + r * S1 + 2 * ‖z‖ * X := hRsum
    have hAM_c : 2 * ‖z‖ * X ≤ ‖z‖ * (S0 + S1) := by
      have h := mul_le_mul_of_nonneg_left hAM hc_nonneg
      nlinarith
    have hrS1_le : r * S1 ≤ r * S0 :=
      mul_le_mul_of_nonneg_left hS1_le hr_nonneg
    have hcS1_le : ‖z‖ * S1 ≤ ‖z‖ * S0 :=
      mul_le_mul_of_nonneg_left hS1_le hc_nonneg
    have hr_def : r = ‖z‖^2 := rfl
    have hmain : S0 + r * S1 + 2 * ‖z‖ * X ≤ (1 + ‖z‖)^2 * S0 := by
      nlinarith [hAM_c, hrS1_le, hcS1_le, hr_def]
    exact h1.trans hmain
  have hscan : (∑ k ∈ Finset.range (n+1), (b k)^2) = ∑ i ∈ T, (a i)^2 := hA_sum
  have hS0_eq : S0 = ‖Y 0‖^2 + ∑ k ∈ Finset.Icc 1 n, ‖Y k‖^2 := by
    dsimp only [S0]
    have hset : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : (0:ℕ) ∉ Finset.Icc 1 n := by simp
    rw [hset, Finset.sum_insert h0not]
  have hF_ge : (1 - ‖z‖^2) * S0 ≤ F := by
    rw [hExact, hS0_eq]
    have hY0nn : 0 ≤ ‖Y 0‖^2 := sq_nonneg _
    have hznn : 0 ≤ ‖z‖^2 := sq_nonneg _
    have hprod : 0 ≤ ‖z‖^2 * ‖Y 0‖^2 := mul_nonneg hznn hY0nn
    nlinarith
  have hfactor_nonneg : 0 ≤ (1 - ‖z‖)/(1 + ‖z‖) := by
    apply div_nonneg
    · linarith [hz]
    · linarith [hc_nonneg]
  have hscale : ((1 - ‖z‖)/(1 + ‖z‖)) * ((1 + ‖z‖)^2 * S0) =
      (1 - ‖z‖^2) * S0 := by
    have hcne : (1 + ‖z‖) ≠ 0 := by positivity
    field_simp [hcne]
    ring
  have hLower : ((1 - ‖z‖)/(1 + ‖z‖)) * (∑ i ∈ T, (a i)^2) ≤ F := by
    calc
      ((1 - ‖z‖)/(1 + ‖z‖)) * (∑ i ∈ T, (a i)^2)
          = ((1 - ‖z‖)/(1 + ‖z‖)) * (∑ k ∈ Finset.range (n+1), (b k)^2) := by
              rw [hscan]
      _ ≤ ((1 - ‖z‖)/(1 + ‖z‖)) * ((1 + ‖z‖)^2 * S0) :=
              mul_le_mul_of_nonneg_left hA_bound hfactor_nonneg
      _ = (1 - ‖z‖^2) * S0 := hscale
      _ ≤ F := hF_ge
  exact ⟨hExact, hLower⟩
