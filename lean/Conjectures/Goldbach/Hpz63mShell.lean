import Mathlib

open Finset

private noncomputable def shellX (r : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h + 1, i =>
      if i = 0 then 0
      else if Nat.mod i 2 = 0 then shellX r h (Nat.div i 2) else r ^ h

private lemma shellX_zero (r : ℝ) : ∀ h : ℕ, shellX r h 0 = 0
  | 0 => by simp [shellX]
  | h + 1 => by simp [shellX]

private lemma shellX_even (r : ℝ) (h k : ℕ) :
    shellX r (h + 1) (2 * k) = shellX r h k := by
  cases k with
  | zero =>
      rw [shellX_zero r (h + 1), shellX_zero r h]
  | succ k =>
      have hne : 2 * (k + 1) ≠ 0 := by omega
      have hmod : Nat.mod (2 * (k + 1)) 2 = 0 := by
        exact Nat.mul_mod_right 2 (k + 1)
      have hdiv : Nat.div (2 * (k + 1)) 2 = k + 1 := by
        exact Nat.mul_div_right (m := 2) (k + 1) (by norm_num)
      simp [shellX, hne, hmod, hdiv]

private lemma shellX_odd (r : ℝ) (h k : ℕ) :
    shellX r (h + 1) (2 * k + 1) = r ^ h := by
  have hmodv : Nat.mod (2 * k + 1) 2 = 1 := by
    rw [Nat.add_comm (2 * k) 1]
    exact Nat.add_mul_mod_self_left 1 2 k
  simp [shellX, hmodv]

private lemma shellX_odd_any (r : ℝ) (h j : ℕ) (hj : Nat.mod j 2 = 1) :
    shellX r (h + 1) j = r ^ h := by
  have hne : j ≠ 0 := by
    intro h0
    rw [h0] at hj
    norm_num at hj
  have hmod : Nat.mod j 2 ≠ 0 := by omega
  simp [shellX, hne, hmod]

private lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), f i) =
      ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hnum : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hnum, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

private lemma mod_mul_two (x M : ℕ) :
    Nat.mod (2 * x) (2 * M) = 2 * Nat.mod x M := by
  have h := Nat.mul_mod_mul_right 2 x M
  rw [Nat.mul_comm 2 x, Nat.mul_comm 2 M, Nat.mul_comm 2 (Nat.mod x M)]
  exact h

private lemma shellX_sum_sq (r : ℝ) (hr2 : r ^ 2 = (1 : ℝ) / 2) (h : ℕ) :
    (∑ i ∈ Finset.range (2 ^ h), (shellX r h i) ^ 2) = (h : ℝ) := by
  induction h with
  | zero => simp [shellX]
  | succ h ih =>
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by
        rw [pow_succ, Nat.mul_comm]
      rw [hpow, sum_range_two_mul]
      have hcongr :
          (∑ k ∈ Finset.range (2 ^ h), ((shellX r (h + 1) (2 * k)) ^ 2 +
              (shellX r (h + 1) (2 * k + 1)) ^ 2)) =
            ∑ k ∈ Finset.range (2 ^ h), ((shellX r h k) ^ 2 + (r ^ h) ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [shellX_even r h k, shellX_odd r h k]
      rw [hcongr, Finset.sum_add_distrib, ih]
      have hconst : (∑ k ∈ Finset.range (2 ^ h), (r ^ h) ^ 2) = (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hrt : (r ^ h) ^ 2 = (r ^ 2) ^ h := by
          rw [← pow_mul, Nat.mul_comm h 2, pow_mul]
        rw [hrt, hr2]
        have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by
          push_cast
          rfl
        rw [hcast]
        rw [← mul_pow]
        norm_num
      rw [hconst]
      push_cast
      ring

private noncomputable def shellF (r : ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ h),
    (2 * shellX r h i + shellX r h (Nat.mod (2 * i) (2 ^ h))) ^ 2

private lemma shellF_one (r : ℝ) : shellF r 1 = 4 := by
  rw [shellF]
  change (∑ i ∈ Finset.range 2, (2 * shellX r 1 i + shellX r 1 (Nat.mod (2 * i) 2)) ^ 2) = 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : Nat.mod 0 2 = 0 := by decide
  norm_num [shellX, h0]

private lemma shell_r_sq : (-(Real.sqrt 2 / 2)) ^ 2 = (1 : ℝ) / 2 := by
  rw [neg_sq, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

private lemma shellF_step (r : ℝ) (hr : r = -(Real.sqrt 2 / 2)) (t : ℕ) :
    shellF r (t + 2) = shellF r (t + 1) + (2 - Real.sqrt 2) ^ 2 := by
  have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by
    rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, Nat.mul_comm]
  rw [shellF, hpow, sum_range_two_mul]
  have heven :
      (∑ k ∈ Finset.range (2 ^ (t + 1)),
          (2 * shellX r (t + 2) (2 * k) +
            shellX r (t + 2) (Nat.mod (2 * (2 * k)) (2 * 2 ^ (t + 1)))) ^ 2) =
        shellF r (t + 1) := by
    rw [shellF]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [shellX_even r (t + 1) k, mod_mul_two (2 * k) (2 ^ (t + 1)),
      shellX_even r (t + 1) (Nat.mod (2 * k) (2 ^ (t + 1)))]
  have hjmod : ∀ k : ℕ,
      Nat.mod (Nat.mod (2 * k + 1) (2 ^ (t + 1))) 2 = 1 := by
    intro k
    have hdvd : 2 ∣ 2 ^ (t + 1) := by
      refine ⟨2 ^ t, ?_⟩
      rw [pow_succ, Nat.mul_comm]
    have h' : Nat.mod (Nat.mod (2 * k + 1) (2 ^ (t + 1))) 2 =
        Nat.mod (2 * k + 1) 2 :=
      Nat.mod_mod_of_dvd (a := 2 * k + 1) (b := 2 ^ (t + 1)) (c := 2) hdvd
    have hodd : Nat.mod (2 * k + 1) 2 = 1 := by
      rw [Nat.add_comm (2 * k) 1]
      exact Nat.add_mul_mod_self_left 1 2 k
    rw [hodd] at h'
    exact h'
  have hodd :
      (∑ k ∈ Finset.range (2 ^ (t + 1)),
          (2 * shellX r (t + 2) (2 * k + 1) +
            shellX r (t + 2) (Nat.mod (2 * (2 * k + 1)) (2 * 2 ^ (t + 1)))) ^ 2) =
        ∑ k ∈ Finset.range (2 ^ (t + 1)), (2 * r ^ (t + 1) + r ^ t) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [shellX_odd r (t + 1) k, mod_mul_two (2 * k + 1) (2 ^ (t + 1)),
      shellX_even r (t + 1) (Nat.mod (2 * k + 1) (2 ^ (t + 1))),
      shellX_odd_any r t (Nat.mod (2 * k + 1) (2 ^ (t + 1))) (hjmod k)]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 :=
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr2 : r ^ 2 = (1 : ℝ) / 2 := by
    rw [hr]
    exact shell_r_sq
  have h2r1 : 2 * r + 1 = 1 - Real.sqrt 2 := by
    rw [hr]
    ring
  have hconst : 2 * (2 * r + 1) ^ 2 = (2 - Real.sqrt 2) ^ 2 := by
    rw [h2r1]
    nlinarith [hs2]
  have hrt : (r ^ t) ^ 2 = ((1 : ℝ) / 2) ^ t := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul, hr2]
  have hodd_const :
      (∑ k ∈ Finset.range (2 ^ (t + 1)), (2 * r ^ (t + 1) + r ^ t) ^ 2) =
        (2 - Real.sqrt 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((2 ^ (t + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (t + 1) := by
      push_cast
      rfl
    rw [hcast]
    have hv : 2 * r ^ (t + 1) + r ^ t = (2 * r + 1) * r ^ t := by
      rw [pow_succ]
      ring
    rw [hv, mul_pow, hrt]
    calc
      (2 : ℝ) ^ (t + 1) * ((2 * r + 1) ^ 2 * ((1 : ℝ) / 2) ^ t) =
          ((2 : ℝ) ^ t * ((1 : ℝ) / 2) ^ t) * (2 * (2 * r + 1) ^ 2) := by
            rw [pow_succ]
            ring
      _ = 2 * (2 * r + 1) ^ 2 := by
            have hone : (2 : ℝ) ^ t * ((1 : ℝ) / 2) ^ t = 1 := by
              rw [← mul_pow]
              norm_num
            rw [hone]
            ring
      _ = (2 - Real.sqrt 2) ^ 2 := hconst
  rw [Finset.sum_add_distrib, heven, hodd, hodd_const]

private lemma shellF_formula (r : ℝ) (hr : r = -(Real.sqrt 2 / 2)) (h : ℕ)
    (hh : 0 < h) :
    shellF r h = 4 + ((h : ℝ) - 1) * (2 - Real.sqrt 2) ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  clear hh
  induction t with
  | zero =>
      rw [shellF_one]
      norm_num
  | succ t ih =>
      rw [shellF_step r hr t, ih]
      push_cast
      ring

theorem Conjectures.Goldbach.Hpz63mShell : (by
  classical
  exact
    ∀ h : ℕ, 0 < h →
      let N := 2^h
      ∃ x : ℕ → ℝ, x 0 = 0 ∧
        (∑ i ∈ Finset.range N, (x i)^2) = (h : ℝ) ∧
        (∑ i ∈ Finset.range N, (2*x i + x (Nat.mod (2*i) N))^2) =
          4 + ((h : ℝ)-1)*(2-Real.sqrt 2)^2) := by
  classical
  intro h hh
  dsimp only
  let r : ℝ := -(Real.sqrt 2 / 2)
  refine ⟨shellX r h, ?_, ?_, ?_⟩
  · exact shellX_zero r h
  · exact shellX_sum_sq r (by simpa [r] using shell_r_sq) h
  · exact shellF_formula r rfl h hh