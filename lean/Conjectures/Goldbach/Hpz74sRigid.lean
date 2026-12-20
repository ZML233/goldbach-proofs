import Mathlib

private lemma rat_mul_sqrt_eq_zero {n : ℕ} (hn : ¬ IsSquare n) {a b : ℚ}
    (h : (a : ℝ) = (b : ℝ) * Real.sqrt (n : ℝ)) : b = 0 := by
  by_contra hb
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hsqrt : ((a / b : ℚ) : ℝ) = Real.sqrt (n : ℝ) := by
    push_cast
    rw [h]
    field_simp
  exact (irrational_sqrt_natCast_iff.mpr hn) ⟨a / b, hsqrt⟩

private noncomputable def gap (u x : ℕ) : ℝ :=
  ((x + u : ℕ) : ℝ) * Real.sqrt ((x + u : ℕ) : ℝ) - (x : ℝ) * Real.sqrt (x : ℝ)

private lemma sqrt_mul_cast (a b : ℕ) :
    Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg a), ← Nat.cast_mul]

private lemma gap_sq (u x : ℕ) :
    gap u x ^ 2 = (((x + u) ^ 3 + x ^ 3 : ℕ) : ℝ)
      - 2 * ((x * (x + u) : ℕ) : ℝ) * Real.sqrt ((x * (x + u) : ℕ) : ℝ) := by
  have h1 : Real.sqrt (((x + u : ℕ) : ℝ)) ^ 2 = ((x + u : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg (x + u))
  have h2 : Real.sqrt ((x : ℝ)) ^ 2 = (x : ℝ) := Real.sq_sqrt (Nat.cast_nonneg x)
  have hmul : Real.sqrt (((x + u : ℕ) : ℝ)) * Real.sqrt ((x : ℝ))
      = Real.sqrt (((x * (x + u) : ℕ) : ℝ)) := by
    rw [sqrt_mul_cast]
    congr 1
    ring
  have hmid : 2 * (((x + u : ℕ) : ℝ) * Real.sqrt (((x + u : ℕ) : ℝ)))
      * ((x : ℝ) * Real.sqrt (x : ℝ))
      = 2 * (((x + u : ℕ) : ℝ) * (x : ℝ) * Real.sqrt (((x * (x + u) : ℕ) : ℝ))) := by
    rw [← hmul]
    ring
  unfold gap
  rw [sub_sq, mul_pow, mul_pow, h1, h2]
  rw [hmid]
  push_cast
  ring

private lemma phi_cleared_inj {u d e : ℝ} (hu : 0 < u) (hd : 0 < d) (he : 0 < e)
    (h : e ^ 3 * (d + u ^ 2) ^ 2 * (u ^ 2 + 4 * d)
      = d ^ 3 * (e + u ^ 2) ^ 2 * (u ^ 2 + 4 * e)) : d = e := by
  have hkey : e ^ 3 * (d + u ^ 2) ^ 2 * (u ^ 2 + 4 * d)
      - d ^ 3 * (e + u ^ 2) ^ 2 * (u ^ 2 + 4 * e)
      = (e - d) * (9 * u ^ 2 * d ^ 2 * e ^ 2 + 6 * u ^ 4 * d * e * (d + e)
          + u ^ 6 * (d ^ 2 + d * e + e ^ 2)) := by
    ring
  rcases lt_trichotomy d e with hlt | heq | hgt
  · exfalso
    have hed : 0 < e - d := by linarith
    have hu2 : 0 < u ^ 2 := pow_pos hu 2
    have hd2 : 0 < d ^ 2 := pow_pos hd 2
    have he2 : 0 < e ^ 2 := pow_pos he 2
    have hu4 : 0 < u ^ 4 := pow_pos hu 4
    have hu6 : 0 < u ^ 6 := pow_pos hu 6
    have hpe : 0 < d * e := mul_pos hd he
    have hde2 : 0 < d ^ 2 + d * e + e ^ 2 := by positivity
    have hbr : 0 < 9 * u ^ 2 * d ^ 2 * e ^ 2 + 6 * u ^ 4 * d * e * (d + e)
        + u ^ 6 * (d ^ 2 + d * e + e ^ 2) := by positivity
    have hpos : 0 < (e - d) * (9 * u ^ 2 * d ^ 2 * e ^ 2 + 6 * u ^ 4 * d * e * (d + e)
        + u ^ 6 * (d ^ 2 + d * e + e ^ 2)) := mul_pos hed hbr
    linarith
  · exact heq
  · exfalso
    have hed : e - d < 0 := by linarith
    have hu2 : 0 < u ^ 2 := pow_pos hu 2
    have hd2 : 0 < d ^ 2 := pow_pos hd 2
    have he2 : 0 < e ^ 2 := pow_pos he 2
    have hu4 : 0 < u ^ 4 := pow_pos hu 4
    have hu6 : 0 < u ^ 6 := pow_pos hu 6
    have hpe : 0 < d * e := mul_pos hd he
    have hde2 : 0 < d ^ 2 + d * e + e ^ 2 := by positivity
    have hbr : 0 < 9 * u ^ 2 * d ^ 2 * e ^ 2 + 6 * u ^ 4 * d * e * (d + e)
        + u ^ 6 * (d ^ 2 + d * e + e ^ 2) := by positivity
    have hneg : (e - d) * (9 * u ^ 2 * d ^ 2 * e ^ 2 + 6 * u ^ 4 * d * e * (d + e)
        + u ^ 6 * (d ^ 2 + d * e + e ^ 2)) < 0 := mul_neg_of_neg_of_pos hed hbr
    linarith

theorem Conjectures.Goldbach.Hpz74sRigid : (by
  classical
  exact
    ∀ (u j h k l : ℕ), 0 < u → 0 < j → 0 < h → 0 < k → 0 < l →
      let F := fun x : ℕ => (x:ℝ)*Real.sqrt (x:ℝ)
      let D := fun x y : ℕ => (F (x+u) - F x) / Real.sqrt (y:ℝ)
      ¬ IsSquare (j*(j+u)) → D j h = D k l → j = k ∧ h = l) := by
  classical
  intro u j h k l hu hj hh hk hl F D hns heq
  have hD : gap u j / Real.sqrt (h : ℝ) = gap u k / Real.sqrt (l : ℝ) := by
    have hx : D j h = gap u j / Real.sqrt (h : ℝ) := rfl
    have hy : D k l = gap u k / Real.sqrt (l : ℝ) := rfl
    rw [hx, hy] at heq
    exact heq
  have hhu : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hlu : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hju : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hku : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have huu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hsh : Real.sqrt (h : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hhu)
  have hsl : Real.sqrt (l : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlu)
  have hcross : gap u j * Real.sqrt (l : ℝ) = gap u k * Real.sqrt (h : ℝ) := by
    rw [div_eq_div_iff hsh hsl] at hD
    exact hD
  have hsq1 : gap u j ^ 2 * (l : ℝ) = gap u k ^ 2 * (h : ℝ) := by
    have hq := congrArg (fun t : ℝ => t ^ 2) hcross
    simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l), Real.sq_sqrt (Nat.cast_nonneg h)] using hq
  set d : ℕ := j * (j + u) with hd
  set e : ℕ := k * (k + u) with he
  set Pj : ℕ := (j + u) ^ 3 + j ^ 3 with hPj
  set Pk : ℕ := (k + u) ^ 3 + k ^ 3 with hPk
  have hgj : gap u j ^ 2 = (Pj : ℝ) - 2 * (d : ℝ) * Real.sqrt (d : ℝ) := by
    rw [gap_sq u j, ← hd, ← hPj]
  have hgk : gap u k ^ 2 = (Pk : ℝ) - 2 * (e : ℝ) * Real.sqrt (e : ℝ) := by
    rw [gap_sq u k, ← he, ← hPk]
  have hlin : (l : ℝ) * ((Pj : ℝ) - 2 * (d : ℝ) * Real.sqrt (d : ℝ))
      = (h : ℝ) * ((Pk : ℝ) - 2 * (e : ℝ) * Real.sqrt (e : ℝ)) := by
    have hq := hsq1
    rw [hgj, hgk] at hq
    linarith
  set Rq : ℚ := (l : ℚ) * (Pj : ℚ) - (h : ℚ) * (Pk : ℚ) with hRq
  have hR : (Rq : ℝ) = 2 * (l : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)
      - 2 * (h : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ) := by
    rw [hRq]
    push_cast
    linarith
  have hdpos : 0 < d := by rw [hd]; exact Nat.mul_pos hj (Nat.add_pos_left hj u)
  have hepos : 0 < e := by rw [he]; exact Nat.mul_pos hk (Nat.add_pos_left hk u)
  have hde_sq : IsSquare (d * e) := by
    by_contra hne
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
    have hsqd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0
    have hsqe : Real.sqrt (e : ℝ) ^ 2 = (e : ℝ) := Real.sq_sqrt he0
    have hmul : Real.sqrt (d : ℝ) * Real.sqrt (e : ℝ) = Real.sqrt ((d * e : ℕ) : ℝ) :=
      sqrt_mul_cast d e
    have hsqR : (Rq : ℝ) ^ 2 = 4 * (l : ℝ) ^ 2 * (d : ℝ) ^ 3 + 4 * (h : ℝ) ^ 2 * (e : ℝ) ^ 3
        - 8 * (l : ℝ) * (h : ℝ) * (d : ℝ) * (e : ℝ) * Real.sqrt ((d * e : ℕ) : ℝ) := by
      rw [hR]
      have hd2 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := by
        rw [← sq]; exact hsqd
      have he2 : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := by
        rw [← sq]; exact hsqe
      calc (2 * (l : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)
              - 2 * (h : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ)) ^ 2
          = (2 * (l : ℝ) * (d : ℝ)) ^ 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))
              - 2 * (2 * (l : ℝ) * (d : ℝ)) * (2 * (h : ℝ) * (e : ℝ))
                * (Real.sqrt (d : ℝ) * Real.sqrt (e : ℝ))
              + (2 * (h : ℝ) * (e : ℝ)) ^ 2 * (Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ)) := by ring
        _ = 4 * (l : ℝ) ^ 2 * (d : ℝ) ^ 3 - 8 * (l : ℝ) * (h : ℝ) * (d : ℝ) * (e : ℝ)
              * Real.sqrt ((d * e : ℕ) : ℝ) + 4 * (h : ℝ) ^ 2 * (e : ℝ) ^ 3 := by
            rw [hd2, he2, hmul]; ring
        _ = 4 * (l : ℝ) ^ 2 * (d : ℝ) ^ 3 + 4 * (h : ℝ) ^ 2 * (e : ℝ) ^ 3
              - 8 * (l : ℝ) * (h : ℝ) * (d : ℝ) * (e : ℝ) * Real.sqrt ((d * e : ℕ) : ℝ) := by ring
    have hEq : ((4 * (l : ℚ) ^ 2 * (d : ℚ) ^ 3 + 4 * (h : ℚ) ^ 2 * (e : ℚ) ^ 3 - Rq ^ 2 : ℚ) : ℝ)
        = ((8 * (l : ℚ) * (h : ℚ) * (d : ℚ) * (e : ℚ) : ℚ) : ℝ) * Real.sqrt ((d * e : ℕ) : ℝ) := by
      push_cast
      have hmm : Real.sqrt ((d : ℝ) * (e : ℝ)) = Real.sqrt ((d * e : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), sqrt_mul_cast]
      rw [hmm]
      linarith [hsqR]
    have hb0 := rat_mul_sqrt_eq_zero hne hEq
    have hB : (8 * (l : ℚ) * (h : ℚ) * (d : ℚ) * (e : ℚ)) ≠ 0 := by
      have hlq : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl
      have hhq : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
      have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
      have heq' : (0 : ℚ) < (e : ℚ) := by exact_mod_cast hepos
      positivity
    exact hB hb0
  rcases hde_sq with ⟨m, hm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      rw [h0] at hm
      have hzero : d * e = 0 := by simpa using hm
      rcases Nat.mul_eq_zero.mp hzero with h | h
      · omega
      · omega
    · exact h0
  have hsqrt_de : Real.sqrt ((d * e : ℕ) : ℝ) = (m : ℝ) := by
    rw [hm]
    push_cast
    rw [← sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
  have hmulde : Real.sqrt (d : ℝ) * Real.sqrt (e : ℝ) = (m : ℝ) := by
    rw [sqrt_mul_cast d e, hsqrt_de]
  have hRd : (Rq : ℝ) * Real.sqrt (d : ℝ)
      = 2 * (l : ℝ) * (d : ℝ) ^ 2 - 2 * (h : ℝ) * (e : ℝ) * (m : ℝ) := by
    rw [hR]
    have hcomm : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := by
      rw [← sq, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hcomm2 : Real.sqrt (e : ℝ) * Real.sqrt (d : ℝ) = (m : ℝ) := by
      rw [mul_comm, hmulde]
    calc (2 * (l : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)
            - 2 * (h : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ)) * Real.sqrt (d : ℝ)
        = 2 * (l : ℝ) * (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))
            - 2 * (h : ℝ) * (e : ℝ) * (Real.sqrt (e : ℝ) * Real.sqrt (d : ℝ)) := by ring
      _ = 2 * (l : ℝ) * (d : ℝ) ^ 2 - 2 * (h : ℝ) * (e : ℝ) * (m : ℝ) := by
            rw [hcomm, hcomm2]; ring
  have hnsd : ¬ IsSquare d := by rw [hd]; exact hns
  have hRq0 : Rq = 0 := by
    have ha : ((2 * (l : ℚ) * (d : ℚ) ^ 2 - 2 * (h : ℚ) * (e : ℚ) * (m : ℚ) : ℚ) : ℝ)
        = (Rq : ℝ) * Real.sqrt (d : ℝ) := by
      push_cast
      exact hRd.symm
    exact rat_mul_sqrt_eq_zero hnsd ha
  have hi : (l : ℝ) * (Pj : ℝ) = (h : ℝ) * (Pk : ℝ) := by
    have hc : ((l : ℚ) * (Pj : ℚ) - (h : ℚ) * (Pk : ℚ) : ℚ) = 0 := by
      rw [← hRq]
      exact hRq0
    have hcR := congrArg (fun t : ℚ => (t : ℝ)) hc
    push_cast at hcR
    linarith
  have hii : (l : ℝ) * (d : ℝ) ^ 2 = (h : ℝ) * (e : ℝ) * (m : ℝ) := by
    have hq := hRd
    rw [hRq0] at hq
    have h' : (0 : ℝ) = 2 * (l : ℝ) * (d : ℝ) ^ 2 - 2 * (h : ℝ) * (e : ℝ) * (m : ℝ) := by
      simpa using hq
    linarith
  have h2j : ((2 * j + u : ℕ) : ℝ) ^ 2 = (u : ℝ) ^ 2 + 4 * (d : ℝ) := by
    rw [hd]; push_cast; ring
  have h2k : ((2 * k + u : ℕ) : ℝ) ^ 2 = (u : ℝ) ^ 2 + 4 * (e : ℝ) := by
    rw [he]; push_cast; ring
  have hPje : (Pj : ℝ) = ((2 * j + u : ℕ) : ℝ) * ((d : ℝ) + (u : ℝ) ^ 2) := by
    rw [hPj, hd]; push_cast; ring
  have hPke : (Pk : ℝ) = ((2 * k + u : ℕ) : ℝ) * ((e : ℝ) + (u : ℝ) ^ 2) := by
    rw [hPk, he]; push_cast; ring
  have hPj2 : (Pj : ℝ) ^ 2 = ((u : ℝ) ^ 2 + 4 * (d : ℝ)) * ((d : ℝ) + (u : ℝ) ^ 2) ^ 2 := by
    rw [hPje, mul_pow, h2j]
  have hPk2 : (Pk : ℝ) ^ 2 = ((u : ℝ) ^ 2 + 4 * (e : ℝ)) * ((e : ℝ) + (u : ℝ) ^ 2) ^ 2 := by
    rw [hPke, mul_pow, h2k]
  have hi2 : (l : ℝ) ^ 2 * (Pj : ℝ) ^ 2 = (h : ℝ) ^ 2 * (Pk : ℝ) ^ 2 := by
    have hq : ((l : ℝ) * (Pj : ℝ)) ^ 2 = ((h : ℝ) * (Pk : ℝ)) ^ 2 :=
      congrArg (fun t : ℝ => t ^ 2) hi
    calc (l : ℝ) ^ 2 * (Pj : ℝ) ^ 2 = ((l : ℝ) * (Pj : ℝ)) ^ 2 := by ring
      _ = ((h : ℝ) * (Pk : ℝ)) ^ 2 := hq
      _ = (h : ℝ) ^ 2 * (Pk : ℝ) ^ 2 := by ring
  have hm2 : (m : ℝ) ^ 2 = (d : ℝ) * (e : ℝ) := by
    rw [← Nat.cast_mul, hm]
    push_cast
    ring
  have hii2 : (l : ℝ) ^ 2 * (d : ℝ) ^ 3 = (h : ℝ) ^ 2 * (e : ℝ) ^ 3 := by
    have hsq := congrArg (fun t : ℝ => t ^ 2) hii
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hEq : (l : ℝ) ^ 2 * (d : ℝ) ^ 3 * (d : ℝ)
        = (h : ℝ) ^ 2 * (e : ℝ) ^ 3 * (d : ℝ) := by
      calc (l : ℝ) ^ 2 * (d : ℝ) ^ 3 * (d : ℝ) = ((l : ℝ) * (d : ℝ) ^ 2) ^ 2 := by ring
        _ = ((h : ℝ) * (e : ℝ) * (m : ℝ)) ^ 2 := hsq
        _ = (h : ℝ) ^ 2 * (e : ℝ) ^ 3 * (d : ℝ) := by
              rw [mul_pow, mul_pow, hm2]; ring
    exact mul_right_cancel₀ (ne_of_gt hdposR) hEq
  have hstep : (Pj : ℝ) ^ 2 * (e : ℝ) ^ 3 = (Pk : ℝ) ^ 2 * (d : ℝ) ^ 3 := by
    have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have key : (l : ℝ) ^ 2 * ((Pj : ℝ) ^ 2 * (e : ℝ) ^ 3)
        = (l : ℝ) ^ 2 * ((Pk : ℝ) ^ 2 * (d : ℝ) ^ 3) := by
      calc (l : ℝ) ^ 2 * ((Pj : ℝ) ^ 2 * (e : ℝ) ^ 3)
          = ((l : ℝ) ^ 2 * (Pj : ℝ) ^ 2) * (e : ℝ) ^ 3 := by ring
        _ = ((h : ℝ) ^ 2 * (Pk : ℝ) ^ 2) * (e : ℝ) ^ 3 := by rw [hi2]
        _ = (Pk : ℝ) ^ 2 * ((h : ℝ) ^ 2 * (e : ℝ) ^ 3) := by ring
        _ = (Pk : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (d : ℝ) ^ 3) := by rw [← hii2]
        _ = (l : ℝ) ^ 2 * ((Pk : ℝ) ^ 2 * (d : ℝ) ^ 3) := by ring
    exact mul_left_cancel₀ (ne_of_gt hl2) key
  have hphi : (e : ℝ) ^ 3 * ((d : ℝ) + (u : ℝ) ^ 2) ^ 2 * ((u : ℝ) ^ 2 + 4 * (d : ℝ))
      = (d : ℝ) ^ 3 * ((e : ℝ) + (u : ℝ) ^ 2) ^ 2 * ((u : ℝ) ^ 2 + 4 * (e : ℝ)) := by
    have hq := hstep
    rw [hPj2, hPk2] at hq
    linarith
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hepos
  have hdeR : (d : ℝ) = (e : ℝ) := phi_cleared_inj huu hdR heR hphi
  have hde : d = e := Nat.cast_injective hdeR
  have hjk : j = k := by
    have hdm : j * (j + u) = k * (k + u) := by rw [← hd, ← he, hde]
    have hdmZ : (j : ℤ) * (j + u) = (k : ℤ) * (k + u) := by exact_mod_cast hdm
    have hfac : ((j : ℤ) - k) * ((j : ℤ) + k + u) = 0 := by nlinarith
    have hpos : (0 : ℤ) < (j : ℤ) + k + u := by
      have h1 : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
      have h2 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      have h3 : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
      linarith
    have hzk : (j : ℤ) - k = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact h
      · linarith
    have hjkZ : (j : ℤ) = (k : ℤ) := by linarith
    exact_mod_cast hjkZ
  have hPkPj : (Pk : ℝ) = (Pj : ℝ) := by
    rw [hPke, hPje, ← hjk, ← hde]
  have hPjpos : (0 : ℝ) < (Pj : ℝ) := by
    have hnat : 0 < Pj := by rw [hPj]; positivity
    exact_mod_cast hnat
  have hhl : h = l := by
    have h1 : (l : ℝ) * (Pj : ℝ) = (h : ℝ) * (Pj : ℝ) := by
      rw [hPkPj] at hi
      exact hi
    have h2 : (l : ℝ) = (h : ℝ) := mul_right_cancel₀ (ne_of_gt hPjpos) h1
    exact (Nat.cast_injective h2).symm
  exact ⟨hjk, hhl⟩
