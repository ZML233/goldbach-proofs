import Mathlib

private lemma diff_step_range (F : ℕ → ℚ) (x : ℕ) :
    F (x+1) - F x = (F 1 - F 0) +
      ∑ t ∈ Finset.range x, (F (t+2) - 2*F (t+1) + F t) := by
  induction x with
  | zero => simp
  | succ x ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring

private lemma taylor_range (F : ℕ → ℚ) (x : ℕ) :
    F x = F 0 + (x:ℚ)*(F 1 - F 0) +
      ∑ s ∈ Finset.range x,
        (((x:ℚ) - ((s+1:ℕ):ℚ)) * (F (s+2) - 2*F (s+1) + F s)) := by
  induction x with
  | zero => simp
  | succ x ih =>
      rw [Finset.sum_range_succ]
      have hlast : ((↑(x+1) : ℚ) - ((x+1 : ℕ) : ℚ)) *
          (F (x+2) - 2*F (x+1) + F x) = 0 := by ring
      rw [hlast, add_zero]
      have hstep := diff_step_range F x
      rw [show F (x+1) = F x + (F (x+1) - F x) from by ring]
      rw [hstep, ih]
      have hS3 : (∑ s ∈ Finset.range x,
            ((↑(x+1) : ℚ) - ((s+1:ℕ):ℚ)) * (F (s+2) - 2*F (s+1) + F s)) =
          (∑ s ∈ Finset.range x,
            (((x:ℚ) - ((s+1:ℕ):ℚ)) * (F (s+2) - 2*F (s+1) + F s))) +
          (∑ s ∈ Finset.range x, (F (s+2) - 2*F (s+1) + F s)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        have hcast : (↑(x+1) : ℚ) = (↑x : ℚ) + 1 := by push_cast; ring
        rw [hcast]
        ring
      rw [hS3]
      push_cast
      ring

private lemma min_sum_lower (n c h b t : ℕ) (x : Fin n → ℕ)
    (hx : ∀ i, x i ≤ c) (hsum : (∑ i, x i) = h*c+b)
    (ht : 0 < t) (htc : t < c) :
    (h*t + min b t : ℕ) ≤ ∑ i, min (x i) t := by
  classical
  let S : ℚ := ∑ i, (if t < x i then ((x i : ℚ) - t) else 0)
  have hpt : ∀ i, ((min (x i) t : ℕ) : ℚ) =
      (x i : ℚ) - (if t < x i then ((x i : ℚ) - t) else 0) := by
    intro i
    by_cases hti : t < x i
    · rw [if_pos hti]
      have hmin : min (x i) t = t := Nat.min_eq_right (le_of_lt hti)
      rw [hmin]
      ring
    · rw [if_neg hti]
      have hle : x i ≤ t := le_of_not_gt hti
      have hmin : min (x i) t = x i := Nat.min_eq_left hle
      rw [hmin]
      simp
  have hsum_x : ∑ i, (x i : ℚ) = ((h*c+b : ℕ) : ℚ) := by
    have := congrArg (fun y : ℕ => (y:ℚ)) hsum
    simpa using this
  have hmin_sum : ∑ i, ((min (x i) t : ℕ) : ℚ) = ((h*c+b : ℕ) : ℚ) - S := by
    calc ∑ i, ((min (x i) t : ℕ) : ℚ)
        = ∑ i, ((x i : ℚ) - (if t < x i then ((x i : ℚ) - t) else 0)) := by
          apply Finset.sum_congr rfl; intro i hi; exact hpt i
      _ = (∑ i, (x i : ℚ)) - S := by
          rw [Finset.sum_sub_distrib]
      _ = ((h*c+b : ℕ) : ℚ) - S := by rw [hsum_x]
  have hkeybt : (b:ℚ) - t ≤ ((b - t : ℕ) : ℚ) := by
    by_cases hbt : t ≤ b
    · have hcast : ((b - t : ℕ) : ℚ) = (b:ℚ) - t := by
        rw [Nat.cast_sub hbt]
      linarith
    · have hbt' : b < t := lt_of_not_ge hbt
      have hzero : b - t = 0 := Nat.sub_eq_zero_of_le (le_of_lt hbt')
      have hbtq : (b:ℚ) < t := by exact_mod_cast hbt'
      rw [hzero]
      simp
      linarith
  have hle_target : S ≤ (h:ℚ)*((c:ℚ) - t) + ((b - t : ℕ) : ℚ) := by
    let K := Finset.univ.filter (fun i : Fin n => t < x i)
    have hSrewrite : S = ∑ i ∈ K, ((x i : ℚ) - t) := by
      dsimp only [S]
      rw [← Finset.sum_filter]
    have hptK : ∀ i ∈ K, ((x i : ℚ) - t) ≤ (c:ℚ) - t := by
      intro i hi
      have hxi : x i ≤ c := hx i
      have : (x i : ℚ) ≤ c := by exact_mod_cast hxi
      linarith
    have hbound1 : S ≤ (K.card : ℚ) * ((c:ℚ) - t) := by
      rw [hSrewrite]
      calc ∑ i ∈ K, ((x i : ℚ) - t) ≤ ∑ i ∈ K, ((c:ℚ) - t) :=
            Finset.sum_le_sum hptK
        _ = (K.card : ℚ) * ((c:ℚ) - t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsumK : ∑ i ∈ K, x i ≤ ∑ i, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi hnot => Nat.zero_le _)
    have hbound2 : S ≤ ((h*c+b : ℕ) : ℚ) - (K.card : ℚ) * t := by
      have hK : S = ((∑ i ∈ K, x i : ℕ) : ℚ) - (K.card : ℚ) * t := by
        rw [hSrewrite, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
      rw [hK]
      have hsumK' : ∑ i ∈ K, x i ≤ h*c+b := le_trans hsumK (le_of_eq hsum)
      have hle : ((∑ i ∈ K, x i : ℕ) : ℚ) ≤ ((h*c+b : ℕ) : ℚ) := by
        exact_mod_cast hsumK'
      linarith
    by_cases hk : K.card ≤ h
    · calc S ≤ (K.card : ℚ) * ((c:ℚ) - t) := hbound1
        _ ≤ (h:ℚ) * ((c:ℚ) - t) := by
              have hcc : 0 ≤ (c:ℚ) - t := by
                have : (t:ℚ) < c := by exact_mod_cast htc
                linarith
              have hk' : (K.card : ℚ) ≤ h := by exact_mod_cast hk
              nlinarith
        _ ≤ (h:ℚ)*((c:ℚ) - t) + ((b - t : ℕ) : ℚ) := by
              have hb0 : 0 ≤ ((b - t : ℕ) : ℚ) := by positivity
              linarith
    · have hkgt : h < K.card := lt_of_not_ge hk
      have hKg : (h:ℚ) + 1 ≤ (K.card : ℚ) := by
        have hh1 : h + 1 ≤ K.card := by omega
        exact_mod_cast hh1
      have htq : (0:ℚ) ≤ t := by positivity
      have hstep : ((h*c+b : ℕ) : ℚ) - (K.card : ℚ) * t ≤
          (h:ℚ)*((c:ℚ) - t) + ((b - t : ℕ) : ℚ) := by
        have hA : ((h*c+b : ℕ) : ℚ) = (h:ℚ)*c + b := by push_cast; ring
        have hprod : (h:ℚ)*t + t ≤ (K.card : ℚ) * t := by nlinarith
        nlinarith [hkeybt, hA, hprod, htq]
      linarith
  have hrel : ((h*t + min b t : ℕ) : ℚ) =
      ((h*c+b : ℕ) : ℚ) - ((h:ℚ)*((c:ℚ) - t) + ((b - t : ℕ) : ℚ)) := by
    by_cases hbt : t ≤ b
    · have hminb : min b t = t := Nat.min_eq_right hbt
      have hsub : ((b - t : ℕ) : ℚ) = (b:ℚ) - t := by
        rw [Nat.cast_sub hbt]
      rw [hminb, hsub]
      push_cast
      ring
    · have hbt' : b < t := lt_of_not_ge hbt
      have hminb : min b t = b := Nat.min_eq_left (le_of_lt hbt')
      have hsub0 : b - t = 0 := Nat.sub_eq_zero_of_le (le_of_lt hbt')
      rw [hminb, hsub0]
      push_cast
      ring
  have hgoal : ((h*t + min b t : ℕ) : ℚ) ≤ ∑ i, ((min (x i) t : ℕ) : ℚ) := by
    rw [hrel, hmin_sum]
    linarith [hle_target]
  have hR : ∑ i, ((min (x i) t : ℕ) : ℚ) = ((∑ i, min (x i) t : ℕ) : ℚ) := by
    push_cast; ring
  rw [hR] at hgoal
  exact_mod_cast hgoal


theorem Conjectures.Goldbach.Hpz72mPacking : (by
  classical
  exact
    ∀ (n c h b : ℕ) (x : Fin n → ℕ) (F : ℕ → ℚ),
      h < n → b < c → (∀ i, x i ≤ c) → (∑ i, x i) = h*c+b →
      (∀ i, i+1 < c → F (i+2) - F (i+1) ≤ F (i+1) - F i) →
      let B := (h:ℚ)*F c + F b + ((n-h-1:ℕ):ℚ)*F 0
      (B ≤ (∑ i, F (x i))) ∧
        ((∑ i, F (x i)) = B ↔ (∀ t : ℕ, 0 < t → t < c →
          F (t+1) - F t < F t - F (t-1) → (∑ i, min (x i) t) = h*t + min b t))) := by
  classical
  intro n c h b x F hhn hbc hx hsum hconc
  dsimp only
  let B : ℚ := (h:ℚ)*F c + F b + ((n-h-1:ℕ):ℚ)*F 0
  let D0 : ℚ := F 1 - F 0
  let A2 : ℕ → ℚ := fun t => F (t+1) - 2*F t + F (t-1)
  let T : Finset ℕ := Finset.Icc 1 (c-1)
  change B ≤ ∑ i, F (x i) ∧
    ((∑ i, F (x i)) = B ↔ ∀ t : ℕ, 0 < t → t < c →
      F (t+1) - F t < F t - F (t-1) → (∑ i, min (x i) t) = h*t + min b t)
  have hc1 : 1 ≤ c := by omega
  -- Taylor over T
  have hTaylorT : ∀ xi, xi ≤ c → F xi = F 0 + (xi:ℚ)*D0 +
      ∑ t ∈ T, (((xi:ℚ) - ((min xi t : ℕ):ℚ)) * A2 t) := by
    intro xi hxi
    dsimp only [D0, A2]
    rw [taylor_range F xi]
    congr 1
    -- convert range sum to sum over T
    let g : ℕ → ℚ := fun t => ((xi:ℚ) - ((min xi t : ℕ):ℚ)) * (F (t+1) - 2*F t + F (t-1))
    have hgIcc : ∀ t ∈ Finset.Icc 1 xi, min xi t = t := by
      intro t ht
      have htle : t ≤ xi := (Finset.mem_Icc.mp ht).2
      exact Nat.min_eq_right htle
    have h1 : ∑ t ∈ Finset.Icc 1 c, g t = ∑ t ∈ T, g t := by
      have hsplit : ∑ t ∈ Finset.Icc 1 c, g t =
          ∑ t ∈ Finset.Icc 1 (c-1), g t + g c := by
        have hsucc : c - 1 + 1 = c := by omega
        have h := Finset.sum_Icc_succ_top (a := 1) (b := c-1) (f := g) (by omega : 1 ≤ c - 1 + 1)
        rw [hsucc] at h
        exact h
      rw [hsplit]
      have hgc : g c = 0 := by
        dsimp only [g]
        have hminc : min xi c = xi := Nat.min_eq_left hxi
        rw [hminc]; ring
      rw [hgc, add_zero]
    have h2 : ∑ t ∈ Finset.Icc 1 c, g t = ∑ t ∈ Finset.Icc 1 xi, g t := by
      symm
      apply Finset.sum_subset (s₁ := Finset.Icc 1 xi) (s₂ := Finset.Icc 1 c)
      · intro t ht
        have h := Finset.mem_Icc.mp ht
        exact Finset.mem_Icc.mpr ⟨h.1, le_trans h.2 hxi⟩
      · intro t ht hnot
        have htle : t ≤ c := (Finset.mem_Icc.mp ht).2
        have hgt : xi < t := by
          by_contra hle
          apply hnot
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_of_not_gt hle⟩
        dsimp only [g]
        have hmin : min xi t = xi := Nat.min_eq_left (le_of_lt hgt)
        rw [hmin]; ring
    have h3 : ∑ t ∈ Finset.Icc 1 xi, g t =
        ∑ s ∈ Finset.range xi, ((xi:ℚ) - ((s+1:ℕ):ℚ)) * (F (s+2) - 2*F (s+1) + F s) := by
      have hIccIco : Finset.Icc 1 xi = Finset.Ico 1 (xi+1) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIccIco]
      have hico := Finset.sum_Ico_eq_sum_range (f := g) 1 (xi+1)
      rw [hico]
      have hsub : xi + 1 - 1 = xi := by omega
      rw [hsub]
      apply Finset.sum_congr rfl
      intro s hs
      dsimp only [g]
      have hmin : min xi (1+s) = 1+s := by
        have hs' : s < xi := Finset.mem_range.mp hs
        exact Nat.min_eq_right (by omega)
      rw [hmin]
      have hs1 : 1 + s - 1 = s := by omega
      have hs2 : 1 + s + 1 = s + 2 := by omega
      rw [hs2, hs1]
      push_cast
      ring
    calc ∑ s ∈ Finset.range xi, ((xi:ℚ) - ((s+1:ℕ):ℚ)) * (F (s+2) - 2*F (s+1) + F s)
        = ∑ t ∈ Finset.Icc 1 xi, g t := h3.symm
      _ = ∑ t ∈ Finset.Icc 1 c, g t := h2.symm
      _ = ∑ t ∈ T, g t := h1
  -- sum of Taylor over i
  have hSumTaylor : (∑ i, F (x i)) = (n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
      ∑ t ∈ T, (∑ i, ((x i : ℚ) - ((min (x i) t : ℕ):ℚ))) * A2 t := by
    have h1 : ∀ i, F (x i) = F 0 + (x i:ℚ)*D0 +
        ∑ t ∈ T, (((x i:ℚ) - ((min (x i) t : ℕ):ℚ)) * A2 t) := by
      intro i
      exact hTaylorT (x i) (hx i)
    calc ∑ i, F (x i) = ∑ i, (F 0 + (x i:ℚ)*D0 +
          ∑ t ∈ T, (((x i:ℚ) - ((min (x i) t : ℕ):ℚ)) * A2 t)) := by
          apply Finset.sum_congr rfl; intro i hi; exact h1 i
      _ = (n:ℚ)*F 0 + (∑ i, (x i:ℚ))*D0 +
          ∑ i, ∑ t ∈ T, (((x i:ℚ) - ((min (x i) t : ℕ):ℚ)) * A2 t) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul]
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
          rw [hcard]
      _ = (n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
          ∑ t ∈ T, (∑ i, ((x i : ℚ) - ((min (x i) t : ℕ):ℚ))) * A2 t := by
          have hxcast : (∑ i, (x i:ℚ)) = ((h*c+b : ℕ):ℚ) := by
            have := congrArg (fun y : ℕ => (y:ℚ)) hsum; simpa using this
          rw [hxcast]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.sum_mul]
  -- Taylor for B
  have hFc : F c = F 0 + (c:ℚ)*D0 + ∑ t ∈ T, ((c:ℚ) - (t:ℚ)) * A2 t := by
    have h := hTaylorT c le_rfl
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have htle : t ≤ c := by
      have := (Finset.mem_Icc.mp ht).2
      omega
    have hmin : min c t = t := Nat.min_eq_right htle
    rw [hmin]
  have hFb : F b = F 0 + (b:ℚ)*D0 + ∑ t ∈ T, ((b - t : ℕ):ℚ) * A2 t := by
    have h := hTaylorT b (le_of_lt hbc)
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hterm : ((b:ℚ) - ((min b t:ℕ):ℚ)) = ((b - t : ℕ):ℚ) := by
      by_cases hbt : t ≤ b
      · have hmin : min b t = t := Nat.min_eq_right hbt
        rw [hmin, Nat.cast_sub hbt]
      · have hbt' : b < t := lt_of_not_ge hbt
        have hmin : min b t = b := Nat.min_eq_left (le_of_lt hbt')
        have hsub : b - t = 0 := Nat.sub_eq_zero_of_le (le_of_lt hbt')
        rw [hmin, hsub]
        simp
    rw [hterm]
  have hBTaylor : B = (n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
      ∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ)) + ((b - t:ℕ):ℚ)) * A2 t := by
    have hF0coef : (h:ℚ)*F 0 + F 0 + ((n-h-1:ℕ):ℚ)*F 0 = (n:ℚ)*F 0 := by
      have hh : h + 1 + (n - h - 1) = n := by omega
      have hcast : (h:ℚ) + 1 + ((n-h-1:ℕ):ℚ) = (n:ℚ) := by
        have := congrArg (fun y : ℕ => (y:ℚ)) hh
        push_cast at this
        linarith
      rw [← hcast]
      ring
    have hD0coef : (h:ℚ)*((c:ℚ)*D0) + (b:ℚ)*D0 = ((h*c+b : ℕ):ℚ)*D0 := by
      have hc : ((h*c+b : ℕ):ℚ) = (h:ℚ)*c + b := by push_cast; ring
      rw [hc]
      ring
    have hscale : (h:ℚ) * (∑ t ∈ T, ((c:ℚ) - (t:ℚ)) * A2 t) =
        ∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ))) * A2 t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    have hsumcomb : (∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ))) * A2 t) +
        (∑ t ∈ T, ((b - t : ℕ):ℚ) * A2 t) =
        ∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ)) + ((b - t:ℕ):ℚ)) * A2 t := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    dsimp only [B]
    rw [hFc, hFb]
    calc (h:ℚ)*(F 0 + (c:ℚ)*D0 + ∑ t ∈ T, ((c:ℚ) - (t:ℚ)) * A2 t)
          + (F 0 + (b:ℚ)*D0 + ∑ t ∈ T, ((b - t : ℕ):ℚ) * A2 t)
          + ((n-h-1:ℕ):ℚ)*F 0
        = ((h:ℚ)*F 0 + F 0 + ((n-h-1:ℕ):ℚ)*F 0)
          + ((h:ℚ)*((c:ℚ)*D0) + (b:ℚ)*D0)
          + ((h:ℚ)*(∑ t ∈ T, ((c:ℚ) - (t:ℚ)) * A2 t)
              + ∑ t ∈ T, ((b - t : ℕ):ℚ) * A2 t) := by ring
      _ = (n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
          (∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ))) * A2 t +
            ∑ t ∈ T, ((b - t : ℕ):ℚ) * A2 t) := by
          rw [hF0coef, hD0coef, hscale]
      _ = (n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
          ∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ)) + ((b - t:ℕ):ℚ)) * A2 t := by
          rw [hsumcomb]
  -- difference
  have hdiff : (∑ i, F (x i)) - B =
      ∑ t ∈ T, A2 t * ((h:ℚ)*(t:ℚ) + ((min b t : ℕ):ℚ) - ∑ i, ((min (x i) t : ℕ):ℚ)) := by
    have hxcast : (∑ i, ((x i:ℚ))) = ((h*c+b : ℕ):ℚ) := by
      have := congrArg (fun y : ℕ => (y:ℚ)) hsum; simpa using this
    rw [hSumTaylor, hBTaylor]
    rw [show ((n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
          ∑ t ∈ T, (∑ i, ((x i : ℚ) - ((min (x i) t : ℕ):ℚ))) * A2 t)
        - ((n:ℚ)*F 0 + ((h*c+b : ℕ):ℚ)*D0 +
          ∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ)) + ((b - t:ℕ):ℚ)) * A2 t)
        = (∑ t ∈ T, (∑ i, ((x i : ℚ) - ((min (x i) t : ℕ):ℚ))) * A2 t)
          - (∑ t ∈ T, ((h:ℚ)*((c:ℚ) - (t:ℚ)) + ((b - t:ℕ):ℚ)) * A2 t) from by ring]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hsumSt : (∑ i, ((x i : ℚ) - ((min (x i) t : ℕ):ℚ))) =
        ((h*c+b : ℕ):ℚ) - ∑ i, ((min (x i) t : ℕ):ℚ) := by
      rw [Finset.sum_sub_distrib, hxcast]
    have hrel_t : (h:ℚ)*((c:ℚ) - (t:ℚ)) + ((b - t : ℕ):ℚ)
        = ((h*c+b : ℕ):ℚ) - ((h:ℚ)*(t:ℚ) + ((min b t : ℕ):ℚ)) := by
      by_cases hbt : t ≤ b
      · have hminb : min b t = t := Nat.min_eq_right hbt
        have hsub : ((b - t : ℕ):ℚ) = (b:ℚ) - t := by rw [Nat.cast_sub hbt]
        rw [hminb, hsub]
        push_cast
        ring
      · have hbt' : b < t := lt_of_not_ge hbt
        have hminb : min b t = b := Nat.min_eq_left (le_of_lt hbt')
        have hsub0 : b - t = 0 := Nat.sub_eq_zero_of_le (le_of_lt hbt')
        rw [hminb, hsub0]
        push_cast
        ring
    rw [hsumSt, hrel_t]
    ring
  have hA2_nonpos : ∀ t ∈ T, A2 t ≤ 0 := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    have ht1 : 1 ≤ t := hmem.1
    have htc : t < c := by have := hmem.2; omega
    have hconc' := hconc (t-1) (by omega)
    have e1 : t - 1 + 1 = t := by omega
    have e2 : t - 1 + 2 = t + 1 := by omega
    rw [e1, e2] at hconc'
    dsimp only [A2]
    linarith
  have hBracket_nonpos : ∀ t ∈ T,
      (h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) - ∑ i, ((min (x i) t:ℕ):ℚ) ≤ 0 := by
    intro t ht
    have hmem := Finset.mem_Icc.mp ht
    have htpos : 0 < t := by omega
    have htc : t < c := by have := hmem.2; omega
    have hmin := min_sum_lower n c h b t x hx hsum htpos htc
    have hcast : ((h*t + min b t : ℕ):ℚ) ≤ ∑ i, ((min (x i) t:ℕ):ℚ) := by
      have h1 : ((h*t + min b t : ℕ):ℚ) ≤ (((∑ i, min (x i) t):ℕ):ℚ) := by
        exact_mod_cast hmin
      have hR : (((∑ i, min (x i) t):ℕ):ℚ) = ∑ i, ((min (x i) t:ℕ):ℚ) := by
        push_cast; ring
      rwa [hR] at h1
    have h2 : ((h*t + min b t : ℕ):ℚ) = (h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) := by
      push_cast; ring
    linarith
  have hterm_nonneg : ∀ t ∈ T,
      0 ≤ A2 t * ((h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) - ∑ i, ((min (x i) t:ℕ):ℚ)) := by
    intro t ht
    have h1 := hA2_nonpos t ht
    have h2 := hBracket_nonpos t ht
    have h3 := mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)
    nlinarith
  have hdiff_nonneg : 0 ≤ (∑ i, F (x i)) - B := by
    rw [hdiff]
    exact Finset.sum_nonneg hterm_nonneg
  constructor
  · linarith
  · have heq0 : (∑ i, F (x i)) - B = 0 ↔
        ∀ t ∈ T, A2 t * ((h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) - ∑ i, ((min (x i) t:ℕ):ℚ)) = 0 := by
      rw [hdiff]
      exact Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg
    have hiff1 : ((∑ i, F (x i)) = B) ↔ ((∑ i, F (x i)) - B = 0) := sub_eq_zero.symm
    rw [hiff1, heq0]
    constructor
    · intro H t htp htc hstrict
      have htT : t ∈ T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hterm := H t htT
      have hA2neg : A2 t < 0 := by dsimp only [A2]; linarith
      have hbr0 : (h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) - ∑ i, ((min (x i) t:ℕ):ℚ) = 0 := by
        rcases mul_eq_zero.mp hterm with h | h
        · linarith
        · exact h
      have hcast : ((h*t + min b t : ℕ):ℚ) = ∑ i, ((min (x i) t:ℕ):ℚ) := by
        have h2 : ((h*t + min b t : ℕ):ℚ) = (h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) := by
          push_cast; ring
        linarith
      have hR : ∑ i, ((min (x i) t:ℕ):ℚ) = ((∑ i, min (x i) t : ℕ):ℚ) := by
        push_cast; ring
      rw [hR] at hcast
      exact_mod_cast hcast.symm
    · intro H t htT
      have htp : 0 < t := by have := (Finset.mem_Icc.mp htT).1; omega
      have htc : t < c := by have := (Finset.mem_Icc.mp htT).2; omega
      have hA2 := hA2_nonpos t htT
      rcases lt_or_eq_of_le hA2 with hneg | hzero
      · have hcast_eq : ∑ i, min (x i) t = h*t + min b t :=
          H t htp htc (by linarith [hneg])
        have hbr0 : (h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) - ∑ i, ((min (x i) t:ℕ):ℚ) = 0 := by
          have h1 : ((h*t + min b t : ℕ):ℚ) = ∑ i, ((min (x i) t:ℕ):ℚ) := by
            have hcast := congrArg (fun y : ℕ => (y:ℚ)) hcast_eq
            have hR : ∑ i, ((min (x i) t:ℕ):ℚ) = ((∑ i, min (x i) t : ℕ):ℚ) := by
              push_cast; ring
            rw [hR]
            exact hcast.symm
          have h2 : ((h*t + min b t : ℕ):ℚ) = (h:ℚ)*(t:ℚ) + ((min b t:ℕ):ℚ) := by
            push_cast; ring
          linarith
        rw [hbr0, mul_zero]
      · rw [hzero, zero_mul]
