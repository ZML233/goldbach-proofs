import Mathlib

private lemma charge_sum_endpoints (B : Finset ℕ) {a b : ℕ} (hab : a ≠ b) (c : ℕ) :
    (∑ p ∈ B, if a = p ∨ b = p then c else 0) =
      (if a ∈ B then c else 0) + (if b ∈ B then c else 0) := by
  have hsum : (∑ p ∈ B, if a = p ∨ b = p then c else 0) =
      ∑ p ∈ B.filter (fun p => a = p ∨ b = p), c := by
    rw [Finset.sum_filter]
  rw [hsum]
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · have hf : B.filter (fun p => a = p ∨ b = p) = {a, b} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp [ha, hb]
      · intro hp
        rcases hp with rfl | rfl
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr rfl⟩
    rw [hf]
    simp [ha, hb, hab]
    omega
  · have hf : B.filter (fun p => a = p ∨ b = p) = {a} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpB, rfl | hbp⟩
        · rfl
        · exact False.elim (hb (hbp ▸ hpB))
      · intro hp
        rw [hp]
        exact ⟨ha, Or.inl rfl⟩
    rw [hf]
    simp [ha, hb]
  · have hf : B.filter (fun p => a = p ∨ b = p) = {b} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpB, hap | rfl⟩
        · exact False.elim (ha (hap ▸ hpB))
        · rfl
      · intro hp
        rw [hp]
        exact ⟨hb, Or.inr rfl⟩
    rw [hf]
    simp [ha, hb]
  · have hf : B.filter (fun p => a = p ∨ b = p) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hcond
      rcases hcond with hpa | hpb
      · exact ha (hpa ▸ hp)
      · exact hb (hpb ▸ hp)
    rw [hf]
    simp [ha, hb]

theorem Conjectures.Goldbach.Hpz67vCharge : (by
  classical
  exact
    ∀ (P B : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ) (C : ℕ → ℕ) (T : ℕ),
      B ⊆ P → (∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 < e.2) →
      (∑ p ∈ B, C p) ≤ T →
      let L := fun p : ℕ => ∑ e ∈ E.filter (fun e => e.1 = p ∨ e.2 = p), w e
      let U := fun b : ℕ => b*T + ∑ p ∈ P, (L p - b*C p)
      (∀ b : ℕ, (∑ e ∈ E.filter (fun e => e.1 ∈ B ∨ e.2 ∈ B), w e) +
        (∑ e ∈ E.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B), w e) ≤ U b) ∧
        ∃ b : ℕ, (b = 0 ∨ ∃ p ∈ P, 0 < C p ∧ (b = L p / C p ∨ b = L p / C p + 1)) ∧
          ∀ j : ℕ, U b ≤ U j) := by
  classical
  intro P B E w C T hBP hE hBT
  dsimp only
  let L : ℕ → ℕ := fun p => ∑ e ∈ E.filter (fun e => e.1 = p ∨ e.2 = p), w e
  let U : ℕ → ℕ := fun b => b * T + ∑ p ∈ P, (L p - b * C p)
  change (∀ b : ℕ, (∑ e ∈ E.filter (fun e => e.1 ∈ B ∨ e.2 ∈ B), w e) +
      (∑ e ∈ E.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B), w e) ≤ U b) ∧
    ∃ b : ℕ, (b = 0 ∨ ∃ p ∈ P, 0 < C p ∧ (b = L p / C p ∨ b = L p / C p + 1)) ∧
      ∀ j : ℕ, U b ≤ U j
  have hBL : (∑ p ∈ B, L p) =
      (∑ e ∈ E.filter (fun e => e.1 ∈ B ∨ e.2 ∈ B), w e) +
        (∑ e ∈ E.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B), w e) := by
    have hL : ∀ p, L p = ∑ e ∈ E, if e.1 = p ∨ e.2 = p then w e else 0 := by
      intro p
      dsimp [L]
      rw [Finset.sum_filter]
    have hswap : (∑ p ∈ B, L p) =
        ∑ e ∈ E, ((if e.1 ∈ B then w e else 0) + (if e.2 ∈ B then w e else 0)) := by
      simp_rw [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro e he
      have hne : e.1 ≠ e.2 := by
        have hlt := (hE e he).2.2
        omega
      exact charge_sum_endpoints B hne (w e)
    have hsplitE :
        (∑ e ∈ E, ((if e.1 ∈ B then w e else 0) + (if e.2 ∈ B then w e else 0))) =
          (∑ e ∈ E.filter (fun e => e.1 ∈ B ∨ e.2 ∈ B), w e) +
            (∑ e ∈ E.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B), w e) := by
      have hpoint : ∀ e ∈ E,
          ((if e.1 ∈ B then w e else 0) + (if e.2 ∈ B then w e else 0)) =
            (if e.1 ∈ B ∨ e.2 ∈ B then w e else 0) +
              (if e.1 ∈ B ∧ e.2 ∈ B then w e else 0) := by
        intro e _
        by_cases h1 : e.1 ∈ B <;> by_cases h2 : e.2 ∈ B <;> simp [h1, h2]
      calc
        (∑ e ∈ E, ((if e.1 ∈ B then w e else 0) + (if e.2 ∈ B then w e else 0))) =
            ∑ e ∈ E, ((if e.1 ∈ B ∨ e.2 ∈ B then w e else 0) +
              (if e.1 ∈ B ∧ e.2 ∈ B then w e else 0)) := Finset.sum_congr rfl hpoint
        _ = (∑ e ∈ E, if e.1 ∈ B ∨ e.2 ∈ B then w e else 0) +
              (∑ e ∈ E, if e.1 ∈ B ∧ e.2 ∈ B then w e else 0) :=
          Finset.sum_add_distrib
        _ = (∑ e ∈ E.filter (fun e => e.1 ∈ B ∨ e.2 ∈ B), w e) +
              (∑ e ∈ E.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B), w e) := by
          simp_rw [← Finset.sum_filter]
    exact hswap.trans hsplitE
  have hfirst : ∀ b : ℕ, (∑ e ∈ E.filter (fun e => e.1 ∈ B ∨ e.2 ∈ B), w e) +
      (∑ e ∈ E.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B), w e) ≤ U b := by
    intro b
    rw [← hBL]
    let rem : ℕ → ℕ := fun p => L p - b * C p
    have hB_le : (∑ p ∈ B, L p) ≤ b * (∑ p ∈ B, C p) + ∑ p ∈ B, rem p := by
      calc
        (∑ p ∈ B, L p) ≤ ∑ p ∈ B, (b * C p + rem p) := by
          refine Finset.sum_le_sum ?_
          intro p _
          dsimp [rem]
          omega
        _ = b * (∑ p ∈ B, C p) + ∑ p ∈ B, rem p := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hT : b * (∑ p ∈ B, C p) ≤ b * T := Nat.mul_le_mul_left b hBT
    have hrem : ∑ p ∈ B, rem p ≤ ∑ p ∈ P, rem p := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hBP (fun p _ _ => Nat.zero_le (rem p))
    exact le_trans hB_le (le_trans (add_le_add hT hrem) (le_of_eq (by rfl)))
  constructor
  · exact hfirst
  · let s : ℕ → ℕ → ℕ := fun b p => min (C p) (L p - b * C p)
    let S : ℕ → ℕ := fun b => ∑ p ∈ P, s b p
    have hS_step : ∀ b, S (b + 1) ≤ S b := by
      intro b
      dsimp [S]
      refine Finset.sum_le_sum ?_
      intro p _
      dsimp [s]
      have hsub : L p - (b + 1) * C p ≤ L p - b * C p := by
        have hmul : b * C p ≤ (b + 1) * C p := Nat.mul_le_mul_right (C p) (Nat.le_succ b)
        omega
      exact min_le_min le_rfl hsub
    have hSanti : Antitone S := antitone_nat_of_succ_le hS_step
    have hpoint_rec : ∀ b p,
        (L p - (b + 1) * C p) + min (C p) (L p - b * C p) = L p - b * C p := by
      intro b p
      have hmul : (b + 1) * C p = b * C p + C p := by ring
      rw [hmul, ← Nat.sub_sub]
      rcases le_total (L p - b * C p) (C p) with hle | hle
      · rw [min_eq_right hle, Nat.sub_eq_zero_of_le hle, zero_add]
      · rw [min_eq_left hle, Nat.sub_add_cancel hle]
    have hUrec : ∀ b, U (b + 1) + S b = U b + T := by
      intro b
      dsimp [U, S, s]
      rw [add_assoc, ← Finset.sum_add_distrib]
      simp_rw [hpoint_rec b]
      ring
    have hex : ∃ b, S b ≤ T := by
      let B0 := (∑ p ∈ P, L p) + 1
      refine ⟨B0, ?_⟩
      have hzero : ∀ p ∈ P, s B0 p = 0 := by
        intro p hp
        have hLle : L p ≤ ∑ q ∈ P, L q := by
          have hsub : ({p} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr hp
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => L q) hsub
            (fun q _ _ => Nat.zero_le (L q))
          simpa using this
        dsimp [s]
        by_cases hCp : C p = 0
        · simp [hCp]
        · have hCp_pos : 0 < C p := Nat.pos_of_ne_zero hCp
          have hle1 : B0 ≤ B0 * C p := by
            calc
              B0 = B0 * 1 := by rw [Nat.mul_one]
              _ ≤ B0 * C p := Nat.mul_le_mul_left B0 hCp_pos
          have hzero_sub : L p - B0 * C p = 0 := by omega
          simp [hzero_sub]
      have hSzero : S B0 = 0 := by
        dsimp [S]
        exact Finset.sum_eq_zero hzero
      rw [hSzero]
      exact Nat.zero_le T
    let b0 := Nat.find hex
    have hS0 : S b0 ≤ T := Nat.find_spec hex
    have hdec : ∀ k < b0, U (k + 1) < U k := by
      intro k hk
      have hnot : ¬ S k ≤ T := Nat.find_min hex hk
      have hrec := hUrec k
      omega
    have hinc : ∀ k, b0 ≤ k → U k ≤ U (k + 1) := by
      intro k hk
      have hSk : S k ≤ S b0 := hSanti hk
      have hrec := hUrec k
      omega
    have hleft : ∀ j ≤ b0, U b0 ≤ U j := by
      intro j hj
      have hiter : ∀ d, j + d ≤ b0 → U (j + d) ≤ U j := by
        intro d
        induction d with
        | zero =>
            intro _
            simp
        | succ d ih =>
            intro hle
            have hdb : j + d < b0 := by omega
            have hstep := le_of_lt (hdec (j + d) hdb)
            have hprev := ih (by omega)
            have hidx : j + (d + 1) = (j + d) + 1 := by omega
            rw [hidx]
            exact le_trans hstep hprev
      have hsum : j + (b0 - j) = b0 := by omega
      have hj' := hiter (b0 - j) (by omega)
      rwa [hsum] at hj'
    have hright : ∀ j, b0 ≤ j → U b0 ≤ U j := by
      intro j hj
      have hiter : ∀ d, U b0 ≤ U (b0 + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
            have hstep := hinc (b0 + d) (by omega)
            have hidx : b0 + (d + 1) = (b0 + d) + 1 := by omega
            rw [hidx]
            exact le_trans ih hstep
      have hsum : b0 + (j - b0) = j := by omega
      have hj' := hiter (j - b0)
      rwa [hsum] at hj'
    have hmin : ∀ j : ℕ, U b0 ≤ U j := by
      intro j
      rcases le_total j b0 with hjb | hbj
      · exact hleft j hjb
      · exact hright j hbj
    refine ⟨b0, ?_, hmin⟩
    by_cases hz : b0 = 0
    · exact Or.inl hz
    · right
      have hbpos : 0 < b0 := Nat.pos_of_ne_zero hz
      have hprev_not : ¬ S (b0 - 1) ≤ T := Nat.find_min hex (by omega)
      have hSlt : S b0 < S (b0 - 1) := by omega
      have hexp : ∃ p ∈ P, s b0 p < s (b0 - 1) p := by
        by_contra h
        push_neg at h
        have hle : S (b0 - 1) ≤ S b0 := by
          dsimp [S]
          exact Finset.sum_le_sum h
        omega
      obtain ⟨p, hpP, hplt⟩ := hexp
      have hCp_pos : 0 < C p := by
        by_contra hle0
        have hCp0 : C p = 0 := by omega
        dsimp [s] at hplt
        simp [hCp0] at hplt
      have hprev_pos : 0 < s (b0 - 1) p := by omega
      have hprev_second_pos : 0 < L p - (b0 - 1) * C p :=
        lt_of_lt_of_le hprev_pos (min_le_right _ _)
      have hL_gt : (b0 - 1) * C p < L p := by omega
      have hltC : s b0 p < C p := lt_of_lt_of_le hplt (min_le_left _ _)
      have hL_lt_sub : L p - b0 * C p < C p := by
        by_contra hle
        push_neg at hle
        have hmin : min (C p) (L p - b0 * C p) = C p := min_eq_left hle
        dsimp [s] at hltC
        rw [hmin] at hltC
        omega
      have hL_lt : L p < (b0 + 1) * C p := by
        have hmul : (b0 + 1) * C p = b0 * C p + C p := by ring
        rw [hmul]
        omega
      have hq_low : b0 - 1 ≤ L p / C p :=
        (Nat.le_div_iff_mul_le hCp_pos).mpr (le_of_lt hL_gt)
      have hq_lt : L p / C p < b0 + 1 :=
        (Nat.div_lt_iff_lt_mul hCp_pos).mpr hL_lt
      have hq_high : L p / C p ≤ b0 := by omega
      have hcand : b0 = L p / C p ∨ b0 = L p / C p + 1 := by omega
      exact ⟨p, hpP, hCp_pos, hcand⟩