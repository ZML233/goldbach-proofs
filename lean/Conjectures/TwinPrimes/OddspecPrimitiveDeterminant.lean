import Mathlib

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddspecPrimitiveDeterminant : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      ∀ (c H m l : Polynomial F), c.Monic →
        (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV _ x * mkV _ y - H ∧ IsCoprime (mkV _ y) c
          then resChar c (m * mkV _ x + l * mkV _ y) else 0) = Kl c (H*m) l) := by
  classical
  intro F _ _ ψ _ _ _q mkV _mkM resChar modInv Kl c H m l hc
  dsimp only [Kl]
  by_cases hd0 : c.natDegree = 0
  · have hc1 : c = 1 := eq_one_of_monic_natDegree_zero hc hd0
    have hs : ∀ A : Polynomial F, resChar c A = ψ 0 := by
      intro A
      dsimp only [resChar]
      rw [hc1, modByMonic_one, coeff_zero]
    have hmk0 : ∀ x : Fin c.natDegree → F, mkV c.natDegree x = 0 := by
      intro x
      dsimp only [mkV]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hd0))
    have hsub : Subsingleton (Fin c.natDegree → F) := by
      refine ⟨fun x y => funext fun i => ?_⟩
      exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hd0))
    have hcop0 : ∀ x : Fin c.natDegree → F, IsCoprime (mkV c.natDegree x) c := by
      intro x
      rw [hmk0 x, hc1]
      exact isCoprime_one_right
    have hdvd0 : ∀ x y : Fin c.natDegree → F, c ∣ mkV c.natDegree x * mkV c.natDegree y - H := by
      intro x y
      rw [hmk0 x, hmk0 y]
      simpa only [hc1] using one_dvd _
    simp_rw [hs, hcop0, hdvd0, and_self, ite_true, Finset.filter_true]
    have : Unique (Fin c.natDegree → F) := ⟨⟨0⟩, fun x => hsub.elim x 0⟩
    simp
  · have hdpos : 0 < c.natDegree := Nat.pos_of_ne_zero hd0
    have hc_ne1 : c ≠ 1 := fun h => hd0 (by rw [h, natDegree_one])
    let d := c.natDegree
    let read : Polynomial F → (Fin d → F) := fun P i => P.coeff i
    have hcoeff_mkV : ∀ (x : Fin d → F) (j : ℕ),
        (mkV d x).coeff j = if h : j < d then x ⟨j, h⟩ else 0 := by
      intro x j
      dsimp only [mkV]
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hi
          have hij : j ≠ (i : ℕ) := fun heq => hi (Fin.ext heq.symm)
          simp [hij]
        · intro hi
          exact False.elim (hi (mem_univ _))
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hij : j ≠ (i : ℕ) := fun heq => hj (heq ▸ i.isLt)
        simp [hij]
    have hmkV_read : ∀ P : Polynomial F, P.natDegree < d → mkV d (read P) = P := by
      intro P hP
      ext j
      rw [hcoeff_mkV]
      split_ifs with hj
      · rfl
      · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hP (Nat.le_of_not_lt hj))).symm
    have hread_mkV : ∀ x : Fin d → F, read (mkV d x) = x := by
      intro x
      ext i
      dsimp only [read]
      rw [hcoeff_mkV]
      simp [i.isLt]
    have hdeg_lt : ∀ x : Fin d → F, (mkV d x).degree < c.degree := by
      intro x
      rw [degree_eq_natDegree hc.ne_zero]
      refine (degree_lt_iff_coeff_zero _ d).mpr fun j hj => ?_
      rw [hcoeff_mkV]
      simp [hj]
    have hmod_mkV : ∀ x : Fin d → F, mkV d x %ₘ c = mkV d x := by
      intro x
      exact (modByMonic_eq_self_iff hc).mpr (hdeg_lt x)
    have hdeg_mod_lt : ∀ A : Polynomial F, (A %ₘ c).degree < c.degree := by
      intro A
      have hnd := natDegree_modByMonic_lt A hc hc_ne1
      rw [← hmkV_read (A %ₘ c) hnd]
      exact hdeg_lt _
    have hdvd_mod : ∀ A : Polynomial F, c ∣ A - A %ₘ c := by
      intro A
      refine ⟨A /ₘ c, ?_⟩
      have hA := modByMonic_add_div A c
      linear_combination -hA
    have hdvd_iff_mod : ∀ A B : Polynomial F, c ∣ A - B ↔ A %ₘ c = B %ₘ c := by
      intro A B
      constructor
      · intro h
        have hsub : c ∣ A %ₘ c - B %ₘ c := by
          have := dvd_sub (dvd_sub h (hdvd_mod A)) (dvd_neg.mpr (hdvd_mod B))
          convert this using 1
          ring
        have hdeg : (A %ₘ c - B %ₘ c).degree < c.degree :=
          (degree_sub_le _ _).trans_lt (max_lt (hdeg_mod_lt A) (hdeg_mod_lt B))
        exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hsub hdeg)
      · intro h
        refine ⟨A /ₘ c - B /ₘ c, ?_⟩
        have hA := modByMonic_add_div A c
        have hB := modByMonic_add_div B c
        linear_combination -hA + hB + h
    have hres_of_dvd : ∀ A B : Polynomial F, c ∣ A - B → resChar c A = resChar c B := by
      intro A B h
      simp only [resChar, (hdvd_iff_mod A B).mp h]
    have hcop_of_dvd : ∀ A B : Polynomial F, c ∣ A - B → (IsCoprime A c ↔ IsCoprime B c) := by
      intro A B h
      rcases h with ⟨k, hk⟩
      constructor
      · rintro ⟨u, v, huv⟩
        refine ⟨u, v + u * k, ?_⟩
        linear_combination huv - u * hk
      · rintro ⟨u, v, huv⟩
        refine ⟨u, v - u * k, ?_⟩
        linear_combination huv + u * hk
    have hmodInv_spec : ∀ {A : Polynomial F}, IsCoprime A c →
        c ∣ modInv A c * A - 1 ∧ IsCoprime (modInv A c) c := by
      intro A hA
      have hspec : ∃ b, modInv A c * A + b * c = 1 := by
        simpa [modInv, hA] using hA.choose_spec
      rcases hspec with ⟨b, hb⟩
      refine ⟨⟨-b, ?_⟩, ⟨A, b, ?_⟩⟩
      · linear_combination hb
      · linear_combination hb
    have hinner : ∀ y : Fin d → F,
        (∑ x : Fin d → F,
          if c ∣ mkV d x * mkV d y - H ∧ IsCoprime (mkV d y) c
          then resChar c (m * mkV d x + l * mkV d y) else 0) =
        if IsCoprime (mkV d y) c then
          resChar c ((H * m) * modInv (mkV d y) c + l * mkV d y)
        else 0 := by
      intro y
      by_cases hy : IsCoprime (mkV d y) c
      · obtain ⟨hinv_dvd, _⟩ := hmodInv_spec hy
        let x₀ : Fin d → F := read ((H * modInv (mkV d y) c) %ₘ c)
        have hx₀_mod : mkV d x₀ = (H * modInv (mkV d y) c) %ₘ c :=
          hmkV_read _ (natDegree_modByMonic_lt _ hc hc_ne1)
        have hx₀_dvd : c ∣ mkV d x₀ - H * modInv (mkV d y) c := by
          rw [hx₀_mod]
          exact dvd_neg.mp (by simpa [neg_sub] using hdvd_mod (H * modInv (mkV d y) c))
        have heq_iff : ∀ x : Fin d → F, c ∣ mkV d x * mkV d y - H ↔ x = x₀ := by
          intro x
          constructor
          · intro h
            have h1 : c ∣ (mkV d x * mkV d y - H) * modInv (mkV d y) c -
                mkV d x * (modInv (mkV d y) c * mkV d y - 1) :=
              dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hinv_dvd _)
            have h2 : c ∣ mkV d x - H * modInv (mkV d y) c := by
              convert h1 using 1
              ring
            have h3 : mkV d x = mkV d x₀ := by
              rw [← hmod_mkV x, ← hmod_mkV x₀]
              exact (hdvd_iff_mod _ _).mp (by
                have hh := dvd_sub h2 hx₀_dvd
                convert hh using 1
                ring)
            have h4 := congrArg read h3
            simpa only [hread_mkV] using h4
          · rintro rfl
            have h1 : c ∣ (mkV d x₀ - H * modInv (mkV d y) c) * mkV d y +
                H * (modInv (mkV d y) c * mkV d y - 1) :=
              dvd_add (dvd_mul_of_dvd_left hx₀_dvd _) (dvd_mul_of_dvd_right hinv_dvd _)
            convert h1 using 1
            ring
        have hsum : (∑ x : Fin d → F,
            if c ∣ mkV d x * mkV d y - H ∧ IsCoprime (mkV d y) c
            then resChar c (m * mkV d x + l * mkV d y) else 0) =
            resChar c (m * mkV d x₀ + l * mkV d y) := by
          rw [Finset.sum_eq_single x₀]
          · simp [hy, (heq_iff x₀).mpr rfl]
          · intro x _ hx
            have hn : ¬ (c ∣ mkV d x * mkV d y - H ∧ IsCoprime (mkV d y) c) :=
              fun h => hx ((heq_iff x).mp h.1)
            simp [hn]
          · intro hi
            exact False.elim (hi (mem_univ x₀))
        rw [hsum]
        have hrhs : (if IsCoprime (mkV d y) c then
            resChar c ((H * m) * modInv (mkV d y) c + l * mkV d y) else 0) =
            resChar c ((H * m) * modInv (mkV d y) c + l * mkV d y) := by
          simp [hy]
        rw [hrhs]
        refine hres_of_dvd _ _ ?_
        have hmul : c ∣ m * (mkV d x₀ - H * modInv (mkV d y) c) :=
          dvd_mul_of_dvd_right hx₀_dvd m
        convert hmul using 1
        ring
      · simp [hy]
    have hswap : (∑ x : Fin d → F, ∑ y : Fin d → F,
          if c ∣ mkV d x * mkV d y - H ∧ IsCoprime (mkV d y) c
          then resChar c (m * mkV d x + l * mkV d y) else 0) =
        ∑ y ∈ (Finset.univ : Finset (Fin d → F)).filter (fun y => IsCoprime (mkV d y) c),
          resChar c ((H * m) * modInv (mkV d y) c + l * mkV d y) := by
      rw [Finset.sum_comm]
      simp_rw [hinner]
      rw [← Finset.sum_filter]
    rw [hswap]
    let φ : (Fin d → F) → (Fin d → F) := fun y => read ((modInv (mkV d y) c) %ₘ c)
    have hφ_mkV : ∀ y : Fin d → F, mkV d (φ y) = (modInv (mkV d y) c) %ₘ c :=
      fun y => hmkV_read _ (natDegree_modByMonic_lt _ hc hc_ne1)
    have hφ_dvd : ∀ y : Fin d → F, c ∣ mkV d (φ y) - modInv (mkV d y) c := by
      intro y
      rw [hφ_mkV]
      exact dvd_neg.mp (by simpa [neg_sub] using hdvd_mod (modInv (mkV d y) c))
    have hφ_inv : ∀ y : Fin d → F, IsCoprime (mkV d y) c →
        IsCoprime (mkV d (φ y)) c ∧ c ∣ modInv (mkV d (φ y)) c - mkV d y ∧ φ (φ y) = y := by
      intro y hy
      obtain ⟨hinv_y, hcop_inv_y⟩ := hmodInv_spec hy
      have hcop_u : IsCoprime (mkV d (φ y)) c :=
        (hcop_of_dvd _ _ (hφ_dvd y)).mpr hcop_inv_y
      obtain ⟨hinv_u, _⟩ := hmodInv_spec hcop_u
      have h1 : c ∣ modInv (mkV d (φ y)) c * mkV d (φ y) - 1 -
          modInv (mkV d (φ y)) c * (mkV d (φ y) - modInv (mkV d y) c) :=
        dvd_sub hinv_u (dvd_mul_of_dvd_right (hφ_dvd y) _)
      have h2 : c ∣ modInv (mkV d (φ y)) c * modInv (mkV d y) c - 1 := by
        convert h1 using 1
        ring
      have h3 : c ∣ (modInv (mkV d (φ y)) c * modInv (mkV d y) c - 1) * mkV d y -
          modInv (mkV d (φ y)) c * (modInv (mkV d y) c * mkV d y - 1) :=
        dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right hinv_y _)
      have h4 : c ∣ modInv (mkV d (φ y)) c - mkV d y := by
        convert h3 using 1
        ring
      have h5 : c ∣ mkV d (φ (φ y)) - mkV d y := by
        have := dvd_add (hφ_dvd (φ y)) h4
        convert this using 1
        ring
      have h6 : mkV d (φ (φ y)) = mkV d y := by
        rw [← hmod_mkV (φ (φ y)), ← hmod_mkV y]
        exact (hdvd_iff_mod _ _).mp h5
      refine ⟨hcop_u, h4, ?_⟩
      have h7 := congrArg read h6
      simpa only [hread_mkV] using h7
    refine Finset.sum_bij (fun y _ => φ y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hφ_inv y hy).1
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      have h1 := (hφ_inv y₁ hy₁).2.2
      have h2 := (hφ_inv y₂ hy₂).2.2
      rw [← h1, ← h2, heq]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨φ u, ?_, (hφ_inv u hu).2.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hφ_inv u hu).1
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine hres_of_dvd _ _ ?_
      have h_u : c ∣ mkV d (φ y) - modInv (mkV d y) c := hφ_dvd y
      have h_v : c ∣ modInv (mkV d (φ y)) c - mkV d y := (hφ_inv y hy).2.1
      have hcomb : c ∣ (H * m) * (modInv (mkV d y) c - mkV d (φ y)) +
          l * (mkV d y - modInv (mkV d (φ y)) c) :=
        dvd_add (dvd_mul_of_dvd_right (by convert dvd_neg.mpr h_u using 1; ring) _)
          (dvd_mul_of_dvd_right (by convert dvd_neg.mpr h_v using 1; ring) _)
      convert hcomb using 1
      ring
