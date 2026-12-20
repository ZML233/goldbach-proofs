import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz72sFloor : (by
  classical
  exact
    ∀ (U B : Finset ℕ) (t : ℤ), B ⊆ U → B.Nonempty → (U \ B).Nonempty →
      let C := fun (k : ℤ) (s : ℤ) => (s^2 + s % k*(k-s % k))/k
      let H := C B.card t + C (U \ B).card (-t)
      let ok := fun y : ℕ → ℤ => (∑ i ∈ U, y i) = 0 ∧ (∑ i ∈ B, y i) = t
      let flat := fun (y : ℕ → ℤ) (V : Finset ℕ) => ∀ i ∈ V, ∀ j ∈ V, |y i-y j| ≤ 1
      (∃ y, ok y ∧ (∑ i ∈ U, (y i)^2) = H) ∧
        ∀ y, ok y → H ≤ (∑ i ∈ U, (y i)^2) ∧
          ((∑ i ∈ U, (y i)^2) = H ↔ flat y B ∧ flat y (U \ B))) := by
  classical
  intro U B t hBU hBne hCne
  let C : ℤ → ℤ → ℤ := fun k s => (s^2 + s % k * (k - s % k))/k
  let H : ℤ := C (B.card : ℤ) t + C (((U \ B).card : ℕ) : ℤ) (-t)
  let ok : (ℕ → ℤ) → Prop := fun y => (∑ i ∈ U, y i) = 0 ∧ (∑ i ∈ B, y i) = t
  let flat : (ℕ → ℤ) → Finset ℕ → Prop := fun y V => ∀ i ∈ V, ∀ j ∈ V, |y i - y j| ≤ 1
  change (∃ y, ok y ∧ (∑ i ∈ U, (y i)^2) = H) ∧
    ∀ y, ok y → H ≤ (∑ i ∈ U, (y i)^2) ∧
      ((∑ i ∈ U, (y i)^2) = H ↔ flat y B ∧ flat y (U \ B))
  have hC_formula : ∀ (k s : ℤ), 0 < k →
      C k s = k * (s / k)^2 + 2 * (s / k) * (s % k) + (s % k) := by
    intro k s hk
    dsimp only [C]
    let q : ℤ := s / k
    let r : ℤ := s % k
    have hs : s = k * q + r := by
      simpa only [q, r] using (Int.mul_ediv_add_emod s k).symm
    have hnum : s^2 + s % k * (k - s % k) = (k * q^2 + 2*q*r + r) * k := by
      rw [show s % k = r from rfl]
      rw [hs]
      dsimp only [q, r]
      ring
    rw [hnum]
    exact Int.ediv_eq_of_eq_mul_left (ne_of_gt hk) rfl
  have hd_nonneg : ∀ (q z : ℤ), 0 ≤ (z - q) * (z - q - 1) := by
    intro q z
    by_cases h : 0 ≤ z - q - 1
    · exact mul_nonneg (by omega) h
    · have h1 : z - q - 1 ≤ 0 := by omega
      have h0 : z - q ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos h0 h1
  have hpoint : ∀ (q z : ℤ), z^2 ≥ q^2 + (2*q+1)*(z - q) := by
    intro q z
    have h := hd_nonneg q z
    have hEq : (z - q) * (z - q - 1) = z^2 - (q^2 + (2*q+1)*(z - q)) := by
      ring
    linarith
  have block_bound : ∀ (V : Finset ℕ) (s : ℤ), V.Nonempty →
      ∀ y : ℕ → ℤ, (∑ i ∈ V, y i) = s →
        C (V.card : ℤ) s ≤ ∑ i ∈ V, (y i)^2 ∧
          ((∑ i ∈ V, (y i)^2) = C (V.card : ℤ) s ↔ flat y V) := by
    intro V s hVne y hysum
    have hkposNat : 0 < V.card := Finset.card_pos.mpr hVne
    have hkpos : (0 : ℤ) < (V.card : ℤ) := by exact_mod_cast hkposNat
    let k : ℤ := (V.card : ℤ)
    let q : ℤ := s / k
    let r : ℤ := s % k
    have hk_ne : k ≠ 0 := ne_of_gt hkpos
    have hs_eq : s = k * q + r := by
      dsimp only [q, r]
      exact (Int.mul_ediv_add_emod s k).symm
    have hr_nonneg : 0 ≤ r := by
      dsimp only [r]
      exact Int.emod_nonneg s hk_ne
    have hr_lt : r < k := by
      dsimp only [r]
      exact Int.emod_lt_of_pos s hkpos
    have hCk : C k s = k * q^2 + 2 * q * r + r := by
      have h := hC_formula k s hkpos
      simpa only [q, r] using h
    have hsum_q : (∑ i ∈ V, (q)^2) = k * q^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_diff : (∑ i ∈ V, (y i - q)) = r := by
      rw [Finset.sum_sub_distrib, hysum, Finset.sum_const, nsmul_eq_mul]
      have hkq : ((V.card : ℕ) : ℤ) * q = k * q := by dsimp only [k]
      rw [hkq, hs_eq]
      ring
    have hsum_lin : (∑ i ∈ V, (q^2 + (2*q+1)*(y i - q))) =
        k * q^2 + (2*q+1) * r := by
      rw [Finset.sum_add_distrib, hsum_q]
      have h2 : (∑ i ∈ V, (2*q+1)*(y i - q)) = (2*q+1)*r := by
        rw [← Finset.mul_sum, hsum_diff]
      rw [h2]
    have hCeq : C (V.card : ℤ) s = k * q^2 + (2*q+1) * r := by
      rw [show C (V.card : ℤ) s = C k s from rfl, hCk]
      ring
    have hlower : C (V.card : ℤ) s ≤ ∑ i ∈ V, (y i)^2 := by
      have hle : (∑ i ∈ V, (q^2 + (2*q+1)*(y i - q))) ≤ ∑ i ∈ V, (y i)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact hpoint q (y i)
      calc
        C (V.card : ℤ) s = k * q^2 + (2*q+1) * r := hCeq
        _ = ∑ i ∈ V, (q^2 + (2*q+1)*(y i - q)) := hsum_lin.symm
        _ ≤ ∑ i ∈ V, (y i)^2 := hle
    have hd_zero_iff : ∀ z : ℤ, (z - q)*(z - q - 1) = 0 ↔ z = q ∨ z = q+1 := by
      intro z
      rw [mul_eq_zero]
      constructor
      · rintro (h | h)
        · left; omega
        · right; omega
      · rintro (h | h)
        · left; omega
        · right; omega
    have hsquare_eq : (∑ i ∈ V, (y i)^2) =
        C (V.card : ℤ) s + ∑ i ∈ V, (y i - q)*(y i - q - 1) := by
      have hterm : ∀ i ∈ V, (y i)^2 =
          (q^2 + (2*q+1)*(y i - q)) + (y i - q)*(y i - q - 1) := by
        intro i hi
        ring
      calc
        (∑ i ∈ V, (y i)^2) =
            ∑ i ∈ V, ((q^2 + (2*q+1)*(y i - q)) + (y i - q)*(y i - q - 1)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hterm i hi
        _ = (∑ i ∈ V, (q^2 + (2*q+1)*(y i - q))) +
            ∑ i ∈ V, (y i - q)*(y i - q - 1) := by
              rw [Finset.sum_add_distrib]
        _ = C (V.card : ℤ) s + ∑ i ∈ V, (y i - q)*(y i - q - 1) := by
              rw [hsum_lin, ← hCeq]
    have heq_iff_sumd : (∑ i ∈ V, (y i)^2 = C (V.card : ℤ) s) ↔
        (∑ i ∈ V, (y i - q)*(y i - q - 1)) = 0 := by
      rw [hsquare_eq]
      constructor
      · intro h
        linarith
      · intro h
        rw [h, add_zero]
    have heq_iff_all : (∑ i ∈ V, (y i)^2 = C (V.card : ℤ) s) ↔
        ∀ i ∈ V, y i = q ∨ y i = q+1 := by
      rw [heq_iff_sumd, Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hd_nonneg q (y i))]
      constructor
      · intro h i hi
        exact (hd_zero_iff (y i)).mp (h i hi)
      · intro h i hi
        exact (hd_zero_iff (y i)).mpr (h i hi)
    have hflat_to_all : flat y V → ∀ i ∈ V, y i = q ∨ y i = q+1 := by
      intro hflat i hi
      have hnot_low : ¬ (y i ≤ q - 1) := by
        intro hle
        have hb_le : ∀ j ∈ V, y j ≤ q := by
          intro j hj
          have hle_ij := (abs_le.mp (hflat i hi j hj)).1
          omega
        have hsum_le : (∑ j ∈ V, y j) ≤ ∑ j ∈ V, (q : ℤ) := by
          apply Finset.sum_le_sum
          intro j hj
          exact hb_le j hj
        have hsumq : (∑ j ∈ V, (q : ℤ)) = k * q := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hysum, hsumq] at hsum_le
        have hr0 : r = 0 := by omega
        have hskq : s = k * q := by
          rw [hs_eq, hr0]
          ring
        have hnonneg : ∀ j ∈ V, 0 ≤ q - y j := by
          intro j hj
          linarith [hb_le j hj]
        have hzero : (∑ j ∈ V, (q - y j)) = 0 := by
          rw [Finset.sum_sub_distrib, hsumq, hysum, hskq]
          ring
        have hqi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i hi
        omega
      have hnot_high : ¬ (q + 2 ≤ y i) := by
        intro hge
        have hb_ge : ∀ j ∈ V, q + 1 ≤ y j := by
          intro j hj
          have hle_ij := (abs_le.mp (hflat i hi j hj)).2
          omega
        have hsum_ge : (∑ j ∈ V, (q + 1 : ℤ)) ≤ ∑ j ∈ V, y j := by
          apply Finset.sum_le_sum
          intro j hj
          exact hb_ge j hj
        have hsumq1 : (∑ j ∈ V, (q + 1 : ℤ)) = k * q + k := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hysum, hsumq1] at hsum_ge
        linarith [hs_eq, hr_lt, hsum_ge]
      have h1 : q ≤ y i := by omega
      have h2 : y i ≤ q + 1 := by omega
      by_cases hq : y i = q
      · exact Or.inl hq
      · exact Or.inr (by omega)
    have heq_iff_flat : (∑ i ∈ V, (y i)^2 = C (V.card : ℤ) s) ↔ flat y V := by
      rw [heq_iff_all]
      constructor
      · intro hall i hi j hj
        rcases hall i hi with h1 | h1 <;> rcases hall j hj with h2 | h2
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
      · intro hflat
        exact hflat_to_all hflat
    exact ⟨hlower, heq_iff_flat⟩
  have block_exists : ∀ (V : Finset ℕ) (s : ℤ), V.Nonempty →
      ∃ z : ℕ → ℤ, (∑ i ∈ V, z i) = s ∧
        (∑ i ∈ V, (z i)^2) = C (V.card : ℤ) s ∧ flat z V := by
    intro V s hVne
    have hkposNat : 0 < V.card := Finset.card_pos.mpr hVne
    have hkpos : (0 : ℤ) < (V.card : ℤ) := by exact_mod_cast hkposNat
    let k : ℤ := (V.card : ℤ)
    let q : ℤ := s / k
    let r : ℤ := s % k
    have hk_ne : k ≠ 0 := ne_of_gt hkpos
    have hs_eq : s = k * q + r := by
      dsimp only [q, r]
      exact (Int.mul_ediv_add_emod s k).symm
    have hr_nonneg : 0 ≤ r := by
      dsimp only [r]
      exact Int.emod_nonneg s hk_ne
    have hr_lt : r < k := by
      dsimp only [r]
      exact Int.emod_lt_of_pos s hkpos
    have hr_nat_le : r.toNat ≤ V.card := by
      have hlt : r.toNat < V.card := by
        rw [Int.toNat_lt hr_nonneg]
        simpa only [k] using hr_lt
      exact le_of_lt hlt
    obtain ⟨W, hWV, hWcard⟩ := Finset.exists_subset_card_eq (s := V) (n := r.toNat) hr_nat_le
    let z : ℕ → ℤ := fun i => if i ∈ W then q+1 else if i ∈ V then q else 0
    have hVW_card : (V \ W).card = V.card - r.toNat := by
      rw [Finset.card_sdiff_of_subset hWV, hWcard]
    have hsumW : (∑ i ∈ W, z i) = (r.toNat : ℤ) * (q+1) := by
      calc
        (∑ i ∈ W, z i) = ∑ i ∈ W, (q+1) := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp only [z]
          simp [hi]
        _ = W.card • (q+1) := by rw [Finset.sum_const]
        _ = (r.toNat : ℤ) * (q+1) := by rw [hWcard, nsmul_eq_mul]
    have hsumVW : (∑ i ∈ V \ W, z i) = ((V.card - r.toNat : ℕ) : ℤ) * q := by
      calc
        (∑ i ∈ V \ W, z i) = ∑ i ∈ V \ W, q := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiV : i ∈ V := (Finset.mem_sdiff.mp hi).1
          have hiW : i ∉ W := (Finset.mem_sdiff.mp hi).2
          dsimp only [z]
          simp [hiV, hiW]
        _ = (V \ W).card • q := by rw [Finset.sum_const]
        _ = ((V.card - r.toNat : ℕ) : ℤ) * q := by
          rw [hVW_card, nsmul_eq_mul]
    have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hsubcast : ((V.card - r.toNat : ℕ) : ℤ) = k - (r.toNat : ℤ) := by
      rw [Nat.cast_sub hr_nat_le]
    have hsumV : (∑ i ∈ V, z i) = s := by
      have h := Finset.sum_sdiff (s₁ := W) (s₂ := V) (f := z) hWV
      rw [← h, hsumVW, hsumW, hs_eq, hsubcast, hr_cast]
      ring
    have hsqW : (∑ i ∈ W, (z i)^2) = (r.toNat : ℤ) * (q+1)^2 := by
      calc
        (∑ i ∈ W, (z i)^2) = ∑ i ∈ W, (q+1)^2 := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp only [z]
          simp [hi]
        _ = W.card • (q+1)^2 := by rw [Finset.sum_const]
        _ = (r.toNat : ℤ) * (q+1)^2 := by rw [hWcard, nsmul_eq_mul]
    have hsqVW : (∑ i ∈ V \ W, (z i)^2) =
        ((V.card - r.toNat : ℕ) : ℤ) * q^2 := by
      calc
        (∑ i ∈ V \ W, (z i)^2) = ∑ i ∈ V \ W, q^2 := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiV : i ∈ V := (Finset.mem_sdiff.mp hi).1
          have hiW : i ∉ W := (Finset.mem_sdiff.mp hi).2
          dsimp only [z]
          simp [hiV, hiW]
        _ = (V \ W).card • q^2 := by rw [Finset.sum_const]
        _ = ((V.card - r.toNat : ℕ) : ℤ) * q^2 := by
          rw [hVW_card, nsmul_eq_mul]
    have hCk : C k s = k * q^2 + 2 * q * r + r := by
      have h := hC_formula k s hkpos
      simpa only [q, r] using h
    have hCval : C (V.card : ℤ) s = k * q^2 + 2 * q * r + r := by
      rw [show C (V.card : ℤ) s = C k s from rfl, hCk]
    have hsqV : (∑ i ∈ V, (z i)^2) = C (V.card : ℤ) s := by
      have h := Finset.sum_sdiff (s₁ := W) (s₂ := V) (f := fun i => (z i)^2) hWV
      rw [← h, hsqVW, hsqW, hCval, hsubcast, hr_cast]
      ring
    have hzV : ∀ i ∈ V, z i = q ∨ z i = q+1 := by
      intro i hi
      by_cases hiW : i ∈ W
      · right
        dsimp only [z]
        simp [hiW]
      · left
        dsimp only [z]
        simp [hi, hiW]
    have hflatV : flat z V := by
      intro i hi j hj
      rcases hzV i hi with h1 | h1 <;> rcases hzV j hj with h2 | h2
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
    exact ⟨z, hsumV, hsqV, hflatV⟩
  constructor
  · obtain ⟨zB, hzBsum, hzBsq, hzBflat⟩ := block_exists B t hBne
    obtain ⟨zC, hzCsum, hzCsq, hzCflat⟩ := block_exists (U \ B) (-t) hCne
    let y : ℕ → ℤ := fun i => if i ∈ B then zB i else if i ∈ U \ B then zC i else 0
    have hsumB_y : (∑ i ∈ B, y i) = ∑ i ∈ B, zB i := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [y]
      simp [hi]
    have hsumC_y : (∑ i ∈ U \ B, y i) = ∑ i ∈ U \ B, zC i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiB : i ∉ B := (Finset.mem_sdiff.mp hi).2
      dsimp only [y]
      simp [hi, hiB]
    have hsumB_eq : (∑ i ∈ B, y i) = t := by
      rw [hsumB_y, hzBsum]
    have hsumC_eq : (∑ i ∈ U \ B, y i) = -t := by
      rw [hsumC_y, hzCsum]
    have hsumU_eq : (∑ i ∈ U, y i) = 0 := by
      have h := Finset.sum_sdiff (s₁ := B) (s₂ := U) (f := y) hBU
      rw [← h, hsumC_eq, hsumB_eq]
      ring
    have hsqB_y : (∑ i ∈ B, (y i)^2) = ∑ i ∈ B, (zB i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [y]
      simp [hi]
    have hsqC_y : (∑ i ∈ U \ B, (y i)^2) = ∑ i ∈ U \ B, (zC i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiB : i ∉ B := (Finset.mem_sdiff.mp hi).2
      dsimp only [y]
      simp [hi, hiB]
    have hsqU_eq : (∑ i ∈ U, (y i)^2) = H := by
      have h := Finset.sum_sdiff (s₁ := B) (s₂ := U) (f := fun i => (y i)^2) hBU
      rw [← h, hsqC_y, hsqB_y, hzCsq, hzBsq]
      dsimp only [H]
      ring
    exact ⟨y, ⟨hsumU_eq, hsumB_eq⟩, hsqU_eq⟩
  · intro y hok
    have hsumB_t : (∑ i ∈ B, y i) = t := hok.2
    have hsumC_t : (∑ i ∈ U \ B, y i) = -t := by
      have h := Finset.sum_sdiff_eq_sub (s₁ := B) (s₂ := U) (f := y) hBU
      rw [h, hok.1, hok.2]
      ring
    obtain ⟨hB_lower, hB_iff⟩ := block_bound B t hBne y hsumB_t
    obtain ⟨hC_lower, hC_iff⟩ := block_bound (U \ B) (-t) hCne y hsumC_t
    have hsq_split : (∑ i ∈ U, (y i)^2) =
        (∑ i ∈ B, (y i)^2) + (∑ i ∈ U \ B, (y i)^2) := by
      have h := Finset.sum_sdiff (s₁ := B) (s₂ := U) (f := fun i => (y i)^2) hBU
      rw [← h, add_comm]
    have hHdef : H = C (B.card : ℤ) t + C (((U \ B).card : ℕ) : ℤ) (-t) := rfl
    have hlower : H ≤ ∑ i ∈ U, (y i)^2 := by
      rw [hsq_split, hHdef]
      linarith [hB_lower, hC_lower]
    have heq_iff : (∑ i ∈ U, (y i)^2) = H ↔ flat y B ∧ flat y (U \ B) := by
      rw [hsq_split]
      constructor
      · intro h
        rw [hHdef] at h
        have hB_eq : (∑ i ∈ B, (y i)^2) = C (B.card : ℤ) t := by
          linarith [hB_lower, hC_lower, h]
        have hC_eq : (∑ i ∈ U \ B, (y i)^2) =
            C (((U \ B).card : ℕ) : ℤ) (-t) := by
          linarith [hB_lower, hC_lower, h]
        exact ⟨hB_iff.mp hB_eq, hC_iff.mp hC_eq⟩
      · intro hflat
        rcases hflat with ⟨hfB, hfC⟩
        have hB_eq := hB_iff.mpr hfB
        have hC_eq := hC_iff.mpr hfC
        rw [hB_eq, hC_eq, hHdef]
    exact ⟨hlower, heq_iff⟩
