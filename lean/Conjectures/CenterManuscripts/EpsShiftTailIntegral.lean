import Mathlib

theorem Conjectures.CenterManuscripts.EpsShiftTailIntegral :
    (by
  classical
  exact ∀ H N : ℕ, 1 ≤ H →
    ∑ h ∈ Finset.Ioc H N, (1:ℝ)/(h:ℝ)^8 ≤ 1/(7*(H:ℝ)^7)) := by
  classical
  intro H N hH
  let f : ℝ → ℝ := fun x => x ^ (-8 : ℝ)
  have hterm : ∀ h ∈ Finset.Ioc H N, (1 : ℝ) / (h : ℝ) ^ 8 = f (h : ℝ) := by
    intro h hh
    simp only [f]
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
    rw [zpow_neg, zpow_natCast]
    field_simp
  by_cases hHN : H ≤ N
  · have himage : Finset.image (fun i : ℕ => i + 1) (Finset.Ico H N) = Finset.Ioc H N := by
      ext h
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Ioc]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        omega
      · rintro ⟨hh1, hh2⟩
        refine ⟨h - 1, ⟨?_, ?_⟩, ?_⟩ <;> omega
    have hconv : (∑ h ∈ Finset.Ioc H N, (1 : ℝ) / (h : ℝ) ^ 8)
        = ∑ i ∈ Finset.Ico H N, f ((i + 1 : ℕ) : ℝ) := by
      calc
        (∑ h ∈ Finset.Ioc H N, (1 : ℝ) / (h : ℝ) ^ 8)
            = ∑ h ∈ Finset.Ioc H N, f (h : ℝ) :=
                Finset.sum_congr rfl hterm
        _ = ∑ i ∈ Finset.Ico H N, f ((i + 1 : ℕ) : ℝ) := by
              rw [← himage, Finset.sum_image]
              intro x hx y hy hxy
              simp only at hxy
              omega
    have hanti : AntitoneOn f (Set.Icc (H : ℝ) (N : ℝ)) := by
      have hbase := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
        (r := (-8 : ℝ)) (by norm_num)
      refine hbase.mono ?_
      intro x hx
      have hHpos : (0 : ℝ) < (H : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
      exact lt_of_lt_of_le hHpos hx.1
    have hsumint := hanti.sum_le_integral_Ico hHN
    rw [hconv]
    refine le_trans hsumint ?_
    simp only [f]
    have h0not : (0 : ℝ) ∉ Set.uIcc (H : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hHN)]
      intro h0
      have hHpos : (0 : ℝ) < (H : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
      simp only [Set.mem_Icc] at h0
      linarith
    rw [integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
    norm_num
    have hB : 0 ≤ ((N : ℝ) ^ 7)⁻¹ := by positivity
    nlinarith [hB]
  · have hempty : Finset.Ioc H N = ∅ := by
      ext h
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty]
    simp only [Finset.sum_empty]
    positivity
