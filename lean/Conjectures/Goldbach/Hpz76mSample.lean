import Mathlib

theorem Conjectures.Goldbach.Hpz76mSample : (by
  classical
  exact
    ∀ (I A : Finset ℕ) (a b : ℕ → ℤ) (H : ℕ),
      A ⊆ I → (∀ i ∈ I, |a i| ≤ (H:ℤ) ∧ |b i| ≤ (H:ℤ)) →
      ((∃ t p : ℝ, A = I.filter fun i => p < (a i:ℝ) + t*(b i:ℝ)) ↔
        (∃ u v : ℤ, |u| ≤ 4*(H:ℤ)+1 ∧ 0 < v ∧ v ≤ 4*(H:ℤ)+1 ∧
          ∀ i ∈ A, ∀ j ∈ I, j ∉ A → v*a j+u*b j < v*a i+u*b i))) := by
  intro I A a b H hAI hb
  have hab : ∀ i ∈ I, ∀ j ∈ I, |a i - a j| ≤ 2*(H:ℤ) ∧ |b i - b j| ≤ 2*(H:ℤ) := by
    intro i hi j hj
    obtain ⟨h1, h2⟩ := hb i hi
    obtain ⟨h3, h4⟩ := hb j hj
    rw [abs_le] at h1 h2 h3 h4 ⊢
    rw [abs_le]
    constructor <;> constructor <;> linarith
  constructor
  · rintro ⟨t, p, hA⟩
    have key : ∀ i ∈ A, ∀ j ∈ I, j ∉ A →
        (0:ℝ) < ((a i - a j : ℤ):ℝ) + t * ((b i - b j : ℤ):ℝ) := by
      intro i hi j hj hjA
      have h1 := hi
      have h2 := hjA
      rw [hA, Finset.mem_filter] at h1 h2
      push_neg at h2
      have h3 := h2 hj
      push_cast
      linarith [h1.2]
    suffices hsuf : ∃ u v : ℤ, |u| ≤ 4*(H:ℤ)+1 ∧ 0 < v ∧ v ≤ 4*(H:ℤ)+1 ∧
        ∀ i ∈ A, ∀ j ∈ I, j ∉ A → 0 < v*(a i - a j) + u*(b i - b j) by
      obtain ⟨u, v, h1, h2, h3, h4⟩ := hsuf
      refine ⟨u, v, h1, h2, h3, ?_⟩
      intro i hi j hj hjA
      have := h4 i hi j hj hjA
      linarith
    set Pr := A ×ˢ (I \ A) with hPr
    set Lo := Pr.filter (fun q => b q.2 < b q.1) with hLo
    set Up := Pr.filter (fun q => b q.1 < b q.2) with hUp
    have memPr : ∀ i ∈ A, ∀ j ∈ I, j ∉ A → (i, j) ∈ Pr := by
      intro i hi j hj hjA
      rw [hPr, Finset.mem_product, Finset.mem_sdiff]
      exact ⟨hi, hj, hjA⟩
    have gen : ∀ u v : ℤ, 0 < v →
        (∀ q ∈ Lo, 0 < v*(a q.1 - a q.2) + u*(b q.1 - b q.2)) →
        (∀ q ∈ Up, 0 < v*(a q.1 - a q.2) + u*(b q.1 - b q.2)) →
        ∀ i ∈ A, ∀ j ∈ I, j ∉ A → 0 < v*(a i - a j) + u*(b i - b j) := by
      intro u v hv hL hU i hi j hj hjA
      rcases lt_trichotomy (b i) (b j) with hlt | heq | hgt
      · exact hU (i, j) (by rw [hUp, Finset.mem_filter]; exact ⟨memPr i hi j hj hjA, hlt⟩)
      · have k := key i hi j hj hjA
        rw [heq, sub_self] at k
        push_cast at k
        have : (0:ℝ) < ((a i - a j : ℤ):ℝ) := by push_cast; linarith
        have h5 : 0 < a i - a j := by exact_mod_cast this
        rw [heq, sub_self, mul_zero, add_zero]
        exact mul_pos hv h5
      · exact hL (i, j) (by rw [hLo, Finset.mem_filter]; exact ⟨memPr i hi j hj hjA, hgt⟩)
    have qI : ∀ q ∈ Pr, q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ∈ A ∧ q.2 ∉ A := by
      intro q hq
      rw [hPr, Finset.mem_product, Finset.mem_sdiff] at hq
      exact ⟨hAI hq.1, hq.2.1, hq.1, hq.2.2⟩
    have loP : ∀ q ∈ Lo, q ∈ Pr ∧ b q.2 < b q.1 := fun q hq => Finset.mem_filter.mp hq
    have upP : ∀ q ∈ Up, q ∈ Pr ∧ b q.1 < b q.2 := fun q hq => Finset.mem_filter.mp hq
    have keyq : ∀ q ∈ Pr, (0:ℝ) < ((a q.1 - a q.2 : ℤ):ℝ) + t * ((b q.1 - b q.2 : ℤ):ℝ) := by
      intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := qI q hq
      exact key q.1 h3 q.2 h2 h4
    have bnd : ∀ q ∈ Pr, |a q.1 - a q.2| ≤ 2*(H:ℤ) ∧ |b q.1 - b q.2| ≤ 2*(H:ℤ) := by
      intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := qI q hq
      exact hab _ h1 _ h2
    have H0 : (0:ℤ) ≤ H := by positivity
    by_cases hL : Lo.Nonempty
    · by_cases hU : Up.Nonempty
      · obtain ⟨q0, hq0, hmax⟩ := Lo.exists_max_image
          (fun q => ((a q.2 - a q.1 : ℤ):ℝ) / ((b q.1 - b q.2 : ℤ):ℝ)) hL
        obtain ⟨q1, hq1, hmin⟩ := Up.exists_min_image
          (fun q => ((a q.1 - a q.2 : ℤ):ℝ) / ((b q.2 - b q.1 : ℤ):ℝ)) hU
        obtain ⟨hq0P, hq0b⟩ := loP q0 hq0
        obtain ⟨hq1P, hq1b⟩ := upP q1 hq1
        set m1 := a q0.2 - a q0.1 with hm1
        set k1 := b q0.1 - b q0.2 with hk1
        set m2 := a q1.1 - a q1.2 with hm2
        set k2 := b q1.2 - b q1.1 with hk2
        have k1p : 0 < k1 := by rw [hk1]; linarith
        have k2p : 0 < k2 := by rw [hk2]; linarith
        have k1r : (0:ℝ) < k1 := by exact_mod_cast k1p
        have k2r : (0:ℝ) < k2 := by exact_mod_cast k2p
        have e0 := keyq q0 hq0P
        have e1 := keyq q1 hq1P
        have t1 : (m1:ℝ) < t * k1 := by
          rw [hm1, hk1]; push_cast at e0 ⊢; linarith
        have t2 : t * k2 < (m2:ℝ) := by
          rw [hm2, hk2]; push_cast at e1 ⊢; linarith
        have cr : (m1:ℝ) * k2 < m2 * k1 := by
          nlinarith [mul_lt_mul_of_pos_right t1 k2r, mul_lt_mul_of_pos_right t2 k1r]
        have cz : m1 * k2 < m2 * k1 := by exact_mod_cast cr
        refine ⟨m1 + m2, k1 + k2, ?_, by omega, ?_, ?_⟩
        · have b0 := (bnd q0 hq0P).1
          have b1 := (bnd q1 hq1P).1
          rw [abs_le] at b0 b1 ⊢
          rw [hm1, hm2]
          constructor <;> linarith
        · have b0 := (bnd q0 hq0P).2
          have b1 := (bnd q1 hq1P).2
          rw [abs_le] at b0 b1
          rw [hk1, hk2]
          linarith
        · apply gen _ _ (by omega)
          · intro q hq
            obtain ⟨hqP, hqb⟩ := loP q hq
            have hm := hmax q hq
            have hdb : (0:ℝ) < ((b q.1 - b q.2 : ℤ):ℝ) := by
              have : 0 < b q.1 - b q.2 := by linarith
              exact_mod_cast this
            have hm' : ((a q.2 - a q.1 : ℤ):ℝ) / ((b q.1 - b q.2 : ℤ):ℝ) ≤ (m1:ℝ) / (k1:ℝ) := hm
            rw [div_le_div_iff₀ hdb k1r] at hm'
            have hz : (a q.2 - a q.1) * k1 ≤ m1 * (b q.1 - b q.2) := by exact_mod_cast hm'
            have hdbz : 0 < b q.1 - b q.2 := by linarith
            nlinarith [mul_pos hdbz (show 0 < m2 * k1 - m1 * k2 by linarith)]
          · intro q hq
            obtain ⟨hqP, hqb⟩ := upP q hq
            have hm := hmin q hq
            have hdb : (0:ℝ) < ((b q.2 - b q.1 : ℤ):ℝ) := by
              have : 0 < b q.2 - b q.1 := by linarith
              exact_mod_cast this
            have hm' : (m2:ℝ) / (k2:ℝ) ≤ ((a q.1 - a q.2 : ℤ):ℝ) / ((b q.2 - b q.1 : ℤ):ℝ) := hm
            rw [div_le_div_iff₀ k2r hdb] at hm'
            have hz : m2 * (b q.2 - b q.1) ≤ (a q.1 - a q.2) * k2 := by exact_mod_cast hm'
            have hdbz : 0 < b q.2 - b q.1 := by linarith
            nlinarith [mul_pos hdbz (show 0 < m2 * k1 - m1 * k2 by linarith)]
      · refine ⟨2*(H:ℤ)+1, 1, ?_, by norm_num, by linarith, ?_⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · apply gen _ _ (by norm_num)
          · intro q hq
            obtain ⟨hqP, hqb⟩ := loP q hq
            have b0 := (bnd q hqP).1
            rw [abs_le] at b0
            have : 1 ≤ b q.1 - b q.2 := by linarith
            nlinarith
          · intro q hq
            exact absurd ⟨q, hq⟩ hU
    · by_cases hU : Up.Nonempty
      · refine ⟨-(2*(H:ℤ)+1), 1, ?_, by norm_num, by linarith, ?_⟩
        · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
        · apply gen _ _ (by norm_num)
          · intro q hq
            exact absurd ⟨q, hq⟩ hL
          · intro q hq
            obtain ⟨hqP, hqb⟩ := upP q hq
            have b0 := (bnd q hqP).1
            rw [abs_le] at b0
            have : 1 ≤ b q.2 - b q.1 := by linarith
            nlinarith
      · refine ⟨0, 1, by simp; linarith, by norm_num, by linarith, ?_⟩
        apply gen _ _ (by norm_num)
        · intro q hq
          exact absurd ⟨q, hq⟩ hL
        · intro q hq
          exact absurd ⟨q, hq⟩ hU
  · rintro ⟨u, v, hu, hv, hv2, hsep⟩
    have hvr : (0:ℝ) < v := by exact_mod_cast hv
    set f : ℕ → ℝ := fun i => (a i:ℝ) + ((u:ℝ)/(v:ℝ))*(b i:ℝ) with hf
    have hvf : ∀ i, (v:ℝ) * f i = ((v * a i + u * b i : ℤ):ℝ) := by
      intro i
      rw [hf]
      push_cast
      field_simp
    have sep : ∀ i ∈ A, ∀ j ∈ I, j ∉ A → f j < f i := by
      intro i hi j hj hjA
      have h1 := hsep i hi j hj hjA
      have h2 : ((v * a j + u * b j : ℤ):ℝ) < ((v * a i + u * b i : ℤ):ℝ) := by exact_mod_cast h1
      rw [← hvf, ← hvf] at h2
      exact lt_of_mul_lt_mul_left h2 hvr.le
    refine ⟨(u:ℝ)/(v:ℝ), ?_⟩
    by_cases hne : (I \ A).Nonempty
    · obtain ⟨j0, hj0, hmax⟩ := (I \ A).exists_max_image f hne
      rw [Finset.mem_sdiff] at hj0
      refine ⟨f j0, ?_⟩
      ext i
      rw [Finset.mem_filter]
      constructor
      · intro hi
        exact ⟨hAI hi, sep i hi j0 hj0.1 hj0.2⟩
      · rintro ⟨hiI, hlt⟩
        by_contra hiA
        have := hmax i (Finset.mem_sdiff.mpr ⟨hiI, hiA⟩)
        have hlt' : f j0 < f i := hlt
        linarith
    · refine ⟨-(∑ i ∈ I, |f i|) - 1, ?_⟩
      ext i
      rw [Finset.mem_filter]
      constructor
      · intro hi
        refine ⟨hAI hi, ?_⟩
        have h1 := Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg (f i)) (hAI hi)
        have h2 := neg_abs_le (f i)
        show _ < f i
        linarith
      · rintro ⟨hiI, _⟩
        by_contra hiA
        exact hne ⟨i, Finset.mem_sdiff.mpr ⟨hiI, hiA⟩⟩
