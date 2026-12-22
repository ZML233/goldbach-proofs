import Mathlib

theorem Conjectures.Bsd.ClosureRareEventShannonEntropyBound : (by classical exact ∀ {A α : Type} [Finite A] (f : A → α) (bad : A → Prop) (s : Finset α), (∀ a, ¬ bad a → f a ∈ s) → ∀ {u v δ : ℝ}, (s.card : ℝ) ≤ u → 1 ≤ u → (Nat.card (Set.range f) : ℝ) ≤ v → 0 < δ → (∑' a : A, -Real.log ((Nat.card {a' : A // f a' = f a} : ℝ) / (Nat.card A : ℝ))) / (Nat.card A : ℝ) ≤ Real.log u + δ + ((Nat.card {a : A // bad a} : ℝ) / (Nat.card A : ℝ)) * (Real.log v - Real.log δ)) := by
  classical
  intro A α _ f bad s hgood u v δ hsu hu1 hfv hδ
  haveI : Fintype A := Fintype.ofFinite A
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  by_cases hne : IsEmpty A
  · have hA0 : Nat.card A = 0 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    simp only [hA0, Nat.cast_zero, div_zero, zero_mul, add_zero]
    linarith
  · rw [not_isEmpty_iff] at hne
    have hA_card : Nat.card A = Fintype.card A := Nat.card_eq_fintype_card
    have hA_pos : (0 : ℝ) < (Nat.card A : ℝ) := by
      rw [hA_card]; exact_mod_cast Fintype.card_pos
    let t : Finset α := Finset.univ.image f
    have ht_set : (t : Set α) = Set.range f := by
      ext y; simp [t]
    have ht_card : Nat.card (Set.range f) = t.card := by
      rw [← ht_set, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have ht_pos : 0 < t.card := by
      obtain ⟨a0⟩ := hne
      exact Finset.card_pos.mpr ⟨f a0, Finset.mem_image_of_mem f (Finset.mem_univ a0)⟩
    have hv_pos : 0 < v := by
      have h1 : (1 : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast ht_pos
      rw [ht_card] at hfv
      linarith
    let w : α → ℝ := fun y => (if y ∈ s then u⁻¹ else 0) + δ / v
    have hw_ge_dv : ∀ y, δ / v ≤ w y := fun y => by
      dsimp only [w]
      split_ifs <;> linarith [inv_nonneg.mpr hu_pos.le]
    have hw_pos : ∀ y, 0 < w y := fun y => lt_of_lt_of_le (div_pos hδ hv_pos) (hw_ge_dv y)
    -- Sum of w over t is at most 1 + δ
    have hw_sum : (∑ y ∈ t, w y) ≤ 1 + δ := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h1 : (∑ y ∈ t, if y ∈ s then u⁻¹ else 0) ≤ 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hsub : (t.filter (· ∈ s)).card ≤ s.card := by
          refine Finset.card_le_card fun y hy => (Finset.mem_filter.mp hy).2
        have hsubR : ((t.filter (· ∈ s)).card : ℝ) ≤ u :=
          (Nat.cast_le.mpr hsub).trans hsu
        calc ((t.filter (· ∈ s)).card : ℝ) * u⁻¹ ≤ u * u⁻¹ :=
              mul_le_mul_of_nonneg_right hsubR (inv_nonneg.mpr hu_pos.le)
          _ = 1 := mul_inv_cancel₀ hu_pos.ne'
      have h2 : (t.card : ℝ) * (δ / v) ≤ δ := by
        rw [ht_card] at hfv
        calc (t.card : ℝ) * (δ / v) ≤ v * (δ / v) :=
              mul_le_mul_of_nonneg_right hfv (div_nonneg hδ.le hv_pos.le)
          _ = δ := mul_div_cancel₀ δ hv_pos.ne'
      linarith
    -- Pointwise bound via log(w(f a) / p(a)) ≤ w(f a) / p(a) - 1
    let fibCard : α → ℕ := fun y => (Finset.univ.filter (fun a' : A => f a' = y)).card
    have hfib_eq : ∀ y : α, Nat.card {a' : A // f a' = y} = fibCard y := fun y => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfib_pos : ∀ a : A, (0 : ℝ) < (fibCard (f a) : ℝ) := fun a => by
      have : 0 < fibCard (f a) := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
      exact_mod_cast this
    have hpt : ∀ a : A,
        -Real.log ((Nat.card {a' : A // f a' = f a} : ℝ) / (Nat.card A : ℝ)) ≤
          Real.log u + (if bad a then Real.log v - Real.log δ else 0) +
            ((Nat.card A : ℝ) * w (f a) / (fibCard (f a) : ℝ) - 1) := by
      intro a
      rw [hfib_eq (f a)]
      let p : ℝ := (fibCard (f a) : ℝ) / (Nat.card A : ℝ)
      have hp_pos : 0 < p := div_pos (hfib_pos a) hA_pos
      have hratio : w (f a) / p = (Nat.card A : ℝ) * w (f a) / (fibCard (f a) : ℝ) := by
        dsimp only [p]; field_simp [(hfib_pos a).ne', hA_pos.ne']
      have hgibbs : Real.log (w (f a)) - Real.log p ≤ w (f a) / p - 1 := by
        rw [← Real.log_div (hw_pos (f a)).ne' hp_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (hw_pos (f a)) hp_pos)
      have hw_log : -Real.log (w (f a)) ≤ Real.log u + (if bad a then Real.log v - Real.log δ else 0) := by
        by_cases hba : bad a
        · simp only [hba, ↓reduceIte]
          have h1 : Real.log (δ / v) ≤ Real.log (w (f a)) :=
            Real.log_le_log (div_pos hδ hv_pos) (hw_ge_dv (f a))
          rw [Real.log_div hδ.ne' hv_pos.ne'] at h1
          linarith
        · simp only [hba, ↓reduceIte, add_zero]
          have hmem : f a ∈ s := hgood a hba
          have hw_ge_u : u⁻¹ ≤ w (f a) := by
            dsimp only [w]; rw [if_pos hmem]; linarith [div_pos hδ hv_pos]
          have h1 : Real.log u⁻¹ ≤ Real.log (w (f a)) :=
            Real.log_le_log (inv_pos.mpr hu_pos) hw_ge_u
          rw [Real.log_inv] at h1
          linarith
      rw [hratio] at hgibbs
      linarith
    -- Sum pointwise bound over A
    rw [tsum_fintype]
    have hsum_le : (∑ a : A, -Real.log ((Nat.card {a' : A // f a' = f a} : ℝ) / (Nat.card A : ℝ))) ≤
        ∑ a : A, (Real.log u + (if bad a then Real.log v - Real.log δ else 0) +
          ((Nat.card A : ℝ) * w (f a) / (fibCard (f a) : ℝ) - 1)) :=
      Finset.sum_le_sum fun a _ => hpt a
    -- Evaluate the fiberwise sum: ∑ a, (|A| * w(f a) / fibCard(f a)) = |A| * ∑ y ∈ t, w y
    have hfib_sum : (∑ a : A, (Nat.card A : ℝ) * w (f a) / (fibCard (f a) : ℝ)) =
        (Nat.card A : ℝ) * ∑ y ∈ t, w y := by
      have hmaps : ∀ a ∈ (Finset.univ : Finset A), f a ∈ t := fun a _ =>
        Finset.mem_image_of_mem f (Finset.mem_univ a)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne_y : 0 < fibCard y := by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
      have hne_yR : (fibCard y : ℝ) ≠ 0 := by exact_mod_cast hne_y.ne'
      have hcongr : ∑ a ∈ Finset.univ.filter (fun a : A => f a = y),
          (Nat.card A : ℝ) * w (f a) / (fibCard (f a) : ℝ) =
          ∑ _a ∈ Finset.univ.filter (fun a : A => f a = y),
            (Nat.card A : ℝ) * w y / (fibCard y : ℝ) :=
        Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      change (fibCard y : ℝ) * ((Nat.card A : ℝ) * w y / (fibCard y : ℝ)) = (Nat.card A : ℝ) * w y
      field_simp [hne_yR]
    have hbad_sum : (∑ a : A, if bad a then Real.log v - Real.log δ else 0) =
        (Nat.card {a : A // bad a} : ℝ) * (Real.log v - Real.log δ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hrhs_eval : (∑ a : A, (Real.log u + (if bad a then Real.log v - Real.log δ else 0) +
          ((Nat.card A : ℝ) * w (f a) / (fibCard (f a) : ℝ) - 1))) =
        (Nat.card A : ℝ) * Real.log u +
        (Nat.card {a : A // bad a} : ℝ) * (Real.log v - Real.log δ) +
        (Nat.card A : ℝ) * ((∑ y ∈ t, w y) - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hA_card.symm, hbad_sum, hfib_sum]
      ring
    rw [hrhs_eval] at hsum_le
    rw [div_le_iff₀ hA_pos]
    have hstep : (Nat.card A : ℝ) * ((∑ y ∈ t, w y) - 1) ≤ (Nat.card A : ℝ) * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hA_pos.le
    have hdiv_eq : (Real.log u + δ +
        (Nat.card {a : A // bad a} : ℝ) / (Nat.card A : ℝ) * (Real.log v - Real.log δ)) *
        (Nat.card A : ℝ) =
        (Nat.card A : ℝ) * Real.log u + (Nat.card A : ℝ) * δ +
        (Nat.card {a : A // bad a} : ℝ) * (Real.log v - Real.log δ) := by
      field_simp [hA_pos.ne']
    rw [hdiv_eq]
    linarith
