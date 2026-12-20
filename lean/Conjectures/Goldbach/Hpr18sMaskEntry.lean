import Mathlib

theorem Conjectures.Goldbach.Hpr18sMaskEntry : (by
  classical
  exact
    ∀ (X : Finset ℕ) (a c b : ℕ → ℕ) (k : ℕ), 0 < k → (∀ x ∈ X, b x ≤ a x) →
      let h := fun x => a x - c x
      let good := fun S : Finset ℕ => k ≤ ∑ x ∈ S, (b x - h x)
      let ok := fun v : ℕ → ℕ => (∀ x ∈ X, v x ≤ b x) ∧
        k + (∑ x ∈ X, min (c x) (a x - v x)) ≤ ∑ x ∈ X, min (c x) (a x)
      good X → ∃ S ⊆ X, good S ∧ ∃ v, ok v ∧
        (∑ x ∈ X, v x) = k + (∑ x ∈ S, h x) ∧
        (∀ U ⊆ X, good U → (∑ x ∈ S, h x) ≤ ∑ x ∈ U, h x) ∧
        ∀ w, ok w → (∑ x ∈ X, v x) ≤ ∑ x ∈ X, w x) := by
  intro X a c b k hk hba
  dsimp only
  intro hX
  let h : ℕ → ℕ := fun x => a x - c x
  have key : ∀ x v : ℕ, v ≤ a x →
      min (c x) (a x) = min (c x) (a x - v) + (v - h x) := by
    intro x v hv
    dsimp only [h]
    omega
  have fill : ∀ (S : Finset ℕ) (cap : ℕ → ℕ) (kk : ℕ), kk ≤ ∑ x ∈ S, cap x →
      ∃ e : ℕ → ℕ, (∀ x, e x ≤ cap x) ∧ (∀ x ∉ S, e x = 0) ∧ ∑ x ∈ S, e x = kk := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro cap kk hle
      simp only [Finset.sum_empty] at hle
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp only [Finset.sum_empty]; omega⟩
    | insert x S hx ih =>
      intro cap kk hle
      rw [Finset.sum_insert hx] at hle
      by_cases hc : kk ≤ cap x
      · refine ⟨fun y => if y = x then kk else 0, ?_, ?_, ?_⟩
        · intro y
          by_cases hy : y = x
          · subst hy; simpa using hc
          · simp only [hy, ite_false]; exact Nat.zero_le _
        · intro y hy
          have hyx : y ≠ x := by rintro rfl; exact hy (Finset.mem_insert_self _ _)
          simp only [hyx, ite_false]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp only [hy, ite_false]
          · intro hx'; exact absurd (Finset.mem_insert_self _ _) hx'
      · have hclt : cap x < kk := not_le.mp hc
        have hle' : kk - cap x ≤ ∑ y ∈ S, cap y := by omega
        obtain ⟨e, he1, he2, he3⟩ := ih cap (kk - cap x) hle'
        refine ⟨fun y => if y = x then cap x else e y, ?_, ?_, ?_⟩
        · intro y
          by_cases hy : y = x
          · subst hy; simp
          · simp only [hy, ite_false]; exact he1 y
        · intro y hy
          have hyx : y ≠ x := by rintro rfl; exact hy (Finset.mem_insert_self _ _)
          have hyn : y ∉ S := fun hc' => hy (Finset.mem_insert_of_mem hc')
          simp only [hyx, ite_false]
          exact he2 y hyn
        · rw [Finset.sum_insert hx]
          have hcongr : (∑ y ∈ S, (if y = x then cap x else e y)) = ∑ y ∈ S, e y := by
            apply Finset.sum_congr rfl
            intro y hy
            have hyx : y ≠ x := fun hc' => hx (hc' ▸ hy)
            simp only [hyx, ite_false]
          rw [hcongr, he3]
          simp only [ite_true]
          omega
  let P : Finset (Finset ℕ) := X.powerset.filter (fun S => k ≤ ∑ x ∈ S, (b x - h x))
  have hXP : X ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨le_rfl, hX⟩
  obtain ⟨S, hSP, hSmin⟩ := P.exists_min_image (fun S => ∑ x ∈ S, h x) ⟨X, hXP⟩
  have hSsub : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hSP).1
  have hSgood : k ≤ ∑ x ∈ S, (b x - h x) := (Finset.mem_filter.mp hSP).2
  have hbS : ∀ x ∈ S, h x ≤ b x := by
    intro x hxS
    by_contra hlt
    have hlt' : b x < h x := not_le.mp hlt
    have hmem : S.erase x ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.Subset.trans (Finset.erase_subset x S) hSsub, ?_⟩
      have h1 : (∑ y ∈ S.erase x, (b y - h y)) + (b x - h x) = ∑ y ∈ S, (b y - h y) :=
        Finset.sum_erase_add S (fun y => b y - h y) hxS
      have hz : b x - h x = 0 := by omega
      omega
    have hH : (∑ y ∈ S.erase x, h y) < ∑ y ∈ S, h y := by
      have h1 : (∑ y ∈ S.erase x, h y) + h x = ∑ y ∈ S, h y :=
        Finset.sum_erase_add S h hxS
      omega
    have := hSmin _ hmem
    omega
  obtain ⟨e, he1, he2, he3⟩ := fill S (fun x => b x - h x) k hSgood
  let v : ℕ → ℕ := fun x => if x ∈ S then h x + e x else 0
  have hv_le : ∀ x ∈ X, v x ≤ b x := by
    intro x hxX
    by_cases hxS : x ∈ S
    · have h1 : h x + e x ≤ h x + (b x - h x) := Nat.add_le_add_left (he1 x) _
      have h2 : h x + (b x - h x) = b x := by have := hbS x hxS; omega
      dsimp only [v]
      simp only [hxS, ite_true]
      omega
    · dsimp only [v]
      simp only [hxS, ite_false]
      exact Nat.zero_le _
  have hv_supp : ∀ x ∉ S, v x = 0 := by
    intro x hx
    dsimp only [v]
    simp only [hx, ite_false]
  have hv_sum : (∑ x ∈ X, v x) = k + ∑ x ∈ S, h x := by
    have h1 : (∑ x ∈ S, v x) = ∑ x ∈ X, v x :=
      Finset.sum_subset hSsub (fun x hxX hxS => hv_supp x hxS)
    have h2 : (∑ x ∈ S, v x) = ∑ x ∈ S, (h x + e x) := by
      apply Finset.sum_congr rfl
      intro x hxS
      dsimp only [v]
      simp only [hxS, ite_true]
    calc (∑ x ∈ X, v x) = ∑ x ∈ S, v x := h1.symm
      _ = ∑ x ∈ S, (h x + e x) := h2
      _ = (∑ x ∈ S, h x) + ∑ x ∈ S, e x := Finset.sum_add_distrib
      _ = (∑ x ∈ S, h x) + k := by rw [he3]
      _ = k + ∑ x ∈ S, h x := by omega
  have hv_key : (∑ x ∈ X, (v x - h x)) = k := by
    have h1 : (∑ x ∈ S, (v x - h x)) = ∑ x ∈ X, (v x - h x) := by
      apply Finset.sum_subset hSsub
      intro x hxX hxS
      rw [hv_supp x hxS]
      simp
    have h2 : (∑ x ∈ S, (v x - h x)) = ∑ x ∈ S, e x := by
      apply Finset.sum_congr rfl
      intro x hxS
      dsimp only [v]
      simp only [hxS, ite_true]
      have := hbS x hxS
      omega
    rw [← h1, h2, he3]
  have hv_le_a : ∀ x ∈ X, v x ≤ a x := by
    intro x hxX
    have h1 := hv_le x hxX
    have h2 := hba x hxX
    omega
  have hv_main : k + (∑ x ∈ X, min (c x) (a x - v x)) ≤ ∑ x ∈ X, min (c x) (a x) := by
    have hsplit : (∑ x ∈ X, min (c x) (a x)) =
        (∑ x ∈ X, min (c x) (a x - v x)) + ∑ x ∈ X, (v x - h x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hxX
      exact key x (v x) (hv_le_a x hxX)
    rw [hsplit, hv_key]
    omega
  have hv_min : ∀ w : ℕ → ℕ, ((∀ x ∈ X, w x ≤ b x) ∧
      k + (∑ x ∈ X, min (c x) (a x - w x)) ≤ ∑ x ∈ X, min (c x) (a x)) →
      (∑ x ∈ X, v x) ≤ ∑ x ∈ X, w x := by
    intro w hw
    obtain ⟨hwb, hwk⟩ := hw
    have hw_a : ∀ x ∈ X, w x ≤ a x := by
      intro x hxX; have h1 := hwb x hxX; have h2 := hba x hxX; omega
    have hsplit : (∑ x ∈ X, min (c x) (a x)) =
        (∑ x ∈ X, min (c x) (a x - w x)) + ∑ x ∈ X, (w x - h x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hxX
      exact key x (w x) (hw_a x hxX)
    have hwk' : k ≤ ∑ x ∈ X, (w x - h x) := by omega
    let T : Finset ℕ := X.filter (fun x => h x < w x)
    have hTsub : T ⊆ X := Finset.filter_subset _ _
    have hTsum : (∑ x ∈ T, (w x - h x)) = ∑ x ∈ X, (w x - h x) := by
      apply Finset.sum_subset hTsub
      intro x hxX hxT
      have hc : ¬ (h x < w x) := fun hc' => hxT (Finset.mem_filter.mpr ⟨hxX, hc'⟩)
      omega
    have hTgood : k ≤ ∑ x ∈ T, (b x - h x) := by
      have hle : (∑ x ∈ T, (w x - h x)) ≤ ∑ x ∈ T, (b x - h x) := by
        apply Finset.sum_le_sum
        intro x hxT
        have hxX : x ∈ X := hTsub hxT
        have := hwb x hxX
        omega
      omega
    have hTP : T ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hTsub, hTgood⟩
    have hST : (∑ x ∈ S, h x) ≤ ∑ x ∈ T, h x := hSmin _ hTP
    have hTsplit : (∑ x ∈ T, w x) = (∑ x ∈ T, h x) + ∑ x ∈ T, (w x - h x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hxT
      have hwT : h x < w x := (Finset.mem_filter.mp hxT).2
      omega
    have hXw : (∑ x ∈ T, w x) ≤ ∑ x ∈ X, w x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTsub
      intro x hxX hxT
      exact Nat.zero_le _
    rw [hv_sum]
    omega
  have hSmin' : ∀ U ⊆ X, k ≤ ∑ x ∈ U, (b x - h x) → (∑ x ∈ S, h x) ≤ ∑ x ∈ U, h x := by
    intro U hU hgood
    exact hSmin U (by
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hU, hgood⟩)
  exact ⟨S, hSsub, hSgood, v, ⟨hv_le, hv_main⟩, hv_sum, hSmin', hv_min⟩
