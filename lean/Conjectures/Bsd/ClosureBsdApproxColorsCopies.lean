import Mathlib

theorem Conjectures.Bsd.ClosureBsdApproxColorsCopies : (by classical exact ∀ {s t : Set ℕ} (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t) (I : Type) [Finite I], ∃ σ : I → Equiv.Perm ℕ, (∀ i, Set.EqOn (σ i) id s) ∧ (∀ i, Disjoint (s ∪ t) (σ i '' t)) ∧ Pairwise (fun i j => Disjoint (σ i '' t) (σ j '' t))) := by
  classical
  intro s t hs ht hd I _
  haveI : Fintype I := Fintype.ofFinite I
  let S : Finset ℕ := hs.toFinset
  let T : Finset ℕ := ht.toFinset
  let B : ℕ := (S ∪ T).sup id + 1
  have hS_lt : ∀ x ∈ s, x < B := fun x hx => by
    have : x ∈ S ∪ T := Finset.mem_union_left _ (hs.mem_toFinset.mpr hx)
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) this)
  have hT_lt : ∀ x ∈ t, x < B := fun x hx => by
    have : x ∈ S ∪ T := Finset.mem_union_right _ (ht.mem_toFinset.mpr hx)
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) this)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let shift (i : I) (x : ℕ) : ℕ := x + ((e i).val + 1) * B
  let fn (i : I) (x : ℕ) : ℕ :=
    if x < B then
      if x ∈ t then shift i x else x
    else if ∃ y ∈ t, shift i y = x then
      x - ((e i).val + 1) * B
    else x
  have hinv : ∀ i x, fn i (fn i x) = x := by
    intro i x
    by_cases hx : x < B
    · by_cases hxt : x ∈ t
      · have h1 : fn i x = shift i x := by simp [fn, hx, hxt]
        have hge : ¬ shift i x < B := by dsimp [shift]; have := Nat.succ_pos (e i).val; nlinarith
        have hex : ∃ y ∈ t, shift i y = shift i x := ⟨x, hxt, rfl⟩
        have hsub : shift i x - ((e i).val + 1) * B = x := by dsimp [shift]; omega
        rw [h1]; simp [fn, hge, hex, hsub]
      · have h1 : fn i x = x := by simp [fn, hx, hxt]
        rw [h1, h1]
    · by_cases hex : ∃ y ∈ t, shift i y = x
      · obtain ⟨y, hyt, rfl⟩ := hex
        have hyB : y < B := hT_lt y hyt
        have hsub : shift i y - ((e i).val + 1) * B = y := by dsimp [shift]; omega
        have h1 : fn i (shift i y) = y := by simp [fn, hx, show ∃ z ∈ t, shift i z = shift i y from ⟨y, hyt, rfl⟩, hsub]
        rw [h1]; simp [fn, hyB, hyt]
      · have h1 : fn i x = x := by simp [fn, hx, hex]
        rw [h1, h1]
  let σ (i : I) : Equiv.Perm ℕ :=
    { toFun := fn i
      invFun := fn i
      left_inv := hinv i
      right_inv := hinv i }
  have hσ_t : ∀ i x, x ∈ t → σ i x = shift i x := fun i x hx => by
    have hxB : x < B := hT_lt x hx
    change fn i x = shift i x
    simp [fn, hxB, hx]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i x hx
    have hxB : x < B := hS_lt x hx
    have hxt : x ∉ t := Set.disjoint_left.mp hd hx
    change fn i x = x
    simp [fn, hxB, hxt]
  · intro i
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxt, rfl⟩
    have hzB : σ i x < B := hz.elim (hS_lt _) (hT_lt _)
    rw [hσ_t i x hxt] at hzB
    dsimp [shift] at hzB
    have := Nat.succ_pos (e i).val
    nlinarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxt, rfl⟩ ⟨y, hyt, heq⟩
    rw [hσ_t i x hxt, hσ_t j y hyt] at heq
    have hxB : x < B := hT_lt x hxt
    have hyB : y < B := hT_lt y hyt
    have hdiv_eq : (e i).val + 1 = (e j).val + 1 := by
      have h1 : (x + ((e i).val + 1) * B) / B = (e i).val + 1 := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hxB, zero_add]
      have h2 : (y + ((e j).val + 1) * B) / B = (e j).val + 1 := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hyB, zero_add]
      change (shift i x) / B = (e i).val + 1 at h1
      change (shift j y) / B = (e j).val + 1 at h2
      rw [← h1, ← heq, h2]
    exact hij (e.injective (Fin.ext (by omega)))
