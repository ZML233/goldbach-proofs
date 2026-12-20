import Mathlib

theorem Conjectures.Goldbach.Hpn18vVoteLoss : (by
  classical
  exact
    ∀ (S M : Finset ℕ) (c : ℕ → ℕ → ℕ), (∀ m ∈ M, 0 < m) →
    let b := fun (m r : ℕ) => (S.filter (fun x => x % m = r)).card

    ∀ (w : ℕ → ℕ) (t : ℕ), 0 < t →
    let D := fun m => ∑ r ∈ Finset.range m, (b m r - c m r)
    let L := fun x : ℕ => ∑ m ∈ M.filter (fun m => c m (x % m) = 0), w m
    let A := S.filter (fun x => t ≤ L x)
    (∑ x ∈ S, L x) ≤ (∑ m ∈ M, w m * D m) ∧
      t * A.card ≤ ∑ m ∈ M, w m * min A.card (D m)) := by
  classical
  dsimp only
  intro S M c hM w t _ht
  set b := fun (m r : ℕ) => (S.filter (fun x => x % m = r)).card
  set D := fun m => ∑ r ∈ Finset.range m, (b m r - c m r)
  set L := fun x : ℕ => ∑ m ∈ M.filter (fun m => c m (x % m) = 0), w m
  set A := S.filter (fun x => t ≤ L x)
  have hswap : ∀ T : Finset ℕ,
      (∑ x ∈ T, L x) = ∑ m ∈ M, w m * (T.filter (fun x => c m (x % m) = 0)).card := by
    intro T
    have h1 : ∀ x ∈ T, L x = ∑ m ∈ M, if c m (x % m) = 0 then w m else 0 := fun x _ =>
      Finset.sum_filter (fun m => c m (x % m) = 0) w
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_le_D : ∀ m ∈ M, (S.filter (fun x => c m (x % m) = 0)).card ≤ D m := by
    intro m hm
    have hmpos : 0 < m := hM m hm
    have hfib : (S.filter (fun x => c m (x % m) = 0)).card =
        ∑ r ∈ (Finset.range m).filter (fun r => c m r = 0), b m r := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun x => x % m)
          (s := S.filter (fun x => c m (x % m) = 0))
          (t := (Finset.range m).filter (fun r => c m r = 0))
          (fun x hx => Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt x hmpos), (Finset.mem_filter.mp hx).2⟩)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hcr : c m r = 0 := (Finset.mem_filter.mp hr).2
      rw [← Finset.card_eq_sum_ones]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨⟨hxS, _⟩, hmod⟩; exact ⟨hxS, hmod⟩
      · intro ⟨hxS, hmod⟩; exact ⟨⟨hxS, hmod.symm ▸ hcr⟩, hmod⟩
    rw [hfib]
    calc (∑ r ∈ (Finset.range m).filter (fun r => c m r = 0), b m r)
      _ = ∑ r ∈ (Finset.range m).filter (fun r => c m r = 0), (b m r - c m r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [(Finset.mem_filter.mp hr).2, Nat.sub_zero]
      _ ≤ ∑ r ∈ Finset.range m, (b m r - c m r) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  constructor
  · rw [hswap S]
    exact Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left (w m) (hS_le_D m hm)
  · calc t * A.card
      _ = ∑ _x ∈ A, t := by simp [mul_comm]
      _ ≤ ∑ x ∈ A, L x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ = ∑ m ∈ M, w m * (A.filter (fun x => c m (x % m) = 0)).card := hswap A
      _ ≤ ∑ m ∈ M, w m * min A.card (D m) := by
          refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left (w m) (le_min ?_ ?_)
          · exact Finset.card_filter_le _ _
          · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
              (hS_le_D m hm)
