import Mathlib

theorem Conjectures.Goldbach.Hpz57vSlack : (by
  classical
  exact
    ∀ (W : Finset ℕ) (f : ℕ → ℕ) (q : ℕ),
      let U := W.image f
      let k := fun y => (W.filter (fun x => f x = y)).card
      (∀ y ∈ U, k y ≤ q) →
      ((W.product W).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card +
        (∑ y ∈ U, (q - k y) * (k y - 1)) = q * (W.card - U.card)) := by
  classical
  intro W f q U k hq
  have hm : ∀ x ∈ W, f x ∈ U := fun x hx => Finset.mem_image_of_mem f hx
  have hk : ∀ y ∈ U, 1 ≤ k y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hs : (∑ y ∈ U, k y) = W.card := by
    simpa [k] using Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  have he : (∑ y ∈ U, (k y - 1)) = W.card - U.card := by
    rw [Finset.sum_tsub_distrib U hk, hs]
    simp
  -- Each first coordinate can pair with every other member of its fiber.
  rw [show W.product W = W ×ˢ W from rfl, Finset.card_filter, Finset.sum_product]
  have row (x : ℕ) (hx : x ∈ W) :
      (∑ z ∈ W, if x ≠ z ∧ f x = f z then 1 else 0 : ℕ) = k (f x) - 1 := by
    have h : W.filter (fun z => x ≠ z ∧ f x = f z) =
        (W.filter (fun z => f z = f x)).erase x := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase]
      grind
    rw [← Finset.card_filter, h]
    exact Finset.card_erase_of_mem (s := W.filter (fun z => f z = f x)) (a := x)
      (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  rw [Finset.sum_congr rfl row, ← Finset.sum_fiberwise_of_maps_to hm (fun x => k (f x) - 1),
    ← Finset.sum_add_distrib, ← he, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y hy
  have e : (∑ x ∈ W.filter (fun z => f z = y), (k (f x) - 1)) = k y * (k y - 1) := by
    calc
      _ = ∑ _x ∈ W.filter (fun z => f z = y), (k y - 1) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by simp [k]
  rw [e, ← Nat.add_mul, Nat.add_sub_of_le (hq y hy)]
