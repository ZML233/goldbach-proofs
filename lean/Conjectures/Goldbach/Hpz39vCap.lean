import Mathlib

theorem Conjectures.Goldbach.Hpz39vCap : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (s m : ℕ), 0 < m →
      ((P ×ˢ Q).filter (fun z => z.1 + z.2 = s)).card ≤
      ∑ r ∈ Finset.range m, min (P.filter (fun x => x % m = r)).card
        (Q.filter (fun y => y % m = (s % m + m - r) % m)).card) := by
  classical
  intro P Q t m hm
  let S := (P ×ˢ Q).filter (fun z => z.1 + z.2 = t)
  have map : (↑S : Set (ℕ × ℕ)).MapsTo (fun z => z.1 % m) (↑(Finset.range m) : Set ℕ) :=
    fun z _ => Finset.mem_range.mpr (Nat.mod_lt _ hm)
  rw [Finset.card_eq_sum_card_fiberwise map]
  refine Finset.sum_le_sum fun r _ => le_min ?_ ?_
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hz ⊢
      exact ⟨hz.1.1.1,hz.2⟩
    · rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ he
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at *
      omega
  · apply Finset.card_le_card_of_injOn Prod.snd
    · rintro ⟨x,y⟩ hz
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hz ⊢
      obtain ⟨⟨⟨_,hy⟩,he⟩,er⟩ := hz
      subst r
      refine ⟨hy, ?_⟩
      have h : x % m + (t % m + m - x % m) = t % m + m := by
        have := Nat.mod_lt x hm
        omega
      apply Nat.ModEq.add_left_cancel' (x % m)
      show (x % m + y) % m = (x % m + (t % m + m - x % m)) % m
      rw [h]
      simp [he]
    · rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ he
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at *
      omega
