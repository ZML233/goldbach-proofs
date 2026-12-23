import Mathlib

theorem Conjectures.ZeroErrorCodes.FractionalBound : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∀ (m k : ℕ) (S : Finset (Fin k → Fin m)), 3 ≤ m → Indep m k S → 2 ^ k * S.card ≤ m ^ k) := by
  classical
  intro near Indep m k S hm hS
  have close (s t : Fin m) (a b : Fin 2)
      (h : s.val + a.val ≡ t.val + b.val [MOD m]) : near m s t := by
    rcases lt_trichotomy a.val b.val with hlt | he | hgt
    · have ha : a.val = 0 := by omega
      have hb : b.val = 1 := by omega
      right; right
      simpa only [Nat.ModEq, ha, hb, Nat.add_zero, Nat.mod_eq_of_lt s.isLt] using h.symm
    · rw [he] at h
      exact Or.inl (Fin.ext ((Nat.ModEq.add_right_cancel' _ h).eq_of_lt_of_lt s.isLt t.isLt))
    · have ha : a.val = 1 := by omega
      have hb : b.val = 0 := by omega
      right; left
      simpa only [Nat.ModEq, ha, hb, Nat.add_zero, Nat.mod_eq_of_lt t.isLt] using h
  let f : (Fin k → Fin 2) × ↥S → (Fin k → Fin m) :=
    fun p i => ⟨((p.2.val i).val + (p.1 i).val) % m, Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hcoord (i : Fin k) : (x.val i).val + (a i).val ≡ (y.val i).val + (b i).val [MOD m] :=
      congrArg Fin.val (congrFun h i)
    have he : x = y := by
      apply Subtype.ext
      by_contra hne
      obtain ⟨i,hi⟩ := hS _ x.property _ y.property hne
      exact hi (close _ _ _ _ (hcoord i))
    subst y
    suffices a = b by rw [this]
    funext i
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ (hcoord i)).eq_of_lt_of_lt
      (by omega) (by omega))
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective f hf
