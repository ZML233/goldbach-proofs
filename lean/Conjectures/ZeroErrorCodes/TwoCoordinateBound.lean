import Mathlib

theorem Conjectures.ZeroErrorCodes.TwoCoordinateBound : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∀ (m : ℕ) (S : Finset (Fin 2 → Fin m)), 3 ≤ m → Indep m 2 S → 2 * S.card ≤ m * (m / 2)) := by
  classical
  intro near Indep m S hm hS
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
  let shift (x : Fin m) (a : Fin 2) : Fin m :=
    ⟨(x.val + a.val) % m, Nat.mod_lt _ (by omega)⟩
  have inj (x : Fin m) (a b : Fin 2) (h : shift x a = shift x b) : a = b := by
    have he : x.val + a.val ≡ x.val + b.val [MOD m] := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ he).eq_of_lt_of_lt (by omega) (by omega))
  let f : Fin 2 × ↥S → Fin m := fun p => shift (p.2.val 0) p.1
  let F (i : Fin m) := Finset.univ.filter (fun p => f p = i)
  have small (i : Fin m) : (F i).card ≤ m / 2 := by
    let g : ↥(F i) × Fin 2 → Fin m := fun p => shift (p.1.val.2.val 1) p.2
    have hg : Function.Injective g := by
      rintro ⟨⟨⟨a,x⟩,hx⟩,c⟩ ⟨⟨⟨b,y⟩,hy⟩,d⟩ h
      have h₀ : shift (x.val 0) a = shift (y.val 0) b :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      have h₁ : shift (x.val 1) c = shift (y.val 1) d := h
      have he : x = y := by
        apply Subtype.ext
        by_contra hn
        obtain ⟨j,hj⟩ := hS _ x.property _ y.property hn
        rcases show j = 0 ∨ j = 1 from by omega with h' | h' <;> subst j
        · exact hj (close _ _ a b (congrArg Fin.val h₀))
        · exact hj (close _ _ c d (congrArg Fin.val h₁))
      subst y
      have hab := inj _ _ _ h₀
      have hcd := inj _ _ _ h₁
      subst b; subst d
      rfl
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      using Fintype.card_le_of_injective g hg
  have maps : Set.MapsTo f ↑(Finset.univ : Finset (Fin 2 × ↥S))
      ↑(Finset.univ : Finset (Fin m)) := fun _ _ => Finset.mem_univ _
  calc
    2 * S.card = (Finset.univ : Finset (Fin 2 × ↥S)).card := by simp
    _ = ∑ i : Fin m, (F i).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _i : Fin m, m / 2 := Finset.sum_le_sum (fun i _ => small i)
    _ = m * (m / 2) := by simp
