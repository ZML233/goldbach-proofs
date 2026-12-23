import Mathlib.Computability.Partrec

theorem Conjectures.CenterManuscripts.FieldRankStabilisation : (by
  classical
  exact ∀ (r : ℕ → ℕ) (lo hi : ℕ × ℕ → ℕ), Computable lo → Computable hi → (∀ x t, lo (x,t) ≤ r x ∧ r x ≤ hi (x,t)) → (∀ x, ∃ s, ∀ t ≥ s, lo (x,t) = r x) → (∀ x, ∃ s, ∀ t ≥ s, hi (x,t) = r x) → Computable r) := by
  intro r lo hi hlo hhi bounds stableLo stableHi
  let check : ℕ × ℕ → Option ℕ := fun p => if p.1 = p.2 then some p.1 else none
  have hcheck : Primrec check :=
    Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
      (Primrec.option_some.comp Primrec.fst) (Primrec.const none)
  let search := fun x t => check (lo (x,t), hi (x,t))
  have hs : Computable₂ search := hcheck.to_comp.comp (hlo.pair hhi)
  apply (Partrec.rfindOpt hs).of_eq_tot
  intro x
  obtain ⟨i, li⟩ := stableLo x
  obtain ⟨j, uj⟩ := stableHi x
  have hd : (Nat.rfindOpt (search x)).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨max i j, r x, ?_⟩
    simp [search, check, li _ (le_max_left i j), uj _ (le_max_right i j)]
  refine ⟨hd, ?_⟩
  obtain ⟨t, ht⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
  have h := bounds x t
  by_cases e : lo (x,t) = hi (x,t)
  · have eq : lo (x,t) = r x := le_antisymm h.1 (e.symm ▸ h.2)
    simp [search, check, e] at ht
    exact ht.symm.trans (e.symm.trans eq)
  · simp [search, check, e] at ht
