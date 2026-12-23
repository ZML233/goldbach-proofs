import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

theorem Conjectures.Bsd.ClosureC13MixedDomAdd : (∀ {m u : Finset ℕ} {T A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (ha : A ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T)
    (hb : B.Width (m ∪ u)) (h : 0 ≤ B), A + B ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T) := by
  intro m u T A B ha hb h
  have split (i j : ℕ) (nz : (A+B).mat i j ≠ 0) : A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! hn
    exact nz (by simp [hn.1, hn.2])
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j nz
    exact (split i j nz).elim (fun hi => ha.1.allowed.1 hi) (fun hi => hb.allowed.1 hi)
  · intro i j
    exact add_mem (ha.1.allowed.2 i j) (hb.allowed.2 i j)
  · intro i j nz
    exact (split i j nz).elim (fun hi => ha.1.on.1 hi) (fun hi => hb.on.1 hi)
  · intro i j nz
    exact (split i j nz).elim (fun hi => ha.1.on.2 hi) (fun hi => hb.on.2 hi)
  · intro x hr hn
    have hp := ha.2 hr hn
    have hh := Conjectures.Bsd.SeedC03.HMat.quad_nonneg h x
    simp only [Conjectures.Bsd.SeedC03.HMat.add_quad, Conjectures.Bsd.SeedC03.HMat.sub_quad] at hp ⊢
    linarith
