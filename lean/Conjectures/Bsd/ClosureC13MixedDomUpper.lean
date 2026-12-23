import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

theorem Conjectures.Bsd.ClosureC13MixedDomUpper : (∀ {m u : Finset ℕ} {T A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (ha : A ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T)
    (hb : B.Width (m ∪ u)) (h : A ≤ B), B ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T) := by
  intro m u T A B ha hb h
  refine ⟨hb, ?_⟩
  intro x hx hn
  exact lt_of_lt_of_le (ha.2 hx hn)
    (Conjectures.Bsd.SeedC03.HMat.quad_le (sub_le_sub h (le_refl T)) x)
