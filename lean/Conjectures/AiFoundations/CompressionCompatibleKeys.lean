import Mathlib

theorem Conjectures.AiFoundations.CompressionCompatibleKeys : (by
  classical
  exact
    ∀ n : ℕ, ∀ H : Finset (Fin n → Bool),
    ∀ key : (Fin n → Bool) → Finset (Fin n) → Finset (Fin n × Bool),
    ((∃ decode : Finset (Fin n × Bool) → Fin n → Bool,
      ∀ h ∈ H, ∀ S : Finset (Fin n), ∀ i ∈ S, decode (key h S) i = h i) ↔
    (∀ h ∈ H, ∀ g ∈ H, ∀ S T : Finset (Fin n), key h S = key g T →
      ∀ i ∈ S ∩ T, h i = g i))) := by
  classical
  intro n H key
  constructor
  · rintro ⟨D,hD⟩ h hh g hg S T e i hi
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hi
    rw [← hD h hh S i hs, ← hD g hg T i ht, e]
  · intro f
    refine ⟨fun K i => decide (∃ g ∈ H, ∃ T, key g T = K ∧ i ∈ T ∧ g i = true),?_⟩
    intro h hh S i hi
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨g,hg,T,e,ht,hv⟩
      exact (f h hh g hg S T e.symm i (Finset.mem_inter.mpr ⟨hi,ht⟩)).trans hv
    · intro he
      exact ⟨h,hh,S,rfl,hi,he⟩
