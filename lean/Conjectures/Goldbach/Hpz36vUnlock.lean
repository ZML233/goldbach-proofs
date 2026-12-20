import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

theorem Conjectures.Goldbach.Hpz36vUnlock : (by
  classical
  exact
    ∀ (Q H D : Finset ℕ) (A : ℕ → Finset ℕ) (k : ℕ),
      Disjoint Q H →
      (∀ X ⊆ Q, X.card ≤ k+1 → ¬ D ⊆ X.biUnion A) →
      (H.filter (fun q : ℕ => ∃ X ⊆ insert q Q, X.card ≤ k+1 ∧ D ⊆ X.biUnion A)) =
        (Q.powerset.filter (fun X => X.card ≤ k)).biUnion
          (fun Y => H.filter (fun q => D \ Y.biUnion A ⊆ A q))) := by
  classical
  intro Q H D A k _hQH hno
  ext q
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · rintro ⟨hqH, X, hXsub, hXcard, hDX⟩
    have hqX : q ∈ X := by
      by_contra hqnot
      have hXQ : X ⊆ Q := by
        intro x hx
        rcases Finset.mem_insert.mp (hXsub hx) with rfl | hxQ
        · exact False.elim (hqnot hx)
        · exact hxQ
      exact hno X hXQ hXcard hDX
    refine ⟨X.erase q, ⟨?_, ?_⟩, hqH, ?_⟩
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxX⟩
      rcases Finset.mem_insert.mp (hXsub hxX) with rfl | hxQ
      · exact False.elim (hxne rfl)
      · exact hxQ
    · rw [Finset.card_erase_of_mem hqX]
      omega
    · intro d hd
      rcases Finset.mem_sdiff.mp hd with ⟨hdD, hdnot⟩
      rcases Finset.mem_biUnion.mp (hDX hdD) with ⟨x, hxX, hdx⟩
      by_cases hxq : x = q
      · exact hxq ▸ hdx
      · exfalso
        exact hdnot (Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hxX⟩, hdx⟩)
  · rintro ⟨Y, ⟨hYQ, hYcard⟩, hqH, hDsub⟩
    refine ⟨hqH, insert q Y, Finset.insert_subset_insert q hYQ, ?_, ?_⟩
    · have hle := Finset.card_insert_le q Y
      omega
    · intro d hdD
      by_cases hdY : d ∈ Y.biUnion A
      · rcases Finset.mem_biUnion.mp hdY with ⟨y, hyY, hdy⟩
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_insert_of_mem hyY, hdy⟩
      · have hdq : d ∈ A q := hDsub (Finset.mem_sdiff.mpr ⟨hdD, hdY⟩)
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_self q Y, hdq⟩
