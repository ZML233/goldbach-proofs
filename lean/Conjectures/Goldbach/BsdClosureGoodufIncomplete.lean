import Mathlib

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/BSD/RADCOM/Hub/GoodUF.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

theorem Conjectures.Goldbach.BsdClosureGoodufIncomplete : (by classical exact ∀ {ι K : Type*} (U : Ultrafilter ι), (∀ (P : Finset K → Set ι), Antitone P → (∀ s, P s ∈ U) → ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))) → Infinite K → ∃ f : ι → ℕ, Filter.Tendsto f (U : Filter ι) Filter.atTop) := by
  classical
  intro ι K U good hi
  obtain ⟨r, hr, _⟩ := good (fun _ => Set.univ) (fun _ _ _ => Set.Subset.rfl)
    (fun _ => Filter.univ_mem)
  refine ⟨fun i => (r i).card, Filter.tendsto_atTop.mpr ?_⟩
  intro n
  let e : ℕ ↪ K := Infinite.natEmbedding K
  let s := (Finset.range n).map e
  have ha : ∀ᶠ i in U, ∀ k ∈ s, k ∈ r i :=
    (Filter.eventually_all_finset s).mpr (fun k _ => hr k)
  exact ha.mono fun i h => calc
    n = s.card := by simp [s]
    _ ≤ (r i).card := Finset.card_le_card (fun _ hk => h _ hk)
