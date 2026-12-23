import Mathlib

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/BSD/RADCOM/Hub/GoodUF.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
open Filter
namespace DiagonalChoice

/-- Finite satisfiability on the base filter suffices for diagonal selection. -/
theorem select {ι K J : Type*} [Nonempty J] (U : Filter ι)
    (good : ∀ P : Finset K → Set ι, Antitone P → (∀ s, P s ∈ U) →
      ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i)))
    (R : K → J → ι → Prop)
    (fin : ∀ s : Finset K, ∀ᶠ i in U, ∃ j, ∀ k ∈ s, R k j i) :
    ∃ f : ι → J, ∀ k, ∀ᶠ i in U, R k (f i) i := by
  classical
  let P : Finset K → Set ι := fun s => {i | ∃ j, ∀ k ∈ s, R k j i}
  have hm : Antitone P := by
    intro s t h i hi
    obtain ⟨j,hj⟩ := hi
    exact ⟨j, fun k hk => hj k (h hk)⟩
  obtain ⟨r, hr, hP⟩ := good P hm fin
  have ht : ∀ i, ∃ j, i ∈ P (r i) → ∀ k ∈ r i, R k j i := by
    intro i
    by_cases h : i ∈ P (r i)
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary J,fun e => (h e).elim⟩
  choose f hf using ht
  exact ⟨f, fun k => ((hr k).and hP).mono (fun i h => hf i h.2 k h.1)⟩

end DiagonalChoice

theorem Conjectures.Goldbach.BsdClosureGoodufDiag : (by classical exact ∀ {ι K J α : Type*} (U : Ultrafilter ι) (V : Ultrafilter J), (∀ (P : Finset K → Set ι), Antitone P → (∀ s, P s ∈ U) → ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))) → ∀ (R : K → J → ι → Prop), (∀ k, ∀ᶠ j in V, ∀ᶠ i in U, R k j i) → ∃ f : ι → J, ∀ k, ∀ᶠ i in U, R k (f i) i) := by
  intro ι K J α U V good R repeated
  letI : Nonempty J := (show Filter.NeBot (V : Filter J) from inferInstance).nonempty
  apply DiagonalChoice.select (U : Filter ι) good R
  intro s
  have h : ∀ᶠ j in V, ∀ k ∈ s, ∀ᶠ i in U, R k j i :=
    (Filter.eventually_all_finset s).mpr (fun k _ => repeated k)
  obtain ⟨j,hj⟩ := h.exists
  exact ((Filter.eventually_all_finset s).mpr hj).mono (fun i hi => ⟨j,hi⟩)
