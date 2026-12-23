import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadFrobUnique
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Weak.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace NumberField

namespace IntegralPatch

/-- Approximate compatible integral data at all embeddings over any finite set
    of rational primes, with a different positive tolerance at each embedding. -/
theorem simultaneous {K : Type*} [Field K] [NumberField K]
    (s : Finset Nat.Primes) (b : AbsoluteValue K ℝ → K)
    (hb : ∀ v : FinPlace K, v.1 ∈ s → v.av (b v.av) ≤ 1)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ y : 𝓞 K, ∀ v : FinPlace K, v.1 ∈ s → v.av ((y : K) - b v.av) < r v := by
  obtain ⟨y,h₁,h₂⟩ := weak_finite s (fun v : FinPlace K => b v.av)
    (fun _ _ _ _ h => congrArg b h) (fun v => min (r v) 1)
    (fun v => lt_min (hr v) zero_lt_one)
  have hy : IsIntegral ℤ y := by
    apply integral_of_fin
    intro p w
    let v : FinPlace K := ⟨p,w⟩
    by_cases h : v.1 ∈ s
    · have hsub : ‖w (y - b v.av)‖ ≤ 1 := (h₁ v h).le.trans (min_le_right _ _)
      have hval : ‖w (b v.av)‖ ≤ 1 := hb v h
      rw [map_sub] at hsub
      exact (sub_add_cancel (w y) (w (b v.av))) ▸
        (IsUltrametricDist.norm_add_le_max (w y - w (b v.av)) (w (b v.av))).trans
          (max_le hsub hval)
    · exact h₂ v h
  exact ⟨⟨y,hy⟩,fun v hv => lt_of_lt_of_le (h₁ v hv) (min_le_left _ _)⟩

end IntegralPatch


theorem Conjectures.Goldbach.BsdClosurePlaceWeakSingle : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} (v : Conjectures.Bsd.SeedPlace.FinEmb K p) (x : K), ‖v x‖ ≤ 1 → ∀ (r : Conjectures.Bsd.SeedPlace.FinEmb K p → ℝ), (∀ w, 0 < r w) → ∃ y : NumberField.RingOfIntegers K, (∀ w : Conjectures.Bsd.SeedPlace.FinEmb K p, (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, w⟩).abs = (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩).abs → ‖w y - w x‖ < r w) ∧ ∀ w : Conjectures.Bsd.SeedPlace.FinEmb K p, (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, w⟩).abs ≠ (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩).abs → ‖w y‖ < r w) := by
  classical
  intro K _ _ p v x hx r hr
  let b : AbsoluteValue K ℝ → K := fun a => if a = padAV v then x else 0
  let ρ : FinPlace K → ℝ := fun ⟨q,w⟩ => if e : q = p then r (e ▸ w) else 1
  have hρ : ∀ u, 0 < ρ u := by
    rintro ⟨q,w⟩
    dsimp [ρ]
    split
    · apply hr
    · exact zero_lt_one
  have hb : ∀ u : FinPlace K, u.1 ∈ ({p} : Finset Nat.Primes) → u.av (b u.av) ≤ 1 := by
    intro u _
    unfold b
    split
    · next e => rw [e]; exact hx
    · rw [map_zero]
      exact zero_le_one
  obtain ⟨y,hy⟩ := IntegralPatch.simultaneous {p} b hb ρ hρ
  have h (w : FinEmb K p) : ‖w y - w (b (padAV w))‖ < r w := by
    rw [← map_sub]
    exact (hy ⟨p,w⟩ (Finset.mem_singleton_self _)).trans_le
      (by simp [ρ])
  refine ⟨y,?_,?_⟩
  · intro w e
    simpa only [b, ite_eq_left (show padAV w = padAV v from e)] using h w
  · intro w e
    simpa only [b, ite_eq_right (show padAV w ≠ padAV v from e),map_zero,sub_zero] using h w
