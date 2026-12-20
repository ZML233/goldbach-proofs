import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz48aDecoder : (by
  classical
  exact
    ∀ (X : Type) (S : Finset ℕ) (A : ℕ → Set X) (v c : ℕ → ℚ),
      (∀ i ∈ S, 0 ≤ c i) →
      ((∃ f : X → ℚ, ∀ i ∈ S, ∀ x ∈ A i, |f x - v i| ≤ c i) ↔
       (∀ i ∈ S, ∀ j ∈ S, (A i ∩ A j).Nonempty → |v i - v j| ≤ c i + c j))) := by
  classical
  intro X S A v c _hc
  constructor
  · rintro ⟨f, hf⟩ i hi j hj ⟨x, hxAi, hxAj⟩
    have hi_b := abs_le.mp (hf i hi x hxAi)
    have hj_b := abs_le.mp (hf j hj x hxAj)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hpair
    refine ⟨fun x =>
      if hne : (S.filter (fun i => x ∈ A i)).Nonempty then
        (S.filter (fun i => x ∈ A i)).sup' hne (fun i => v i - c i)
      else 0, ?_⟩
    intro i hiS x hxAi
    have hiF : i ∈ S.filter (fun j => x ∈ A j) := Finset.mem_filter.mpr ⟨hiS, hxAi⟩
    have hne : (S.filter (fun j => x ∈ A j)).Nonempty := ⟨i, hiF⟩
    simp only [hne, dite_true]
    have hlow : v i - c i ≤ (S.filter (fun j => x ∈ A j)).sup' hne (fun j => v j - c j) :=
      Finset.le_sup' (fun j => v j - c j) hiF
    have hhigh : (S.filter (fun j => x ∈ A j)).sup' hne (fun j => v j - c j) ≤ v i + c i := by
      refine Finset.sup'_le hne _ fun j hjF => ?_
      rcases Finset.mem_filter.mp hjF with ⟨hjS, hxAj⟩
      have hji := abs_le.mp (hpair j hjS i hiS ⟨x, hxAj, hxAi⟩)
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
