module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarProfiles
import Mathlib.Tactic.FinCases

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

abbrev Fiber (p : A → Fin 2) (i : Fin 2) := {a : A // p a = i}

abbrev pool (p : A → Fin 2) (w : A → ℕ) (i : Fin 2) : Multiset ℕ :=
  (univ : Finset (Fiber p i)).val.map fun a => w a.val

theorem joined_iso (p : A → Fin 2) (q : B → Fin 2) (c d : Fin 2 → ℕ) (w : A → ℕ) (v : B → ℕ)
    (e : Fin 2 ≃ Fin 2) (hc : ∀ i, c i = d (e i)) (hp : ∀ i, pool p w i = pool q v (e i)) :
    Nonempty (joined p c w ≃g joined q d v) := by
  classical
  have exists_fiber (i : Fin 2) : ∃ f : Fiber p i ≃ Fiber q (e i), ∀ a, v (f a).val = w a.val :=
    exists_equiv_of_label_multiset_eq _ _ (hp i)
  let f (i : Fin 2) := (exists_fiber i).choose
  let j := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongr e f).trans (Equiv.sigmaFiberEquiv q))
  have hj (a : A) : q (j a) = e (p a) := (f (p a) ⟨a,rfl⟩).property
  have hw (a : A) : v (j a) = w a := (exists_fiber (p a)).choose_spec ⟨a,rfl⟩
  let top : (⊤ : SimpleGraph (Fin 2)) ≃g ⊤ := ⟨e, fun {_ _} => e.injective.ne_iff⟩
  let k : attachLeaves (⊤ : SimpleGraph (Fin 2)) p ≃g
      attachLeaves (⊤ : SimpleGraph (Fin 2)) q := by
    refine ⟨e.sumCongr j,?_⟩
    intro a b
    cases a <;> cases b <;> simp [attachLeaves, hj, e.injective.eq_iff]
  apply inflate_relabel k
  intro i
  cases i with
  | inl u => exact (hc u).symm
  | inr a => exact hw a

theorem aligned_profiles (c d : Fin 2 → ℕ) (M N : Fin 2 → Multiset ℕ)
    (hc : ({c 0,c 1} : Multiset ℕ) = {d 0,d 1})
    (hs : ∀ i, (c i = d i ∧ M i = N i) ∨ (M i = {d i} ∧ N i = {c i})) :
    ∃ e : Fin 2 ≃ Fin 2, (∀ i, c i = d (e i)) ∧ (∀ i, M i = N (e i)) := by
  classical
  have direct (h : ∀ i, c i = d i) : ∀ i, M i = N i := by
    intro i
    rcases hs i with hg | hg
    · exact hg.2
    · exact hg.1.trans ((congrArg (fun n : ℕ => ({n} : Multiset ℕ)) (h i).symm).trans hg.2.symm)
  rcases (pair_eq_iff _ _ _ _).mp hc with h | h
  · have eq (i : Fin 2) : c i = d i := by fin_cases i; exact h.1; exact h.2
    exact ⟨Equiv.refl _,eq,direct eq⟩
  · by_cases hd : c 0 = d 0
    · have eq (i : Fin 2) : c i = d i := by
        fin_cases i
        · exact hd
        · exact h.2.trans (hd.symm.trans h.1)
      exact ⟨Equiv.refl _,eq,direct eq⟩
    · have he : c 1 ≠ d 1 := fun he => hd (h.1.trans (he.symm.trans h.2))
      have hzero := (hs 0).resolve_left (fun h => hd h.1)
      have hone := (hs 1).resolve_left (fun h => he h.1)
      refine ⟨Equiv.swap 0 1,?_,?_⟩
      · intro i
        fin_cases i
        · simpa using h.1
        · simpa using h.2
      · intro i
        fin_cases i
        · simpa using hzero.1.trans ((congrArg (fun n : ℕ => ({n} : Multiset ℕ)) h.2.symm).trans hone.2.symm)
        · simpa using hone.1.trans ((congrArg (fun n : ℕ => ({n} : Multiset ℕ)) h.1.symm).trans hzero.2.symm)

theorem align_joined (p : A → Fin 2) (q : B → Fin 2) (c d : Fin 2 → ℕ) (w : A → ℕ) (v : B → ℕ)
    (hc : ({c 0,c 1} : Multiset ℕ) = {d 0,d 1})
    (hs : ∀ i, (c i = d i ∧ pool p w i = pool q v i) ∨
      (pool p w i = {d i} ∧ pool q v i = {c i})) :
    Nonempty (joined p c w ≃g joined q d v) := by
  obtain ⟨e,he,hp⟩ := aligned_profiles c d (pool p w) (pool q v) hc hs
  exact joined_iso p q c d w v e he hp

end
end DiameterSix.DoubleStar
end
end
