import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

namespace Hpo18sLossChainAux

private lemma lift_step_exists (C V : Finset ℕ) (w : ℕ → ℕ) (b : ℕ)
    (hC_over : b < ∑ i ∈ C, w i)
    (hCV : C ⊆ V) (hwV : ∀ i ∈ V, w i ≤ b) :
    ∀ k : ℕ, ∃ a : ℕ → ℕ,
      (∀ i ∈ C, a i = 1) ∧
      (∀ i ∈ V, i ∉ C → k ≤ i → a i = 0) ∧
      (∀ S ⊆ V, (∑ i ∈ S, w i) ≤ b → (∑ i ∈ S, a i) ≤ C.card - 1) ∧
      (∀ j ∈ V, j ∉ C → j < k →
        ∃ S ⊆ V, j ∈ S ∧ (∑ i ∈ S, w i) ≤ b ∧
          (∀ i ∈ S, i ∈ C ∨ i ≤ j) ∧ (∑ i ∈ S, a i) = C.card - 1) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun i => if i ∈ C then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp [hi]
    · intro i _ hiC _; simp [hiC]
    · intro S _ hSb
      have hsum : (∑ i ∈ S, if i ∈ C then 1 else 0) = (S.filter (· ∈ C)).card := by
        rw [← Finset.sum_filter]
        simp
      rw [hsum]
      have hsub : S.filter (· ∈ C) ⊆ C := fun i hi => (Finset.mem_filter.mp hi).2
      have hne : S.filter (· ∈ C) ≠ C := by
        intro heq
        have hCS : C ⊆ S := by
          rw [← heq]
          exact Finset.filter_subset _ _
        have hle : ∑ i ∈ C, w i ≤ ∑ i ∈ S, w i :=
          Finset.sum_le_sum_of_subset hCS
        omega
      have hlt : (S.filter (· ∈ C)).card < C.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      omega
    · intro j _ _ hlt; omega
  | succ k ih =>
    rcases ih with ⟨a, haC, ha0, haok, hawit⟩
    by_cases hk : k ∈ V ∧ k ∉ C
    · rcases hk with ⟨hkV, hkC⟩
      let U : Finset ℕ := C ∪ V.filter (· < k)
      have hUV : U ⊆ V := Finset.union_subset hCV (Finset.filter_subset _ _)
      let Fk : Finset (Finset ℕ) := U.powerset.filter (fun S => (∑ i ∈ S, w i) + w k ≤ b)
      have hFk_ne : Fk.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
        simpa using hwV k hkV
      rcases Finset.exists_max_image Fk (fun S => ∑ i ∈ S, a i) hFk_ne with
        ⟨Smax, hSmax_mem, hSmax_max⟩
      let M : ℕ := ∑ i ∈ Smax, a i
      have hSmax_sub_U : Smax ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmax_mem).1
      have hSmax_sub_V : Smax ⊆ V := Finset.Subset.trans hSmax_sub_U hUV
      have hSmax_cost : (∑ i ∈ Smax, w i) + w k ≤ b := (Finset.mem_filter.mp hSmax_mem).2
      have hM_le : M ≤ C.card - 1 := haok Smax hSmax_sub_V (by omega)
      have hk_not_Smax : k ∉ Smax := by
        intro hmem
        rcases Finset.mem_union.mp (hSmax_sub_U hmem) with h1 | h2
        · exact hkC h1
        · have := (Finset.mem_filter.mp h2).2; omega
      let a' : ℕ → ℕ := fun i => if i = k then (C.card - 1) - M else a i
      refine ⟨a', ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hik : i ≠ k := fun h => hkC (h ▸ hi)
        simp only [a', hik, ↓reduceIte]
        exact haC i hi
      · intro i hiV hiC hle
        have hik : i ≠ k := by omega
        simp only [a', hik, ↓reduceIte]
        exact ha0 i hiV hiC (by omega)
      · intro S hSV hSb
        by_cases hkS : k ∈ S
        · have hsplit : ∑ i ∈ S, a' i = a' k + ∑ i ∈ S.erase k, a' i :=
            (Finset.add_sum_erase S a' hkS).symm
          have herase_eq : ∑ i ∈ S.erase k, a' i = ∑ i ∈ S.erase k, a i :=
            Finset.sum_congr rfl fun i hi => by
              have hik : i ≠ k := (Finset.mem_erase.mp hi).1
              simp [a', hik]
          let S'' : Finset ℕ := (S.erase k).filter (· ∈ U)
          have hS''_eq : ∑ i ∈ S.erase k, a i = ∑ i ∈ S'', a i := by
            rw [← Finset.sum_filter_add_sum_filter_not (S.erase k) (· ∈ U) a]
            have hzero : ∑ i ∈ (S.erase k).filter (fun x => ¬ x ∈ U), a i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              rcases Finset.mem_filter.mp hi with ⟨hiE, hiNotU⟩
              rcases Finset.mem_erase.mp hiE with ⟨hik, hiS⟩
              have hiV : i ∈ V := hSV hiS
              have hiC : i ∉ C := fun h => hiNotU (Finset.mem_union_left _ h)
              have hge : k ≤ i := by
                by_contra hlt
                push Not at hlt
                exact hiNotU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiV, hlt⟩))
              exact ha0 i hiV hiC hge
            rw [hzero, add_zero]
          have hS''_in_Fk : S'' ∈ Fk := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
            have hle1 : ∑ i ∈ S'', w i ≤ ∑ i ∈ S.erase k, w i :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            have hle2 : w k + ∑ i ∈ S.erase k, w i = ∑ i ∈ S, w i :=
              Finset.add_sum_erase S w hkS
            omega
          have hS''_le_M : ∑ i ∈ S'', a i ≤ M := hSmax_max S'' hS''_in_Fk
          rw [hsplit, herase_eq, hS''_eq]
          simp only [a', ↓reduceIte]
          omega
        · have heq : ∑ i ∈ S, a' i = ∑ i ∈ S, a i :=
            Finset.sum_congr rfl fun i hi => by
              have hik : i ≠ k := fun h => hkS (h ▸ hi)
              simp [a', hik]
          rw [heq]
          exact haok S hSV hSb
      · intro j hjV hjC hjk
        by_cases hjk_eq : j = k
        · subst hjk_eq
          refine ⟨insert j Smax, Finset.insert_subset hkV hSmax_sub_V,
            Finset.mem_insert_self j Smax, ?_, ?_, ?_⟩
          · rw [Finset.sum_insert hk_not_Smax]
            omega
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hiSmax
            · exact Or.inr le_rfl
            · rcases Finset.mem_union.mp (hSmax_sub_U hiSmax) with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (le_of_lt (Finset.mem_filter.mp h2).2)
          · rw [Finset.sum_insert hk_not_Smax]
            have heq : ∑ i ∈ Smax, a' i = ∑ i ∈ Smax, a i :=
              Finset.sum_congr rfl fun i hi => by
                have hik : i ≠ j := fun h => hk_not_Smax (h ▸ hi)
                simp [a', hik]
            rw [heq]
            simp only [a', ↓reduceIte]
            change (C.card - 1) - M + M = C.card - 1
            omega
        · rcases hawit j hjV hjC (by omega) with ⟨S, hSV, hjS, hScost, hSdom, hSsum⟩
          have hkNotS : k ∉ S := by
            intro hkS
            rcases hSdom k hkS with h1 | h2
            · exact hkC h1
            · omega
          refine ⟨S, hSV, hjS, hScost, hSdom, ?_⟩
          have heq : ∑ i ∈ S, a' i = ∑ i ∈ S, a i :=
            Finset.sum_congr rfl fun i hi => by
              have hik : i ≠ k := fun h => hkNotS (h ▸ hi)
              simp [a', hik]
          rw [heq, hSsum]
    · refine ⟨a, haC, ?_, haok, ?_⟩
      · intro i hiV hiC hle
        exact ha0 i hiV hiC (by omega)
      · intro j hjV hjC hjk
        have hne : j ≠ k := by
          intro h
          subst h
          exact hk ⟨hjV, hjC⟩
        exact hawit j hjV hjC (by omega)

end Hpo18sLossChainAux

open Hpo18sLossChainAux in
theorem Conjectures.Goldbach.Hpo18sLossChain : (by
  classical
  exact
    ∀ (C : Finset ℕ) (w : ℕ → ℕ) (b : ℕ),
      let cost := fun S : Finset ℕ => ∑ i ∈ S, w i
      b < cost C → (∀ i ∈ C, cost (C.erase i) ≤ b) →

      ∀ V : Finset ℕ, C ⊆ V → (∀ i ∈ V, w i ≤ b) →
      let ok := fun a : ℕ → ℕ => (∀ i ∈ C, a i = 1) ∧
        ∀ S ⊆ V, cost S ≤ b → (∑ i ∈ S, a i) ≤ C.card - 1
      ∃ a, ok a ∧
        (∀ j ∈ V, j ∉ C → ∃ S ⊆ V, j ∈ S ∧ cost S ≤ b ∧
          (∀ i ∈ S, i ∈ C ∨ i ≤ j) ∧ (∑ i ∈ S, a i) = C.card - 1) ∧
        ∀ d, ok d → ∀ j ∈ V, j ∉ C →
          (∀ i ∈ V, i < j → d i = a i) → d j ≤ a j) := by
  classical
  intro C w b cost hC_over _hC_min V hCV hwV ok
  let N : ℕ := V.sup id + 1
  rcases lift_step_exists C V w b hC_over hCV hwV N with ⟨a, haC, _ha0, haok, hawit⟩
  have hltN : ∀ j ∈ V, j < N := fun j hj => by
    have hle : j ≤ V.sup id := Finset.le_sup (f := id) hj
    omega
  have hwit' : ∀ j ∈ V, j ∉ C →
      ∃ S ⊆ V, j ∈ S ∧ cost S ≤ b ∧
        (∀ i ∈ S, i ∈ C ∨ i ≤ j) ∧ (∑ i ∈ S, a i) = C.card - 1 :=
    fun j hjV hjC => hawit j hjV hjC (hltN j hjV)
  refine ⟨a, ⟨haC, haok⟩, hwit', ?_⟩
  intro d hd j hjV hjC hagree
  rcases hwit' j hjV hjC with ⟨S, hSV, hjS, hScost, hSdom, hSsum⟩
  have hd_le : ∑ i ∈ S, d i ≤ C.card - 1 := hd.2 S hSV hScost
  have herase_eq : ∑ i ∈ S.erase j, d i = ∑ i ∈ S.erase j, a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_erase.mp hi with ⟨hij, hiS⟩
    rcases hSdom i hiS with hiC | hile
    · rw [hd.1 i hiC, haC i hiC]
    · exact hagree i (hSV hiS) (by omega)
  have hsplit_d : d j + ∑ i ∈ S.erase j, d i = ∑ i ∈ S, d i :=
    Finset.add_sum_erase S d hjS
  have hsplit_a : a j + ∑ i ∈ S.erase j, a i = ∑ i ∈ S, a i :=
    Finset.add_sum_erase S a hjS
  omega
