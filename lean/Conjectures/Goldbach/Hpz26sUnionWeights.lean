import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz26sUnionWeights : (by
  classical
  exact
    ∀ (p q m : ℕ) (A : Fin m → Finset (Fin p)) (B : Fin m → Finset (Fin q)),
      let C := fun (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
        ∑ I : Finset (Fin m), if I.biUnion A = X ∧ I.biUnion B = Y
          then (-1 : ℚ)^I.card else 0
      ∀ (S : Finset (Fin p)) (T : Finset (Fin q)),
        (∑ X ∈ S.powerset, ∑ Y ∈ T.powerset, C X Y) =
          if ∀ i, ¬ (A i ⊆ S ∧ B i ⊆ T) then 1 else 0) := by
  classical
  intro p q m A B
  dsimp only
  intro S T
  let G : Finset (Fin m) :=
    Finset.univ.filter (fun i => A i ⊆ S ∧ B i ⊆ T)
  have hIG : ∀ I : Finset (Fin m),
      I ⊆ G ↔ I.biUnion A ⊆ S ∧ I.biUnion B ⊆ T := by
    intro I
    constructor
    · intro hI
      constructor
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact ((Finset.mem_filter.mp (hI hi)).2).1 hxi
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact ((Finset.mem_filter.mp (hI hi)).2).2 hxi
    · intro h i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hAi : A i ⊆ I.biUnion A :=
        Finset.subset_biUnion_of_mem (s := I) (u := A) hi
      have hBi : B i ⊆ I.biUnion B :=
        Finset.subset_biUnion_of_mem (s := I) (u := B) hi
      exact ⟨fun x hx => h.1 (hAi hx), fun x hx => h.2 (hBi hx)⟩
  have hsumI : ∀ I : Finset (Fin m),
      (∑ X ∈ S.powerset, ∑ Y ∈ T.powerset,
        (if I.biUnion A = X ∧ I.biUnion B = Y
          then (-1 : ℚ)^I.card else 0)) =
        if I ⊆ G then (-1 : ℚ)^I.card else 0 := by
    intro I
    by_cases hsub : I ⊆ G
    · have hAB := (hIG I).mp hsub
      have hUA : I.biUnion A ∈ S.powerset :=
        Finset.mem_powerset.mpr hAB.1
      have hUB : I.biUnion B ∈ T.powerset :=
        Finset.mem_powerset.mpr hAB.2
      rw [if_pos hsub]
      calc
        (∑ X ∈ S.powerset, ∑ Y ∈ T.powerset,
          (if I.biUnion A = X ∧ I.biUnion B = Y
            then (-1 : ℚ)^I.card else 0))
            = ∑ X ∈ S.powerset,
                (if X = I.biUnion A then (-1 : ℚ)^I.card else 0) := by
              apply Finset.sum_congr rfl
              intro X hX
              by_cases hXeq : X = I.biUnion A
              · subst X
                have hinner :
                    (∑ Y ∈ T.powerset,
                      (if I.biUnion A = I.biUnion A ∧
                        I.biUnion B = Y
                        then (-1 : ℚ)^I.card else 0)) =
                      (-1 : ℚ)^I.card := by
                  simp only [true_and]
                  rw [Finset.sum_ite_eq]
                  simp [hUB]
                rw [if_pos rfl]
                exact hinner
              · have hUAX : I.biUnion A ≠ X := fun h => hXeq h.symm
                rw [if_neg hXeq]
                apply Finset.sum_eq_zero
                intro Y hY
                simp [hUAX]
        _ = (-1 : ℚ)^I.card := by
              rw [Finset.sum_ite_eq']
              simp [hUA]
    · have hnot : ¬ (I.biUnion A ⊆ S ∧ I.biUnion B ⊆ T) := by
        intro h
        exact hsub ((hIG I).mpr h)
      rw [if_neg hsub]
      apply Finset.sum_eq_zero
      intro X hX
      apply Finset.sum_eq_zero
      intro Y hY
      rcases not_and_or.mp hnot with hA | hB
      · have hXne : X ≠ I.biUnion A := by
          intro h
          apply hA
          rw [← h]
          exact Finset.mem_powerset.mp hX
        have hUAX : I.biUnion A ≠ X := fun h => hXne h.symm
        simp [hUAX]
      · have hYne : Y ≠ I.biUnion B := by
          intro h
          apply hB
          rw [← h]
          exact Finset.mem_powerset.mp hY
        have hVBY : I.biUnion B ≠ Y := fun h => hYne h.symm
        simp [hVBY]
  have hswap :
      (∑ X ∈ S.powerset, ∑ Y ∈ T.powerset,
        ∑ I : Finset (Fin m),
          (if I.biUnion A = X ∧ I.biUnion B = Y
            then (-1 : ℚ)^I.card else 0)) =
      ∑ I : Finset (Fin m), ∑ X ∈ S.powerset, ∑ Y ∈ T.powerset,
        (if I.biUnion A = X ∧ I.biUnion B = Y
          then (-1 : ℚ)^I.card else 0) := by
    calc
      (∑ X ∈ S.powerset, ∑ Y ∈ T.powerset,
        ∑ I : Finset (Fin m),
          (if I.biUnion A = X ∧ I.biUnion B = Y
            then (-1 : ℚ)^I.card else 0)) =
          ∑ X ∈ S.powerset, ∑ I : Finset (Fin m), ∑ Y ∈ T.powerset,
            (if I.biUnion A = X ∧ I.biUnion B = Y
              then (-1 : ℚ)^I.card else 0) := by
        apply Finset.sum_congr rfl
        intro X hX
        exact Finset.sum_comm
      _ = ∑ I : Finset (Fin m), ∑ X ∈ S.powerset, ∑ Y ∈ T.powerset,
            (if I.biUnion A = X ∧ I.biUnion B = Y
              then (-1 : ℚ)^I.card else 0) := by
        rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [hsumI]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter
      (fun I : Finset (Fin m) => I ⊆ G) = G.powerset := by
    ext I
    simp [Finset.mem_powerset]
  rw [hset]
  have hpow :
      (∑ I ∈ G.powerset, (-1 : ℚ)^I.card) =
        if G = ∅ then 1 else 0 := by
    calc
      (∑ I ∈ G.powerset, (-1 : ℚ)^I.card) =
          ((∑ I ∈ G.powerset, (-1 : ℤ)^I.card : ℤ) : ℚ) := by
        simp only [Int.cast_sum, Int.cast_pow]
        norm_num
      _ = ((if G = ∅ then (1 : ℤ) else 0 : ℤ) : ℚ) := by
        rw [Finset.sum_powerset_neg_one_pow_card]
      _ = if G = ∅ then 1 else 0 := by
        by_cases h : G = ∅ <;> simp [h]
  rw [hpow]
  have hG : G = ∅ ↔ ∀ i, ¬ (A i ⊆ S ∧ B i ⊆ T) := by
    simp [G]
  by_cases h : G = ∅
  · have hp : ∀ i, ¬ (A i ⊆ S ∧ B i ⊆ T) := hG.mp h
    simp [h, hp]
  · have hp : ¬ ∀ i, ¬ (A i ⊆ S ∧ B i ⊆ T) := fun hp => h (hG.mpr hp)
    have hex : ∃ i, A i ⊆ S ∧ B i ⊆ T := by
      by_contra hno
      exact hp (fun i hi => hno ⟨i, hi⟩)
    simp [h, hex]
