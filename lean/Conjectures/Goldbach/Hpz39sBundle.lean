import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz39sBundle : by
  classical
  exact
    ∀ (T : Finset ℕ) (H : Finset ℤ) (A : ℕ → Finset ℤ) (r k : ℕ),
      (∑ S ∈ H.powersetCard k,
        (T.filter (fun t => Disjoint S (A t))).card.choose r) =
      ∑ U ∈ T.powersetCard r, (H \ U.biUnion A).card.choose k := by
  classical
  intro T H A r k
  let P := H.powersetCard k
  let Q := T.powersetCard r
  let R := fun (S : Finset ℤ) (U : Finset ℕ) => ∀ t ∈ U, Disjoint S (A t)
  have hleft (S : Finset ℤ) :
      (T.filter (fun t => Disjoint S (A t))).card.choose r = (Q.filter (R S)).card := by
    rw [← Finset.card_powersetCard]
    congr 1
    ext U
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Q, R]
    constructor
    · rintro ⟨hsub,hcard⟩
      refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro t ht
        exact (Finset.mem_filter.mp (hsub ht)).1
      · intro t ht
        exact (Finset.mem_filter.mp (hsub ht)).2
    · rintro ⟨⟨hsub,hcard⟩,hd⟩
      refine ⟨?_, hcard⟩
      intro t ht
      exact Finset.mem_filter.mpr ⟨hsub ht, hd t ht⟩
  have hright (U : Finset ℕ) :
      (H \ U.biUnion A).card.choose k = (P.filter (fun S => R S U)).card := by
    rw [← Finset.card_powersetCard]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, P, R]
    constructor
    · rintro ⟨hsub,hcard⟩
      refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro x hx
        exact (Finset.mem_sdiff.mp (hsub hx)).1
      · intro t ht
        rw [Finset.disjoint_left]
        intro x hx hAx
        exact (Finset.mem_sdiff.mp (hsub hx)).2 (Finset.mem_biUnion.mpr ⟨t, ht, hAx⟩)
    · rintro ⟨⟨hsub,hcard⟩,hd⟩
      refine ⟨?_, hcard⟩
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hsub hx, ?_⟩
      intro hxU
      obtain ⟨t, ht, hAx⟩ := Finset.mem_biUnion.mp hxU
      exact (Finset.disjoint_left.mp (hd t ht)) hx hAx
  calc
    (∑ S ∈ H.powersetCard k, (T.filter (fun t => Disjoint S (A t))).card.choose r) =
        ∑ S ∈ P, ∑ U ∈ Q, if R S U then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [hleft S, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ U ∈ Q, ∑ S ∈ P, if R S U then 1 else 0 := Finset.sum_comm
    _ = ∑ U ∈ T.powersetCard r, (H \ U.biUnion A).card.choose k := by
      apply Finset.sum_congr rfl
      intro U _
      rw [hright U, Finset.card_eq_sum_ones, Finset.sum_filter]
