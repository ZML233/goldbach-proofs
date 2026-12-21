module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.SpinLeaves
import Mathlib.Logic.Equiv.Fintype

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph
open scoped BigOperators
noncomputable section

variable {U L K R : Type*} [Fintype U] [Fintype L] [Fintype K] [CommRing R]


abbrev weightedColoring (G : SimpleGraph U) (a : U → K → R) : R :=
  ∑ c : U → K, if ∀ u v, G.Adj u v → c u ≠ c v then ∏ v, a v (c v) else 0

theorem weighted_attach (G : SimpleGraph U) (p : L → U)
    (a : U → K → R) (b : L → K → R) :
    weightedColoring (attachLeaves G p) (Sum.elim a b) =
      weightedColoring G (fun u i => a u i * ∏ v ∈ univ.filter (fun v => p v = u),
        ∑ j ∈ univ.filter (fun j => j ≠ i), b v j) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow U L K
  let weight (c : U → K) (d : L → K) :=
    if (∀ u v, G.Adj u v → c u ≠ c v) ∧ (∀ v, d v ≠ c (p v)) then
      (∏ u, a u (c u)) * (∏ v, b v (d v)) else 0
  have restriction (f : U ⊕ L → K) :
      (∀ u v, (attachLeaves G p).Adj u v → f u ≠ f v) ↔
      (∀ u v, G.Adj u v → f (.inl u) ≠ f (.inl v)) ∧
        (∀ v, f (.inr v) ≠ f (.inl (p v))) := by
    refine ⟨fun h => ⟨fun u v huv => h (.inl u) (.inl v) huv,
      fun v => h (.inr v) (.inl (p v)) rfl⟩, ?_⟩
    rintro ⟨hc,hd⟩ (u|u) (v|v) hv
    · exact hc u v hv
    · change u = p v at hv
      subst u
      exact (hd v).symm
    · change v = p u at hv
      subst v
      exact hd u
    · exact hv.elim
  unfold weightedColoring
  calc
    _ = ∑ f : U ⊕ L → K, weight (e f).1 (e f).2 := by
      apply sum_congr
      · ext c; simp
      intro f _
      unfold weight
      have he : (∀ u v, (attachLeaves G p).Adj u v → f u ≠ f v) ↔
          (∀ u v, G.Adj u v → (e f).1 u ≠ (e f).1 v) ∧
            ∀ v, (e f).2 v ≠ (e f).1 (p v) := restriction f
      by_cases hf : ∀ u v, (attachLeaves G p).Adj u v → f u ≠ f v
      · rw [if_pos hf, if_pos (he.mp hf)]
        exact Fintype.prod_sum_type _
      · rw [if_neg hf, if_neg (fun h => hf (he.mpr h))]
    _ = ∑ c : U → K, ∑ d : L → K, weight c d := by
      calc
        _ = ∑ pair : (U → K) × (L → K), weight pair.1 pair.2 := by
          exact e.sum_comp (fun pair => weight pair.1 pair.2)
        _ = _ := Fintype.sum_prod_type (fun pair : (U → K) × (L → K) => weight pair.1 pair.2)
    _ = _ := by
      apply sum_congr rfl
      intro c _
      by_cases hc : ∀ u v, G.Adj u v → c u ≠ c v
      · rw [if_pos hc, prod_mul_distrib]
        have merge := Fintype.prod_sum (fun v j => if j ≠ c (p v) then b v j else 0)
        have hterm (d : L → K) :
            (∏ v, if d v ≠ c (p v) then b v (d v) else 0) =
              if ∀ v, d v ≠ c (p v) then ∏ v, b v (d v) else 0 := by
          by_cases hd : ∀ v, d v ≠ c (p v)
          · simp [hd]
          · rw [if_neg hd]
            push_neg at hd
            obtain ⟨v,hv⟩ := hd
            exact prod_eq_zero (mem_univ v) (by simp [hv])
        simp_rw [hterm] at merge
        have partition := prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := p)
          (fun _ _ => mem_univ _) (fun v => ∑ j ∈ univ.filter fun j => j ≠ c (p v), b v j)
        calc
          _ = (∏ u, a u (c u)) * (∑ d : L → K, if ∀ v, d v ≠ c (p v) then
              ∏ v, b v (d v) else 0) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro d _
            unfold weight
            by_cases hd : ∀ v, d v ≠ c (p v)
            · rw [if_pos ⟨hc,hd⟩, if_pos hd]
            · rw [if_neg (fun h => hd h.2), if_neg hd, mul_zero]
          _ = _ := by
            congr 1
            calc
              _ = ∏ v : L, ∑ j ∈ univ.filter (fun j => j ≠ c (p v)), b v j := by
                simpa only [sum_filter] using merge.symm
              _ = _ := by
                rw [← partition]
                apply prod_congr rfl
                intro u _
                apply prod_congr rfl
                intro v hv
                rw [(mem_filter.mp hv).2]
      · rw [if_neg hc]
        exact sum_eq_zero fun d _ => if_neg (fun h => hc h.1)

end
end DiameterSix
end
end
