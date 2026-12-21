module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.WeightedColoring
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.LabeledCore
import Mathlib.Data.Fintype.Sigma

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

abbrev WeightedLeaves {U : Type*} (w : U → ℕ) := Σ u, Fin (w u)

abbrev inflate {U : Type*} (T : SimpleGraph U) (w : U → ℕ) :=
  attachLeaves T (Sigma.fst : WeightedLeaves w → U)

theorem inflate_count {U : Type*} [Fintype U] (w : U → ℕ) (u : U) :
    leafCount (Sigma.fst : WeightedLeaves w → U) u = w u := by
  classical
  unfold leafCount
  calc
    _ = (univ : Finset (Fin (w u))).card := by
      symm
      apply card_bij (fun i _ => (⟨u,i⟩ : WeightedLeaves w))
      · simp
      · intro i _ j _ hij
        cases hij
        rfl
      · rintro ⟨v,j⟩ hj
        obtain rfl : v = u := (mem_filter.mp hj).2
        exact ⟨j,mem_univ _,rfl⟩
    _ = _ := by simp

abbrev otherActivity {K R : Type*} [Fintype K] [CommRing R] (a : K → R) (i : K) : R :=
  ∑ j ∈ univ.filter (fun j => j ≠ i), a j

theorem chromatic_inflate {U K R : Type*} [Fintype U] [Fintype K] [CommRing R]
    (T : SimpleGraph U) (w : U → ℕ) (a : K → R) :
    chromaticEval (inflate T w) a =
      weightedColoring T (fun u i => a i * otherActivity a i ^ w u) := by
  classical
  have h := weighted_attach T (Sigma.fst : WeightedLeaves w → U) (fun _ => a) (fun _ => a)
  have hsum : Sum.elim (fun _ : U => a) (fun _ : WeightedLeaves w => a) = (fun _ => a) := by
    funext v
    cases v <;> rfl
  rw [hsum] at h
  change weightedColoring (inflate T w) (fun _ => a) = _
  rw [h]
  congr 1
  funext u i
  simp only [Finset.prod_const]
  change a i * otherActivity a i ^ leafCount (Sigma.fst : WeightedLeaves w → U) u = _
  rw [inflate_count]

end
end DiameterSix
end
end
