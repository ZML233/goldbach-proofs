module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarColor
import Mathlib.Algebra.BigOperators.Fin

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph
noncomputable section
variable {A B K R : Type*} [Fintype A] [Fintype B] [Fintype K] [CommRing R]

abbrev diagonalColoring (c : Fin 2 → ℕ) (w : A → ℕ) (a : K → R) : R :=
  ∑ i, (a i)^2 * otherActivity a i ^ (c 0 + c 1) * ∏ t, armActivity a (w t) i

theorem color_product (p : A → Fin 2) (c : Fin 2 → ℕ) (w : A → ℕ) (a : K → R) :
    chromaticEval (side p c w 0) a * chromaticEval (side p c w 1) a =
      chromaticEval (joined p c w) a + diagonalColoring c w a := by
  classical
  rw [side_color, side_color, joined_color, diagonalColoring, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  have diag : sideActivity p c w a 0 i * sideActivity p c w a 1 i =
      (a i)^2 * otherActivity a i ^ (c 0 + c 1) * ∏ t, armActivity a (w t) i := by
    have hp := prod_fiberwise_of_maps_to
      (s := (univ : Finset A)) (t := (univ : Finset (Fin 2))) (g := p)
      (fun _ _ => mem_univ _) (fun t => armActivity a (w t) i)
    rw [Fin.prod_univ_two] at hp
    unfold sideActivity
    rw [← hp, pow_add, pow_two]
    ac_rfl
  rw [← diag]
  let term (j : K) := sideActivity p c w a 0 i * sideActivity p c w a 1 j
  have hdiag : (∑ j : K, if i = j then term j else 0) = term i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  change (∑ j, term j) = (∑ j, if i ≠ j then term j else 0) + term i
  rw [← hdiag, ← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  change term j = (if i ≠ j then term j else 0) + (if i = j then term j else 0)
  by_cases h : i = j <;> simp [h]

theorem diagonal_eq (c : Fin 2 → ℕ) (d : Fin 2 → ℕ) (w : A → ℕ) (u : B → ℕ)
    (hc : c 0 + c 1 = d 0 + d 1) (hw : univ.val.map w = univ.val.map u) (a : K → R) :
    diagonalColoring c w a = diagonalColoring d u a := by
  classical
  unfold diagonalColoring
  rw [hc]
  apply sum_congr rfl
  intro i _
  have hh := congrArg (fun s : Multiset ℕ => (s.map (fun v => armActivity a v i)).prod) hw
  simpa only [Multiset.map_map, Finset.prod_eq_multiset_prod, Function.comp_def] using
    congrArg (fun k => a i ^ 2 * otherActivity a i ^ (d 0 + d 1) * k) hh

end
end DiameterSix.DoubleStar
end
end
