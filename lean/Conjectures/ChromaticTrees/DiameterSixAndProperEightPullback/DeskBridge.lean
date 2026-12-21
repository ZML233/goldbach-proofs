module

public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Steiner

section

public section
noncomputable section
open Classical Finset MvPolynomial
namespace DiameterSix.Graph

theorem moment_surjective {F : Type*} [Field F] {n : ℕ}
    (nodes : Fin n → F) (injective : Function.Injective nodes) :
    Function.Surjective (fun (v : Fin n → F) (j : Fin n) => ∑ i, v i * (nodes i) ^ j.val) := by
  have hunit := (Matrix.vandermonde nodes).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr injective))
  exact Matrix.vecMul_surjective_iff_isUnit.mpr hunit

private theorem zero_of_nat_grid {N : ℕ} (p : MvPolynomial (Fin N) ℚ)
    (h : ∀ v : Fin N → ℕ, eval (fun i => (v i : ℚ)) p = 0) : p = 0 := by
  classical
  let S := Set.range (fun n : ℕ => (n : ℚ))
  apply MvPolynomial.funext_set (fun _ => S)
    (fun _ => Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ)))
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have he : (fun i => (a i : ℚ)) = x := funext ha
  rw [← he, h a, map_zero]


theorem powerSums_separate (p : MvPolynomial ℕ ℚ)
    (h : ∀ (K : Type) [Fintype K] (x : K → ℚ), eval (fun j => ∑ a, x a ^ j) p = 0) :
    p = 0 := by
  classical
  let N := p.vars.sup id + 1
  have cover : ↑p.vars ⊆ Set.range ((↑) : Fin N → ℕ) := by
    intro i hi
    exact ⟨⟨i, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩, rfl⟩
  obtain ⟨q, hq⟩ :=
    exists_rename_eq_of_vars_subset_range p ((↑) : Fin N → ℕ) Fin.val_injective cover
  let b := fun i : Fin N => (i.val : ℚ)
  let moment := fun (v : Fin N → ℚ) (j : Fin N) => ∑ i, v i * (b i)^j.val
  have hnat (v : Fin N → ℕ) : eval (moment (fun i => (v i : ℚ))) q = 0 := by
    let K := (i : Fin N) × Fin (v i)
    let x := fun a : K => b a.1
    have hz := h K x
    rw [← hq, eval_rename] at hz
    have heq : (fun j : ℕ => ∑ a : K, x a ^ j) ∘ ((↑) : Fin N → ℕ) =
        moment (fun i => (v i : ℚ)) := by
      funext j
      simp [Function.comp_def, K, x, Fintype.sum_sigma, moment, nsmul_eq_mul]
    rwa [heq] at hz
  let L := fun j : Fin N => ∑ i : Fin N,
    (X i : MvPolynomial (Fin N) ℚ) * C ((b i)^j.val)
  let Q := eval₂ C L q
  have transform (v : Fin N → ℚ) : eval v Q = eval (moment v) q := by
    change eval v (eval₂ C L q) = _
    rw [← eval_assoc]
    have hv : (eval v) ∘ L = moment v := by
      funext j
      simp [Function.comp_def, L, moment]
    rw [hv]
  have hQ : Q = 0 := zero_of_nat_grid Q (fun v => (transform _).trans (hnat v))
  have hb : Function.Injective b := fun _ _ hi => Fin.ext (Nat.cast_injective hi)
  have sur : Function.Surjective moment := moment_surjective b hb
  have hq0 : q = 0 := by
    apply zero_of_nat_grid
    intro v
    obtain ⟨w, hw⟩ := sur (fun i => (v i : ℚ))
    rw [← hw, ← transform, hQ, map_zero]
  rw [← hq, hq0, map_zero]

end DiameterSix.Graph
end
end
end

section

public section
noncomputable section
open Classical Finset MvPolynomial

namespace DiameterSix.Graph

open SimpleGraph
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}


abbrev OrdinaryCSFEq (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ n : ℕ, chromaticEval G (X : Fin n → MvPolynomial (Fin n) ℚ) =
    chromaticEval H (X : Fin n → MvPolynomial (Fin n) ℚ)

private theorem map_chromaticEval {K A B : Type*} [Fintype K] [CommRing A] [CommRing B]
    (T : SimpleGraph V) (f : A →+* B) (x : K → A) :
    f (chromaticEval T x) = chromaticEval T (fun i => f (x i)) := by
  classical
  unfold chromaticEval
  rw [map_sum]
  apply sum_congr rfl
  intro c _
  by_cases hp : ∀ u v, T.Adj u v → c u ≠ c v
  · rw [if_pos hp, if_pos hp, map_prod]
  · rw [if_neg hp, if_neg hp, map_zero]


theorem csfInPowerSums_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) :
    csfInPowerSums G = csfInPowerSums H := by
  classical
  have rat (n : ℕ) (y : Fin n → ℚ) : chromaticEval G y = chromaticEval H y := by
    have hh := congrArg (eval y) (h n)
    simp only [map_chromaticEval, eval_X] at hh
    exact hh
  let co : ℤ →+* ℚ := Int.castRingHom ℚ
  let F := MvPolynomial.map co (csfInPowerSums G - csfInPowerSums H)
  have hF : F = 0 := by
    apply powerSums_separate
    intro K _ x
    let e := Fintype.equivFin K
    let y := fun i => x (e.symm i)
    have hv := rat (Fintype.card K) y
    rw [chromaticEval_eq_eval_csfInPowerSums hG, chromaticEval_eq_eval_csfInPowerSums hH] at hv
    have he : (fun n : ℕ => ∑ i, y i ^ n) = (fun n => ∑ i : K, x i ^ n) := by
      funext n
      exact e.symm.sum_comp (fun i => x i ^ n)
    rw [he] at hv
    change eval _ (MvPolynomial.map co _) = 0
    rw [eval_map]
    change eval₂Hom co _ (csfInPowerSums G - csfInPowerSums H) = 0
    rw [map_sub, sub_eq_zero]
    exact hv
  apply sub_eq_zero.mp
  apply (MvPolynomial.map_injective co (Int.cast_injective))
  simpa only [map_zero] using hF


theorem ordinaryCSFEq_iff_csfInPowerSums_eq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) :
    OrdinaryCSFEq G H ↔ csfInPowerSums G = csfInPowerSums H := by
  refine ⟨csfInPowerSums_eq_of_ordinaryCSFEq hG hH, ?_⟩
  intro h n
  rw [chromaticEval_eq_eval_csfInPowerSums hG, chromaticEval_eq_eval_csfInPowerSums hH, h]

theorem signedPowerCoeff_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) (p : Multiset ℕ) :
    signedPowerCoeff G p = signedPowerCoeff H p := by
  have eqn := csfInPowerSums_eq_of_ordinaryCSFEq hG hH h
  simpa only [coeff_csfInPowerSums] using congrArg (DiameterSix.Graph.powerCoeff (Multiset.toFinsupp p)) eqn


theorem diam_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) : G.diam = H.diam :=
  diam_eq_of_csfInPowerSums_eq hG hH (csfInPowerSums_eq_of_ordinaryCSFEq hG hH h)


theorem steinerCount_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) {j : ℕ} (hj : 0 < j) (d : ℕ) :
    steinerCount hG j d = steinerCount hH j d :=
  steinerCount_eq_of_csfInPowerSums_eq hG hH (csfInPowerSums_eq_of_ordinaryCSFEq hG hH h) hj d

end DiameterSix.Graph
end
end
end

section

public section

namespace DiameterSix.DeskBridge

open Finset MvPolynomial

noncomputable abbrev chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) :
    MvPolynomial (Fin k) ℤ := by
  classical
  exact ∑ c : (Fin n → Fin k),
    if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, X (c v) else 0

theorem cast_chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (chromSymPoly T k) =
      Graph.chromaticEval T (X : Fin k → MvPolynomial (Fin k) ℚ) := by
  classical
  simp only [chromSymPoly, Graph.chromaticEval, map_sum, apply_ite, map_prod,
    MvPolynomial.map_X, map_zero]
  congr 1
  · exact congrArg (@Finset.univ (Fin n → Fin k)) (Subsingleton.elim _ _)
  · funext c
    by_cases h : ∀ u v, T.Adj u v → c u ≠ c v <;> simp [h]

theorem ordinary_iff {n m : ℕ} (T : SimpleGraph (Fin n)) (U : SimpleGraph (Fin m)) :
    (∀ k : ℕ, chromSymPoly T k = chromSymPoly U k) ↔ Graph.OrdinaryCSFEq T U := by
  constructor
  · intro h k
    rw [← cast_chromSymPoly, ← cast_chromSymPoly, h k]
  · intro h k
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [cast_chromSymPoly, cast_chromSymPoly]
    exact h k

end DiameterSix.DeskBridge
end
end
