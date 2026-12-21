import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactorSkew
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.MvPolynomial.Eval

open Matrix Finset MvPolynomial
open scoped BigOperators

namespace StarterCofactor

open GlynnPfaffDet GlynnPfaffMatching GlynnAntiDiagonal

variable {m : ℕ}

theorem map_pfMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w : Fin m → R) :
    f.mapMatrix (pfMinor w) = pfMinor (f ∘ w) := by
  ext i j
  change f (cyclic w i.succ j.succ) = cyclic (f ∘ w) i.succ j.succ
  simp only [cyclic_apply,map_sum,map_mul,map_sub,apply_ite,map_zero,map_one,Function.comp_apply]

theorem map_firstMoment {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w : Fin m → R) :
    f (firstMoment w) = firstMoment (f ∘ w) := by
  have ht : f (2 : R) = 2 := by
    simp only [← one_add_one_eq_two,map_add,map_one]
  simp [firstMoment,map_sum,Function.comp_apply,ht]

theorem map_pfaff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin (m*2)) (Fin (m*2)) R) :
    f (pfaff A) = pfaff (f.mapMatrix A) := by
  unfold pfaff
  rw [map_raw]
  rfl

theorem firstMoment_pathVars {R : Type*} [CommRing R] (hm : 0 < m) :
    firstMoment (pathVars m R) = 2 := by
  unfold firstMoment
  let j : Fin m := ⟨0,hm⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [j,pathVars,widthClass]
  · intro i _ hn
    have hi : i.val ≠ 0 := by
      intro hz
      exact hn (Fin.ext hz)
    simp [pathVars,hi]

abbrev StarterFp (m : ℕ) := ZMod (m*2+1)
abbrev StarterPoly (m : ℕ) := MvPolynomial (Fin m) (StarterFp m)

noncomputable def cofactorPf [Fact (m*2+1).Prime] : StarterPoly m :=
  pfaff (pfMinor MvPolynomial.X)

noncomputable def cofactorLinear [Fact (m*2+1).Prime] : StarterPoly m :=
  firstMoment MvPolynomial.X

theorem cofactorPf_square [Fact (m*2+1).Prime] :
    cofactorPf (m := m) ^ 2 = cofactorLinear (m := m) ^ (m*2) := by
  unfold cofactorPf cofactorLinear
  rw [pfaff_sq_eq_det _ (pfMinor_diag _) (pfMinor_skew _),pfMinor_det]

private theorem eval_pf [Fact (m*2+1).Prime] :
    MvPolynomial.eval (pathVars m (StarterFp m)) (cofactorPf (m := m)) = 1 := by
  unfold cofactorPf
  rw [map_pfaff,map_pfMinor]
  have he : (MvPolynomial.eval (pathVars m (StarterFp m)) ∘ MvPolynomial.X) =
      pathVars m (StarterFp m) := by funext i; simp
  rw [he,pathVars_pfaff]

private theorem eval_linear [Fact (m*2+1).Prime] :
    MvPolynomial.eval (pathVars m (StarterFp m)) (cofactorLinear (m := m)) = 2 := by
  unfold cofactorLinear
  rw [map_firstMoment]
  have he : (MvPolynomial.eval (pathVars m (StarterFp m)) ∘ MvPolynomial.X) =
      pathVars m (StarterFp m) := by funext i; simp
  rw [he,firstMoment_pathVars]
  have := (Fact.out : (m*2+1).Prime).two_le
  omega

theorem legendre_two [Fact (m*2+1).Prime] :
    (legendreSym (m*2+1) 2 : StarterFp m) = (2 : StarterFp m)^m := by
  rw [legendreSym.eq_pow,show (m*2+1)/2=m by omega]
  norm_num

/-- Jafari, Lemma 5.1: the precise Pfaffian sign by specializing to a path. -/
theorem cofactorPf_eq_legendre [Fact (m*2+1).Prime] :
    cofactorPf (m := m) =
      C (legendreSym (m*2+1) 2 : StarterFp m) * cofactorLinear (m := m)^m := by
  have hs : cofactorPf (m := m)^2 = (cofactorLinear (m := m)^m)^2 := by
    rw [← pow_mul,cofactorPf_square]
  let f := MvPolynomial.eval (pathVars m (StarterFp m))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · have h' := congrArg f h
    have ht : (1 : StarterFp m) = (2 : StarterFp m)^m := by
      simpa only [f,map_pow,eval_pf,eval_linear] using h'
    rw [h,legendre_two,← ht,map_one,one_mul]
  · have h' := congrArg f h
    have ht : (1 : StarterFp m) = -(2 : StarterFp m)^m := by
      simpa only [f,map_neg,map_pow,eval_pf,eval_linear] using h'
    have ht' : (2 : StarterFp m)^m = -1 :=
      by simpa only [neg_neg] using congrArg Neg.neg ht.symm
    rw [h,legendre_two,ht',map_neg,map_one,neg_one_mul]

theorem expansion_edgeWeight_legendre [Fact (m*2+1).Prime] :
    expansion (edgeWeight (R := StarterPoly m) MvPolynomial.X) =
      C (legendreSym (m*2+1) 2 : StarterFp m) * cofactorLinear (m := m)^m := by
  rw [← cofactorPf_eq_legendre]
  unfold cofactorPf
  rw [pfaff_eq_expansion _ (pfMinor_skew _)]
  congr 1
  funext e
  exact (pfMinor_upper _ e).symm


end StarterCofactor
