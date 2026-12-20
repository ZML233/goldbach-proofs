import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassD
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual

/- GrDHorizontalIff -/
section
/-!
# Horizontal and rank filtrations in affine and exterior coordinates
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

namespace Family
variable (A : Family n K N)

private theorem noMissing_iff (i : Fin n) (v : Sheet 2 (Fin n)) :
    (∀ U, i ∉ U → v U = 0) ↔ wedge 2 i v = 0 := by
  constructor
  · intro h
    funext U
    simp [wedge_def,h _ (notMem_erase _ _)]
  · intro h U hi
    have he := congrFun h (insert i U)
    rw [wedge_def,ite_eq_left (mem_insert_self ..),erase_insert hi] at he
    exact (mul_eq_zero.mp he).resolve_left (by simp [sgn])

private theorem assemble_zero_iff (s : A.FaceT) (v : Sheet 2 (Fin n)) :
    TgfqtLongProof.Polar.assemble (A.chart s).a v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [← dual_word _ _ (A.chart s).dual v,h,map_zero]
  · exact fun h => by rw [h,map_zero]

private theorem component_coeff (x : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N)
    (u : Index (Var n)) (U : Finset (Fin n)) :
    (A.component U x (s,a)).coeff (expn u) =
     TgfqtLongProof.Polar.assemble (A.chart s).a
       (fun T => (x (s,a,T)).coeff (expn u)) U :=
  Fibre.pair (TgfqtLongProof.Polar.assemble (A.chart s).a) (lcoeff ℂ_[2] (expn u))
    (fun T => x (s,a,T)) U

private theorem component_missing (x : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N)
    (i : Fin n) (hi : s.val.card ≤ i.val) :
    (∀ U, i ∉ U → A.component U x (s,a) = 0) ↔ (∀ T, i ∉ T → x (s,a,T) = 0) := by
  have hc (u : Index (Var n)) :
      (∀ U, i ∉ U → (A.component U x (s,a)).coeff (expn u) = 0) ↔
      (∀ T, i ∉ T → (x (s,a,T)).coeff (expn u) = 0) := by
    simp_rw [A.component_coeff]
    rw [noMissing_iff i (TgfqtLongProof.Polar.assemble (A.chart s).a _),
      noMissing_iff i (fun T => (x (s,a,T)).coeff (expn u)),
      ← A.assemble_zero_iff s (wedge 2 i (fun T => (x (s,a,T)).coeff (expn u))),
      assemble_wedge,
      A.tail_up s (fun h => (not_lt_of_ge hi) ((A.axes_iff s i).mp h))]
  constructor
  · intro h T hT
    exact coeff_ext_zero fun u => (hc u).mp (fun U hU => by rw [h U hU];rfl) T hT
  · intro h U hU
    exact coeff_ext_zero fun u => (hc u).mpr (fun T hT => by rw [h T hT];rfl) U hU

theorem rankForms_iff (r : ℕ) (x : A.FormsP) :
    x ∈ A.rankForms r ↔ ∀ s a T (e : Index (Var n)),
      (x (s,a,T)).coeff (expn e) ≠ 0 → r ≤ s.val.card := by
  rw [mem_rankForms]
  constructor
  · intro hx s a T e he
    by_contra! hs
    apply he
    have hz : TgfqtLongProof.Polar.assemble (A.chart s).a
        (fun U => (x (s,a,U)).coeff (expn e)) = 0 := by
      funext U
      rw [← A.component_coeff,hx U s a hs]
      rfl
    exact congrFun ((A.assemble_zero_iff s _).mp hz) T
  · intro hx U s a hs
    apply coeff_ext_zero
    intro e
    have hz : (fun T => (x (s,a,T)).coeff (expn e)) = 0 := by
      funext T
      exact by_contra fun h => (Nat.not_le.mpr hs) (hx s a T e h)
    rw [A.component_coeff,hz,map_zero]
    rfl

theorem horizontal_iff (r : ℕ) (x : A.FormsP) :
    x ∈ A.horizontal r ↔ ∀ U, A.rankGe r (A.component U x) ∧
      (∀ i : Fin n, r ≤ i.val → i ∉ U → A.rankGe (r+1) (A.component U x)) := by
  rw [mem_horizontal]
  constructor
  · intro hx
    have hrank : ∀ U, A.rankGe r (A.component U x) :=
      (A.rankForms_iff r x).mpr fun s a T e he =>
        (hx s a T e he).elim le_of_lt (fun h => h.1.le)
    refine fun U => ⟨hrank U,?_⟩
    intro i hi hU s a hs
    by_cases hsr : s.val.card < r
    · exact hrank U s a hsr
    have hri : s.val.card ≤ i.val := by omega
    apply (A.component_missing x s a i hri).mpr _ U hU
    intro T hT
    apply coeff_ext_zero
    intro e
    by_contra he
    exact (hx s a T e he).elim (by omega) (fun h => hT (h.2 i hi))
  · intro hx s a T e he
    have hs : r ≤ s.val.card := (A.rankForms_iff r x).mp
      (fun U => (hx U).1) s a T e he
    rcases hs.eq_or_lt with h|h
    · right
      refine ⟨h,fun i hi => ?_⟩
      by_contra hT
      have hz := (A.component_missing x s a i (h.ge.trans hi)).mp
        (fun U hU => (hx U).2 i hi hU s a (by omega)) T hT
      exact he (by rw [hz];rfl)
    · exact Or.inl h

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
