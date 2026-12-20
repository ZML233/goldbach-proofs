import Mathlib
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Partitions/NestedCoordinates.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

namespace ErdosCriticalGeometry

variable (R : Type*) [CommSemiring R]

abbrev MV := MvPolynomial (Fin 2) R
abbrev Nested := Polynomial (Polynomial R)

noncomputable def nestedX : MV R ≃ₐ[R] Nested R :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))

noncomputable def nestedY : MV R ≃ₐ[R] Nested R :=
  (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (nestedX R)

@[simp] theorem nestedX_C (c : R) : nestedX R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simpa using (nestedX R).commutes c

@[simp] theorem nestedX_X_zero : nestedX R (MvPolynomial.X 0) = Polynomial.X := by
  simp [nestedX, Polynomial.coe_mapAlgEquiv, MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem nestedX_X_one : nestedX R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

@[simp] theorem nestedY_C (c : R) : nestedY R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [nestedY]

@[simp] theorem nestedY_X_zero : nestedY R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [nestedY]

@[simp] theorem nestedY_X_one : nestedY R (MvPolynomial.X 1) = Polynomial.X := by
  simp [nestedY]

noncomputable def nestedEvalHom (x y : R) : Nested R →+* R :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))

@[simp] theorem nestedEvalHom_C (p : Polynomial R) (x y : R) :
    nestedEvalHom R x y (Polynomial.C p) = p.eval x := by simp [nestedEvalHom]

@[simp] theorem nestedEvalHom_X (x y : R) :
    nestedEvalHom R x y Polynomial.X = y := by simp [nestedEvalHom]

theorem eval_nestedY (Q : MV R) (x y : R) :
    nestedEvalHom R x y (nestedY R Q) = MvPolynomial.eval ![x,y] Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [nestedEvalHom]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
      fin_cases i
      · simp [map_mul, hP]
      · simp [map_mul, hP]

theorem eval_nestedX (Q : MV R) (x y : R) :
    nestedEvalHom R y x (nestedX R Q) = MvPolynomial.eval ![x,y] Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [nestedEvalHom]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
      fin_cases i
      · simp [map_mul, hP]
      · simp [map_mul, hP]

end ErdosCriticalGeometry

end

end Erdos970

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Partitions/IntervalPairCount.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

namespace ErdosRandomVariance
open scoped Classical

noncomputable def congruenceIndicator (d i j : ℕ) : ℝ := if Nat.ModEq d i j then 1 else 0

theorem congruenceIndicator_symm (d i j : ℕ) :
    congruenceIndicator d i j = congruenceIndicator d j i := by
  have he : Nat.ModEq d i j ↔ Nat.ModEq d j i := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [congruenceIndicator, he]

theorem residue_indicator_sum (J d a : ℕ) :
    (∑ i ∈ Finset.range J, congruenceIndicator d i a) =
      (((Finset.range J).filter (fun i => Nat.ModEq d i a)).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    congruenceIndicator]

theorem residue_indicator_bound (J d a : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range J, congruenceIndicator d i a) ≤ (J : ℝ)/d+1 := by
  rw [residue_indicator_sum]
  have hc : ((Finset.range J).filter (fun i => Nat.ModEq d i a)).card ≤ J/d+1 := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card J hd a]
    split_ifs <;> omega
  have hcr : (((Finset.range J).filter (fun i => Nat.ModEq d i a)).card : ℝ) ≤
      (J/d : ℕ)+1 := by exact_mod_cast hc
  have hdiv : ((J/d : ℕ) : ℝ) ≤ (J : ℝ)/d := by
    apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self J d
  linarith

theorem interval_pair_congruence_bound (J d : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, congruenceIndicator d i j) ≤
      (J : ℝ)^2/d+J := by
  calc
    _ = ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, congruenceIndicator d j i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congruenceIndicator_symm d i j
    _ ≤ ∑ _i ∈ Finset.range J, ((J : ℝ)/d+1) :=
      Finset.sum_le_sum (fun i _ => residue_indicator_bound J d i hd)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end ErdosRandomVariance

end

end Erdos970

end OAI

end
