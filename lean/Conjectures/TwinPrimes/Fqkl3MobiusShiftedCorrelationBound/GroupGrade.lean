import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupEquation
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixGrade
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixMap

/- Keep track of the graded origin and the constant three-dimensional
   quotient along the whole orbit. The transport of the quotient adapts
   PrimeGap186Kloosterman2Correlation.SixIter from the verified development
   based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill.Group
variable {p d : ℕ} [Fact p.Prime] {R S : PosReal}

lemma grade_prod (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p)
    {A : ℕ → Matrix I9 I9 (TateDisk p S)}
    (ha : ∀ n, Graded wt9 (p:ℂ_[p]) ((A n).map TateDisk.evalZero))
    (i : ℕ) (hi : i ≤ d) :
    Graded wt9 ((p^i : ℕ) : ℂ_[p]) ((pathProd hR hrad A i hi).map TateDisk.evalZero) := by
  induction i with
  | zero =>
    rw [pathProd, pow_zero, Nat.cast_one]
    intro i j _
    simp [Matrix.one_apply,apply_ite]
  | succ i ih =>
    rw [pathProd, Matrix.map_mul,
      show ((p^(i+1):ℕ) : ℂ_[p]) = (p:ℂ_[p])*((p^i:ℕ):ℂ_[p]) by rw [pow_succ',Nat.cast_mul]]
    apply Graded.mul _ (ih (Nat.le_of_succ_le hi))
    have e : (fromStep hR hrad A i hi).map TateDisk.evalZero =
        (A i).map TateDisk.evalZero := by
      ext j k
      exact zero_pull (Nat.pow_pos (Fact.out : p.Prime).pos) (hstep hR hrad hi) (A i j k)
    rw [e]
    exact ha i

lemma quotient_pull {M : Matrix I9 I9 (TateDisk p S)} {Z : Matrix (Fin 3) (Fin 3) ℂ_[p]}
    (h : quotient * M = Z.map (algebraMap ℂ_[p] (TateDisk p S)) * quotient)
    (f : TateDisk p S →ₐ[ℂ_[p]] TateDisk p R) :
    quotient * M.map f = Z.map (algebraMap ℂ_[p] (TateDisk p R)) * quotient := by
  have e := congrArg (fun X => Matrix.map X f.toRingHom) h
  have hf : (Z.map (algebraMap ℂ_[p] (TateDisk p S))).map f.toRingHom =
      Z.map (algebraMap ℂ_[p] (TateDisk p R)) := by
    ext i j
    exact f.commutes (Z i j)
  simp only [Matrix.map_mul, quotient_map, hf] at e
  exact e

lemma quotient_prod (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p)
    {A : ℕ → Matrix I9 I9 (TateDisk p S)} {Z : Matrix (Fin 3) (Fin 3) ℂ_[p]}
    (ha : ∀ n, quotient * A n = Z.map (algebraMap ℂ_[p] (TateDisk p S)) * quotient)
    (i : ℕ) (hi : i ≤ d) :
    quotient * pathProd hR hrad A i hi =
      (Z^i).map (algebraMap ℂ_[p] (TateDisk p R)) * quotient := by
  induction i with
  | zero =>
    rw [pathProd, Matrix.mul_one, pow_zero, Matrix.map_one, Matrix.one_mul] <;> simp
  | succ i ih =>
    rw [pathProd, fromStep, ← Matrix.mul_assoc, quotient_pull (ha i), Matrix.mul_assoc,
      ih (Nat.le_of_succ_le hi), pow_succ', Matrix.map_mul, Matrix.mul_assoc]

end Kl3Mill.Group
end
