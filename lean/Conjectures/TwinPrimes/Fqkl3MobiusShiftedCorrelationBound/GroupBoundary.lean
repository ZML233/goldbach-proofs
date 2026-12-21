import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupEquation

/- Match the two endpoints at the moment when the coefficients return. -/
open Dwork
noncomputable section
namespace Kl3Mill.Group
variable {p d : ℕ} [Fact p.Prime] {R S T : PosReal}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma front {k : ℕ} (hk : 0 < k) (he : k = 1) (e : R = T)
    (h : (S.pow k).1 ≤ R.1) (ht : S.1 ≤ T.1) (f : ∀ U : PosReal, TateDisk p U) :
    pull k hk h (f R) = TateDisk.restrict ht (f T) := by
  subst T
  subst k
  exact one_pull _ _ _

lemma rear {k : ℕ} (hk : 0 < k) (e : S.pow k = T)
    (h : (S.pow k).1 ≤ T.1) (f : ∀ U : PosReal, TateDisk p U) :
    pull k hk h (f T) = TateDisk.frob k hk (f (S.pow k)) := by
  subst T
  exact pull_top _ _ _

lemma match_endpoints (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p)
    {A : ℕ → Matrix ι ι (TateDisk p S)}
    {G : ℕ → Matrix ι ι (TateDisk p (S.pow p))} {hS : 1 < S.1}
    (ha : stepRule hS A G) (P : ∀ U : PosReal, Matrix ι ι (TateDisk p U))
    (h0 : G 0 = P (S.pow p)) (hd : G d = P (S.pow p)) :
    let M := pathProd hR hrad A d le_rfl
    ∀ i j, TateDisk.D (M i j) +
      ((p^d : ℕ) : ℂ_[p]) • ∑ k, TateDisk.frob (p^d) (Nat.pow_pos (Fact.out : p.Prime).pos)
        (P (R.pow (p^d)) i k) * M k j =
      ∑ k, M i k * TateDisk.restrict (PosReal.le_pow hR.le (Nat.pow_pos (Fact.out : p.Prime).pos))
        (P (R.pow (p^d)) k j) := by
  have hp := (Fact.out : p.Prime).pos
  have he := Nat.pow_pos hp (n:=d)
  have init : fromConn hR hrad G 0 (Nat.zero_le d) =
      (P (R.pow (p^d))).map (TateDisk.restrict (PosReal.le_pow hR.le he)) := by
    ext i j
    rw [fromConn, h0, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
      show ((p^0 : ℕ) : ℂ_[p]) = 1 by simp, one_smul]
    exact front _ (pow_zero p) hrad.symm _ _ (fun U => P U i j)
  have term : fromConn hR hrad G d le_rfl =
      ((p^d : ℕ) : ℂ_[p]) • (P (R.pow (p^d))).map (TateDisk.frob (p^d) he) := by
    unfold fromConn
    rw [hd]
    congr 1
    ext i j
    exact rear he hrad (hconn hR hrad le_rfl) (fun U => P U i j)
  have e := all_steps hR hrad ha d le_rfl
  rw [horizontal, init, term, Matrix.smul_mul] at e
  intro M i j
  exact congrArg (fun X => X i j) e

end Kl3Mill.Group
end
