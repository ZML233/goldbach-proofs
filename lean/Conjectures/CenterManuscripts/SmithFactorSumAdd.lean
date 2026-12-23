import Mathlib

theorem Conjectures.CenterManuscripts.SmithFactorSumAdd : (by
  classical
  exact ∀ a b : ℕ, 0<a → 0<b → (let F := fun n : ℕ => (n.primeFactorsList.map (fun p => (Nat.digits 10 p).sum)).sum; F (a*b)=F a+F b)) := by
  classical
  intro a b ha hb
  dsimp only
  have hp : (a * b).primeFactorsList.Perm (a.primeFactorsList ++ b.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul ha.ne' hb.ne'
  rw [(hp.map (fun p => (Nat.digits 10 p).sum)).sum_eq, List.map_append, List.sum_append]
