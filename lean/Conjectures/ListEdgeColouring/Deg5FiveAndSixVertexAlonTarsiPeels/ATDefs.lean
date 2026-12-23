import Mathlib

namespace D5PeelAT
open Finset MvPolynomial
def pairs {m n : ℕ} (u v : Fin m → Fin n) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ (u e.1=u e.2 ∨ u e.1=v e.2 ∨ v e.1=u e.2 ∨ v e.1=v e.2))
noncomputable def poly {m n : ℕ} (u v : Fin m → Fin n) : MvPolynomial (Fin m) ℤ :=
  ∏ e ∈ pairs u v, (MvPolynomial.X e.1 - MvPolynomial.X e.2)
noncomputable def alpha {m : ℕ} (w : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm w

def u5 : Fin 8 → Fin 5 := ![0,0,0,1,1,2,2,3]
def v5 : Fin 8 → Fin 5 := ![1,2,3,2,3,3,4,4]
def u6 : Fin 11 → Fin 6 := ![0,0,0,1,1,2,0,0,1,1,4]
def v6 : Fin 11 → Fin 6 := ![1,2,3,2,3,3,4,5,4,5,5]
def e35 : Fin 8 → ℕ := ![3,4,3,2,2,3,1,1]
def e43 : Fin 8 → ℕ := ![2,3,3,2,2,3,3,1]
def e44 : Fin 11 → ℕ := ![5,4,3,4,3,2,4,2,3,1,1]
end D5PeelAT
